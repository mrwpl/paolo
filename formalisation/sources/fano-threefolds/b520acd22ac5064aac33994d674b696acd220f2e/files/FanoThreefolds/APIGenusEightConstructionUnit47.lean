import FanoThreefolds.APIGenusEightConstructionUnit02
import FanoThreefolds.APIGenusEightConstructionUnit42
import FanoThreefolds.APIGenusEightConstructionTarget
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra

theorem eval_quadric {k R : Type*} [Field k] [CommRing R] (φ : MvPolynomial (Fin 15) k →+* R) (i : Fin 15) :
    φ (pluckerQuadrics k i).val = fifteen (fun j => φ (X j)) i := by
  have raw : (pluckerQuadrics k i).val = TestSlice.quadValues (fun j => X (R := k) j) i := by
    fin_cases i <;> rfl
  have eqn := raw.trans (congrFun (TestSlice.fifteen_eq_values (fun j => X (R := k) j)).symm i)
  have natural (a b : Fin 6) : φ (entries (fun j => X j) a b) = entries (fun j => φ (X j)) a b := by
    unfold entries; split <;> first | rfl | split <;> simp
  simp only [eqn, fifteen, pf, map_add, map_sub, map_mul, natural]

theorem form_mem_support {k : Type u} [Field k] {d : ℕ} (F : polyGrading k 14 d) (x : AlgebraicGeometry.Proj (polyGrading k 14)) : x ∈ (formIdeal k d F).support ↔ x ∉ Proj.basicOpen (polyGrading k 14) F.val := by
  let G := polyGrading k 14
  let P := AlgebraicGeometry.Proj G
  let L := twistingSheaf G (d : ℤ)
  letI : Stacks.Ample.IsInvertibleModule P L := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 14) (d : ℤ)
  let degreeComparison (n : ℕ) : Prop := ∀ f : G n, Stacks.Ample.nonvanishingLocus (X := P) (twistingSheaf G (n : ℤ)) (degreeSection G n f) = (Proj.basicOpen G f.val : Set P)
  have hprod : degreeComparison (d * 1) := Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen G (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 15) k) (d := 1) Nat.one_pos d
  have h : degreeComparison d := (congrArg degreeComparison (Nat.mul_one d)).mp hprod
  have hv := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme (X := P) L (degreeSection G d F) x
  rw [h F] at hv
  classical
  exact not_not.symm.trans (not_congr hv.symm)

private noncomputable def valueMap {k : Type u} [Field k] (c : Fin 15 → k) := (Scheme.ΓSpecIso (.of k)).inv.hom.comp (MvPolynomial.eval c)
private theorem valueMap_irrelevant {k : Type u} [Field k] (c : Fin 15 → k) {a : Fin 15} (ha : c a = 1) : (HomogeneousIdeal.irrelevant (polyGrading k 14)).toIdeal.map (valueMap c) = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (valueMap c) (HomogeneousIdeal.mem_irrelevant_of_mem (polyGrading k 14) Nat.one_pos (isHomogeneous_X k a)))
  change IsUnit ((Scheme.ΓSpecIso (.of k)).inv.hom ((MvPolynomial.eval c) (X a)))
  rw [MvPolynomial.eval_X,ha,map_one]; exact isUnit_one

noncomputable def sample {k : Type u} [Field k] (c : Fin 15 → k) {a : Fin 15} (ha : c a = 1) : AlgebraicGeometry.Proj (polyGrading k 14) := (Proj.fromOfGlobalSections (polyGrading k 14) (valueMap c) (valueMap_irrelevant c ha)) (IsLocalRing.closedPoint k)

theorem sample_open {k : Type u} [Field k] (c : Fin 15 → k) {a : Fin 15} (ha : c a = 1) {d : ℕ} (hd : 0 < d) (F : polyGrading k 14 d) : sample c ha ∈ Proj.basicOpen (polyGrading k 14) F.val ↔ MvPolynomial.eval c F.val ≠ 0 := by
  let f := valueMap c
  let p := IsLocalRing.closedPoint k
  change p ∈ (Proj.fromOfGlobalSections (polyGrading k 14) f (valueMap_irrelevant c ha)) ⁻¹ᵁ Proj.basicOpen (polyGrading k 14) F.val ↔ _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ hd F.property]
  by_cases z : MvPolynomial.eval c F.val = 0
  · have h : f F.val = 0 := by change (Scheme.ΓSpecIso (.of k)).inv.hom _ = _; rw [z,map_zero]
    simp [h,z] <;> exact id
  · have h : IsUnit (f F.val) := (isUnit_iff_ne_zero.mpr z).map (Scheme.ΓSpecIso (.of k)).inv.hom
    rw [Scheme.basicOpen_of_isUnit _ h]; simp [z] <;> exact Opens.mem_top p

theorem sample_coord {k : Type u} [Field k] (c : Fin 15 → k) {a : Fin 15} (ha : c a = 1) (t : Fin 15) : sample c ha ∈ Proj.basicOpen (polyGrading k 14) (X t) ↔ c t ≠ 0 := by
  simpa using sample_open c ha Nat.one_pos (⟨X t,isHomogeneous_X k t⟩ : polyGrading k 14 1)

theorem sample_minors {k : Type u} [Field k] (M : Matrix (Fin 2) (Fin 6) k) {a : Fin 15} (ha : matrixMinors M a = 1) : sample (matrixMinors M) ha ∈ (grassmannIdeal k).support := by
  rw [grassmannIdeal,Scheme.IdealSheafData.support_iSup,Closeds.mem_iInf]
  intro i
  rw [form_mem_support,sample_open _ _ (by decide : 0 < 2),eval_quadric]
  simpa using fifteen_on_minors M i

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
