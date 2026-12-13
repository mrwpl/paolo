import FanoThreefolds.PanelBLinearSectionCharts
import FanoThreefolds.PanelBGrassmannianSmoothCriterion
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Module
import StacksFrontier.AlgebraicGeometry.AffineExteriorPowerCompare.AffineOpenWedge
import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.Kaehler
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.Cotangent.DirectedColimit
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Determinant

section
section
open MvPolynomial
universe u
namespace FanoThreefolds.PanelB
open Plucker

/-- Change variables from the 01 to the 02 Plücker chart, with z the inverse of p02/p01. -/
def adjacentCoordinates {R : Type*} [CommRing R] (x : Fin 6 → R) (z : R) : Fin 6 → R :=
  ![z,z*x 1,z*x 2,-z*x 3,x 4-z*x 1*x 3,x 5-z*x 2*x 3]

theorem adjacentPlucker_permutation {R : Type*} [CommRing R] (p : Fin 10 → R) :
    permutePairCoordinates (pivotPermutation 1) p =
      ![p 1,p 0,p 2,p 3,-p 4,p 7,p 8,p 5,p 6,p 9] := by
  funext j
  fin_cases j <;> rfl

theorem adjacentCoordinates_plucker {R : Type*} [CommRing R] (x : Fin 6 → R) (z : R)
    (inv : z*x 0 = 1) :
    chartPluckerPoint (adjacentCoordinates x z) =
      fun j => z*permutePairCoordinates (pivotPermutation 1) (chartPluckerPoint x) j := by
  rw [adjacentPlucker_permutation]
  funext j
  fin_cases j <;> simp [chartPluckerPoint,adjacentCoordinates] <;> ring_nf <;>
    simp [mul_assoc,inv]

def adjacentJacobian {R : Type*} [CommRing R] (x : Fin 6 → R) (z : R) : Matrix (Fin 6) (Fin 6) R :=
  ![![-z^2,0,0,0,0,0],![-x 1*z^2,z,0,0,0,0],![-x 2*z^2,0,z,0,0,0],
    ![x 3*z^2,0,0,-z,0,0],![x 1*x 3*z^2,-z*x 3,0,-z*x 1,1,0],
    ![x 2*x 3*z^2,0,-z*x 3,-z*x 2,0,1]]

/-- These are the true derivatives, for every derivation, including the universal relative
Kähler derivation on the original coefficient field. -/
theorem adjacentCoordinates_derivation {k R M : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] (D : Derivation k R M)
    (x : Fin 6 → R) (z : R) (inv : z*x 0 = 1) (i : Fin 6) :
    D (adjacentCoordinates x z i) = ∑ b, adjacentJacobian x z i b • D (x b) := by
  have dz : D z = -z^2 • D (x 0) := D.leibniz_of_mul_eq_one inv
  fin_cases i <;> simp [adjacentCoordinates,adjacentJacobian,Fin.sum_univ_succ,D.leibniz,
    dz,smul_add,smul_neg,smul_smul] <;> module

theorem adjacentJacobian_det {R : Type*} [CommRing R] (x : Fin 6 → R) (z : R) :
    (adjacentJacobian x z).det = z^5 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_succ,adjacentJacobian] <;> ring
  · intro i j hij
    change i.val < j.val at hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- On the actual Plücker line the remaining five coordinates vanish. Pulling back the
ambient differentials retains all six generators; their top exterior product transforms by z⁵. -/
theorem adjacentCoordinates_topForm_on_line {k R S M N T : Type*}
    [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [AddCommGroup M] [Module k M] [Module R M]
    [AddCommGroup N] [Module S N] [AddCommGroup T] [Module S T]
    (f : R →+* S) (g : M →ₛₗ[f] N) (D : Derivation k R M)
    (x : Fin 6 → R) (z : R) (inv : z*x 0 = 1)
    (onLine : ∀ i : Fin 6, i ≠ 0 → f (x i) = 0) (A : N [⋀^Fin 6]→ₗ[S] T) :
    A (fun i => g (D (adjacentCoordinates x z i))) =
      (f z)^5 • A (fun i => g (D (x i))) := by
  let d : Fin 6 → S := ![-(f z)^2,f z,f z,-f z,1,1]
  have diag (i b : Fin 6) : f (adjacentJacobian x z i b) = if b = i then d i else 0 := by
    fin_cases i <;> fin_cases b <;> simp [adjacentJacobian,d,onLine]
  have onGenerators : (fun i => g (D (adjacentCoordinates x z i))) =
      fun i => d i • g (D (x i)) := by
    funext i
    rw [adjacentCoordinates_derivation D x z inv i,map_sum]
    simp only [map_smulₛₗ,diag,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [onGenerators,A.map_smul_univ]
  have h : ∏ i, d i = (f z)^5 := by simp [d,Fin.prod_univ_succ] <;> ring
  rw [h]

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
universe u
namespace FanoThreefolds.PanelB

/-- The coefficient matrix acts on any top alternating product by its determinant, even when
the specified vectors do not form a basis of the module in which they live. -/
theorem alternating_matrix_rows {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ} (A : M [⋀^Fin n]→ₗ[R] N) (y : Fin n → M)
    (P : Matrix (Fin n) (Fin n) R) :
    A (fun i => ∑ b, P i b • y b) = P.det • A y := by
  classical
  let b := Pi.basisFun R (Fin n)
  let h := b.constr R y
  let f := A.compLinearMap h
  have factor : f = (LinearMap.toSpanSingleton R N (f b)).compAlternatingMap b.det := by
    refine Module.Basis.ext_alternating b fun i hi => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change f (b ∘ σ) = (LinearMap.toSpanSingleton R N (f b)) (b.det (b ∘ σ))
    simp [AlternatingMap.map_perm,Module.Basis.det_self]
  have hb : f b = A y := by
    change A (h ∘ b) = _
    congr 1
    funext i
    exact b.constr_basis R y i
  let v : Fin n → Fin n → R := Matrix.of.symm P
  have rows (i : Fin n) : h (v i) = ∑ j, P i j • y j := by
    simpa only [h,b,Pi.basisFun_equivFun,LinearEquiv.refl_apply,v,Matrix.of_symm_apply] using
      (Module.Basis.constr_apply_fintype (S := R) (Pi.basisFun R (Fin n)) y (v i))
  have hp : f v = A (fun i => ∑ j, P i j • y j) :=
    congrArg A (funext rows)
  have hd : b.det v = P.det :=
    (Pi.basisFun_det_apply (R := R) (ι := Fin n) v).trans
      (congrArg Matrix.det (Matrix.of.apply_symm_apply P))
  calc
    _ = f v := hp.symm
    _ = (LinearMap.toSpanSingleton R N (f b)).compAlternatingMap b.det v :=
      DFunLike.congr_fun factor v
    _ = b.det v • f b := rfl
    _ = P.det • A y := congrArg₂ (fun (a : R) (y' : N) => a • y') hd hb

/-- The adjacent-chart determinant already transforms the top wedge on the whole chart
overlap, without specialization to the Plücker line. -/
theorem adjacentCoordinates_wedge {k R M N : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [AddCommGroup N] [Module R N]
    (D : Derivation k R M) (x : Fin 6 → R) (z : R) (inv : z*x 0 = 1)
    (A : M [⋀^Fin 6]→ₗ[R] N) :
    A (fun i => D (adjacentCoordinates x z i)) = z^5 • A (fun i => D (x i)) := by
  simp_rw [adjacentCoordinates_derivation D x z inv]
  rw [alternating_matrix_rows,adjacentJacobian_det]

/-- The wedge of the six coordinate differentials, in the actual canonical sheaf. -/
noncomputable def coordinateTopForm {X S : Scheme.{u}} (s : X ⟶ S)
    {U : X.Opens} (x : Fin 6 → Γ(X,U)) :
    Γ(Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) 6,U) :=
  (Scheme.Modules.exteriorAlgebra (Scheme.Hom.relativeDifferentials s)).toPresheafGradedAlgebra.homogeneousProd
    (op U) 6 fun i => (Scheme.Modules.exteriorGenerator _).val.app (op U)
      ((Scheme.Hom.universalRelativeDerivation s).d (x i))

theorem coordinateTopForm_wedge {X S : Scheme.{u}} (s : X ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) (x : Fin 6 → Γ(X,U)) :
    letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
    (Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials s)
      hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 6).hom.hom (coordinateTopForm s x) =
      exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) 6
        (fun i => (Scheme.Hom.universalRelativeDerivation s).d (x i)) := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  exact Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso_hom_homogeneousProd _
    hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 6 _

theorem coordinateTopForm_adjacent {X S : Scheme.{u}} (s : X ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) (x : Fin 6 → Γ(X,U)) (z : Γ(X,U)) (hz : z*x 0 = 1) :
    coordinateTopForm s (adjacentCoordinates x z) = z^5 • coordinateTopForm s x := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  let e := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials s)
    hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 6
  apply e.toLinearEquiv.injective
  rw [map_smul]
  change e.hom.hom _ = _ • e.hom.hom _
  rw [coordinateTopForm_wedge,coordinateTopForm_wedge]
  let V := (⊤ : S.Opens)
  let f := s.appLE V U le_top
  letI := f.hom.toAlgebra
  letI := Module.compHom (Γ(Scheme.Hom.relativeDifferentials s,U)) f.hom
  let D : Derivation Γ(S,V) Γ(X,U) (Γ(Scheme.Hom.relativeDifferentials s,U)) :=
    Stacks.AlgebraicGeometry.AffineDifferentials.sectionsDerivation s V U le_top
  exact adjacentCoordinates_wedge D x z hz
    (exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) 6)

theorem smul_top_wedge_bijective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 6) R M) :
    Function.Bijective fun a : R => a • exteriorPower.ιMulti R 6 b := by
  classical
  let B := b.exteriorPower 6
  let ident : Fin 6 ↪o Fin 6 := (OrderIso.refl (Fin 6)).toOrderEmbedding
  let t : Set.powersetCard (Fin 6) 6 := Set.powersetCard.ofFinEmbEquiv ident
  have allFin (s : Set.powersetCard (Fin 6) 6) : s.val = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [Set.powersetCard.mem_iff.1 s.prop])
  have uniq (s : Set.powersetCard (Fin 6) 6) : s = t :=
    Subtype.ext ((allFin s).trans (allFin t).symm)
  have gen : B t = exteriorPower.ιMulti R 6 b := by
    rw [exteriorPower.basis_apply,exteriorPower.ιMulti_family]
    change exteriorPower.ιMulti R 6
      (b ∘ (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmbEquiv ident))) = _
    rw [Equiv.symm_apply_apply] <;> rfl
  rw [← gen]
  constructor
  · intro a v eqn
    have h := congrArg (fun e => B.repr e t) eqn
    simpa using h
  · intro v
    refine ⟨B.repr v t,?_⟩
    have split := B.sum_repr v
    rwa [Fintype.sum_eq_single t (fun i hi => (hi (uniq i)).elim)] at split

/-- The geometric coordinate wedge generates the sections of the actual top exterior sheaf
over a polynomial affine coordinate chart of any scheme over an affine-open base. -/
theorem coordinateTopForm_smul_bijective {X S : Scheme.{u}} (s : X ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (h : U ≤ s ⁻¹ᵁ V)
    (e : letI := (s.appLE V U h).hom.toAlgebra
      Γ(X,U) ≃ₐ[Γ(S,V)] MvPolynomial (Fin 6) Γ(S,V)) :
    letI := (s.appLE V U h).hom.toAlgebra
    Function.Bijective fun a : Γ(X,U) => a • coordinateTopForm s (fun i => e.symm (MvPolynomial.X i)) := by
  letI := (s.appLE V U h).hom.toAlgebra
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  letI := Stacks.AlgebraicGeometry.AffineDifferentialsIso.isIso_kaehlerToSections s hU h hV
  letI : Module Γ(X,U) ((Scheme.Hom.relativeDifferentials s).val.obj (op U)) :=
    ((Scheme.Hom.relativeDifferentials s).val.obj (op U)).isModule
  let g := asIso (Stacks.AlgebraicGeometry.AffineDifferentials.kaehlerToSections s V U h)
  let b : Module.Basis (Fin 6) Γ(X,U) Γ(Scheme.Hom.relativeDifferentials s,U) :=
    (KaehlerDifferential.basisOfMvPolynomialAlgEquiv e).map g.toLinearEquiv
  have entry (i : Fin 6) : b i = (Scheme.Hom.universalRelativeDerivation s).d (e.symm (MvPolynomial.X i)) := by
    change g.toLinearEquiv ((KaehlerDifferential.basisOfMvPolynomialAlgEquiv e) i) = _
    rw [KaehlerDifferential.basisOfMvPolynomialAlgEquiv_apply]
    exact Stacks.AlgebraicGeometry.AffineDifferentials.kaehlerToSections_d s V U h _
  let E := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials s)
    hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 6
  have compare : E.hom.hom (coordinateTopForm s (fun i => e.symm (MvPolynomial.X i))) =
      exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) 6 b :=
    (coordinateTopForm_wedge s hU (fun i => e.symm (MvPolynomial.X i))).trans
      (congrArg (exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) 6)
        (funext fun i => (entry i).symm))
  have eqn : (fun a : Γ(X,U) => a • coordinateTopForm s (fun i => e.symm (MvPolynomial.X i))) =
      E.toLinearEquiv.symm ∘ (fun a : Γ(X,U) => a •
        exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) 6 b) := by
    funext a
    apply E.toLinearEquiv.injective
    rw [Function.comp_apply,LinearEquiv.apply_symm_apply,map_smul]
    exact congrArg (a • ·) compare
  rw [eqn]
  exact E.toLinearEquiv.symm.bijective.comp
    (smul_top_wedge_bijective (M := Γ(Scheme.Hom.relativeDifferentials s,U)) b)

end FanoThreefolds.PanelB
end
end

section
section
open MvPolynomial
universe u
namespace FanoThreefolds.PanelB
open Plucker

/-- A normalized decomposable alternating form has a three-dimensional radical. These are the
five rows of an explicit basis, with an identity matrix in the last three rows. -/
def radicalBasisRows {R : Type*} [CommRing R] (x : Fin 6 → R) : Matrix (Fin 5) (Fin 3) R :=
  ![![x 3,x 4,x 5],![-x 0,-x 1,-x 2],![1,0,0],![0,1,0],![0,0,1]]

/-- All bivectors in that three-dimensional radical are decomposable. The last three
Plücker coordinates are m₀,m₁,m₂ themselves, so projectivization loses no point. -/
def radicalPlanePoint {R : Type*} [CommRing R] (x : Fin 6 → R) (m : Fin 3 → R)
    (j : Fin 10) : R :=
  let a := radicalBasisRows x (pairs j).val.1
  let b := radicalBasisRows x (pairs j).val.2
  m 0*(a 0*b 1-a 1*b 0) + m 1*(a 0*b 2-a 2*b 0) + m 2*(a 1*b 2-a 2*b 1)

theorem radicalPlanePoint_ne_zero {R : Type*} [CommRing R] (x : Fin 6 → R)
    (m : Fin 3 → R) (hm : m ≠ 0) : radicalPlanePoint x m ≠ 0 := by
  intro h
  apply hm
  funext j
  fin_cases j
  · simpa [radicalPlanePoint,radicalBasisRows,pairs] using congrFun h 7
  · simpa [radicalPlanePoint,radicalBasisRows,pairs] using congrFun h 8
  · simpa [radicalPlanePoint,radicalBasisRows,pairs] using congrFun h 9

theorem five_radicalPlanePoint {R : Type*} [CommRing R] (x : Fin 6 → R)
    (m : Fin 3 → R) (i : Fin 5) : five (radicalPlanePoint x m) i = 0 := by
  fin_cases i <;> simp [radicalPlanePoint,radicalBasisRows,five,pairs] <;> ring

theorem radicalPlanePoint_orthogonal {R : Type*} [CommRing R] (x : Fin 6 → R)
    (m : Fin 3 → R) : formValue (chartPluckerPoint x) (radicalPlanePoint x m) = 0 := by
  simp [formValue,radicalPlanePoint,radicalBasisRows,chartPluckerPoint,pairs,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 1000000 in
theorem skewProduct_radicalPlanePoint {R : Type*} [CommRing R] (x : Fin 6 → R)
    (m : Fin 3 → R) : skewProduct (radicalPlanePoint x m) (chartPluckerPoint x) = 0 := by
  ext a b
  rw [skewProduct, Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;> simp [entries,radicalPlanePoint,radicalBasisRows,
    chartPluckerPoint,pairs,Fin.sum_univ_succ] <;> ring

private theorem radical_linear {R : Type*} [CommRing R] (x : Fin 6 → R)
    (m : Fin 3 → R) (b : Fin 10) : radicalPlanePoint x m b =
      ∑ j, m j * radicalPlanePoint x (Pi.single j 1) b := by
  simp [radicalPlanePoint,Pi.single_apply,Fin.sum_univ_succ] <;> ring

private def radicalNetMatrix {R : Type*} [CommRing R] (x : Fin 6 → R) (c : Fin 3 × Fin 10 → R) :
    Matrix (Fin 3) (Fin 3) R := fun i j => formValue (fun b => c (i,b)) (radicalPlanePoint x (Pi.single j 1))

private theorem radical_eval {R : Type*} [CommRing R] (x : Fin 6 → R) (c : Fin 3 × Fin 10 → R)
    (m : Fin 3 → R) (i : Fin 3) : (radicalNetMatrix x c).mulVec m i =
      formValue (fun b => c (i,b)) (radicalPlanePoint x m) := by
  unfold radicalNetMatrix Matrix.mulVec dotProduct formValue
  simp_rw [radical_linear x m,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem formValue_net {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (t : Fin 3 → k) (p : Fin 10 → k) :
    formValue (netCombination c t) p = ∑ i, t i * formValue (fun b => c (i,b)) p := by
  simp only [formValue,netCombination,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_assoc]

private theorem radical_common_point {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (x : Fin 6 → k) (t : Fin 3 → k) (ht : t ≠ 0) (a : k)
    (eqForm : netCombination c t = fun b => a * chartPluckerPoint x b) :
    ∃ m : Fin 3 → k, m ≠ 0 ∧ ∀ i, formValue (fun b => c (i,b)) (radicalPlanePoint x m) = 0 := by
  classical
  let M := radicalNetMatrix x c
  have left : Matrix.vecMul t M = 0 := by
    funext j
    change (∑ i, t i * formValue (fun b => c (i,b)) _) = 0
    rw [← formValue_net,eqForm]
    change (∑ b, (a * chartPluckerPoint x b) * radicalPlanePoint x (Pi.single j 1) b) = _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum,show (∑ b, chartPluckerPoint x b * radicalPlanePoint x (Pi.single j 1) b) = 0
      from radicalPlanePoint_orthogonal x _,mul_zero]
  by_contra! none
  have ker0 : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.mpr (by
    intro m zero
    by_contra hm
    obtain ⟨i,hi⟩ := none m hm
    exact hi ((radical_eval x c m i).symm.trans (congrFun zero i)))
  have unit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp ker0)
  apply ht
  exact Matrix.vecMul_injective_of_isUnit unit (by simpa using left)

theorem skewProduct_scale_right {R : Type*} [CommRing R] (a : R) (p v : Fin 10 → R) (i j : Fin 5) :
    skewProduct p (fun b => a*v b) i j = a*skewProduct p v i j := by
  simp only [skewProduct,Matrix.mul_apply,entries_scale,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- On a smooth threefold section the WHOLE dual net avoids the dual Grassmannian, even
at combinations not in the chosen basis. A bad rank-two combination produces a common
point of the three hyperplanes inside the projectivized bivectors of its radical. -/
theorem no_degenerate_net_of_everyPointRegular {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (regular : EverySectionPointRegular c) (t : Fin 3 → k)
    (degenerate : ∀ i, eval (netCombination c t) (pluckerQuadrics k i).val = 0) : t = 0 := by
  classical
  let a := netCombination c t
  by_cases az : a = 0
  · obtain ⟨p,pn,eqs,planes⟩ := exists_linearSection_vector c
    apply regular p pn (fun i => (aeval_quadric p i).symm.trans (eqs i))
      (fun i => by simpa [coefficientLinearForms,formValue] using planes i) t
    change skewProduct p a = 0
    have zero : entries (0 : Fin 10 → k) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [entries]
    simp [az,skewProduct,zero]
  by_contra nt
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! hz
    exact az (funext hz)
  have afive (i : Fin 5) : five a i = 0 := (aeval_quadric a i).symm.trans (degenerate i)
  obtain ⟨x,hx⟩ := normalizedChartWitness afive j hj
  let e := pivotPermutation j
  let c' : Fin 3 × Fin 10 → k := fun v => permutePairCoordinates e (fun b => c (v.1,b)) v.2
  have eqA : netCombination c' t = fun b => a j * chartPluckerPoint x b := by
    rw [show netCombination c' t = permutePairCoordinates e a from netCombination_permutePairCoordinates e c t,hx]
    funext b
    simp [← mul_assoc,hj,e]
  obtain ⟨m,hm,planes⟩ := radical_common_point c' x t nt (a j) eqA
  let q := radicalPlanePoint x m
  let p := permutePairCoordinates e.symm q
  have recover : permutePairCoordinates e p = q := permutePairCoordinates_inverse e.symm q
  have pn : p ≠ 0 := by
    intro z
    apply radicalPlanePoint_ne_zero x m hm
    change q = 0
    rw [← recover,z]
    funext b
    unfold permutePairCoordinates
    generalize e (pairs b).val.1 = v
    generalize e (pairs b).val.2 = w
    fin_cases v <;> fin_cases w <;> simp [entries]
  have eqs : ∀ i, five p i = 0 := (five_permutePairCoordinates_iff e.symm q).2 (five_radicalPlanePoint x m)
  have mem (i : Fin 3) : formValue (fun b => c (i,b)) p = 0 := by
    unfold formValue
    rw [← pivotPermutation_formPair j]
    change formValue (fun b => c' (i,b)) (permutePairCoordinates e p) = _
    rw [recover]
    exact planes i
  apply nt
  apply regular p pn eqs mem t
  apply (skewProduct_permute_zero e _ _).1
  rw [recover,← netCombination_permutePairCoordinates e c t,eqA]
  ext v w
  rw [skewProduct_scale_right,show skewProduct q (chartPluckerPoint x) = 0 from skewProduct_radicalPlanePoint x m]
  simp

theorem no_degenerate_net_of_smoothExpectedSection {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (h : IsSmoothExpectedSection k c) (t : Fin 3 → k)
    (q : ∀ i, eval (netCombination c t) (pluckerQuadrics k i).val = 0) : t = 0 :=
  no_degenerate_net_of_everyPointRegular c (everyPointRegular_of_smoothExpectedSection c h) t q

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelB

/-- Extend a relation on a subfamily by zero to the ordered net. -/
private noncomputable def prefixExtension {k : Type u} [Field k] {m : ℕ}
    (e : Fin m ↪ Fin 3) (t : Fin m → k) (b : Fin 3) : k :=
  ∑ i, Pi.single (M := fun _ : Fin 3 => k) (e i) (t i) b

private theorem prefixExtension_entry {k : Type u} [Field k] {m : ℕ}
    (e : Fin m ↪ Fin 3) (t : Fin m → k) (j : Fin m) :
    prefixExtension e t (e j) = t j := by
  classical
  simp [prefixExtension,Pi.single_apply,e.injective.eq_iff]

private theorem prefixExtension_sum {k : Type u} [Field k] {m : ℕ}
    (e : Fin m ↪ Fin 3) (t : Fin m → k) (f : Fin 3 → k) :
    (∑ i, prefixExtension e t i * f i) = ∑ j, t j * f (e j) := by
  classical
  simp only [prefixExtension,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply,ite_mul]

/-- Every subfamily of the smooth net meets the Grassmannian in the expected smooth
dimension, on an arbitrary signed Plücker chart. The three-plane hypothesis is imposed on
the original net, never on a completion of the chosen point to its full threefold cut. -/
theorem prefixChart_locallyStandardSmooth {k : Type u} [Field k] [IsAlgClosed k] {m : ℕ}
    (e : Fin m ↪ Fin 3) (c : Fin 3 × Fin 10 → k) (j : Fin 10)
    (good : ∀ t : Fin 3 → k, (∀ l, eval (netCombination c t) (pluckerQuadrics k l).val = 0) → t = 0) :
    let f := fun i : Fin m => pivot01Equation (permutePairCoordinates (pivotPermutation j) (fun b => c (e i,b)))
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (6-m))
      (algebraMap k (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f))) := by
  classical
  let σ := pivotPermutation j
  let d : Fin 3 × Fin 10 → k := fun v => permutePairCoordinates σ (fun b => c (v.1,b)) v.2
  have avoid (t : Fin 3 → k) (h : ∀ q, eval (netCombination d t) (pluckerQuadrics k q).val = 0) :
      t = 0 := by
    apply good t
    have eqs := (five_permutePairCoordinates_iff σ (netCombination c t)).1 (fun i => by
      rw [← netCombination_permutePairCoordinates, ← Plucker.aeval_quadric (k := k)]
      exact h i)
    intro q
    change aeval (netCombination c t) (pluckerQuadrics k q).val = 0
    rw [Plucker.aeval_quadric]
    exact eqs q
  apply affineFiniteCut_locallyStandardSmooth
  intro x onCut
  let M := (netGradientMatrix d x).submatrix id e
  have inj (t : Fin m → k) (rel : M.mulVec t = 0) : t = 0 := by
    let w := prefixExtension e t
    have full : w = 0 := by
      apply avoid
      apply pivot01_critical_implies_dual_pfaffians _ x
      · rw [netValue_sum,prefixExtension_sum]
        apply Finset.sum_eq_zero
        intro i _
        rw [← pivot01Equation_eval,show eval x (pivot01Equation (fun b => d (e i,b))) = 0 from onCut i,mul_zero]
      · rw [← netGradientMatrix_mulVec]
        funext a
        change (∑ i, (netGradientMatrix d x a i) * w i) = 0
        calc
          _ = ∑ i, w i * netGradientMatrix d x a i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ i, t i * netGradientMatrix d x a (e i) := prefixExtension_sum e t _
          _ = M.mulVec t a := Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = 0 := congrFun rel a
    funext i
    exact (prefixExtension_entry e t i).symm.trans (congrFun full (e i))
  obtain ⟨z,hz⟩ := exists_minor_of_linearIndependent_columns M inj
  refine ⟨z,?_⟩
  have coordinates : M.submatrix z id = Matrix.of (fun a b : Fin m =>
      eval x (pderiv (z a) (pivot01Equation
        (permutePairCoordinates (pivotPermutation j) (fun p => c (e b,p)))))) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, M, netGradientMatrix, d, σ,
      pivot01Equation_eval_pderiv]
  exact (congrArg Matrix.det coordinates).symm.trans_ne hz

/-- Set the omitted equations to zero in the project's genuine three-hyperplane ideal. -/
def prefixNet {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 4)
    (v : Fin 3 × Fin 10) : k := if v.1.val < n.val then c v else 0

private theorem prefixSpan {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 4) (j : Fin 10) :
    Ideal.span (Set.range fun i : Fin 3 => pivot01Equation (permutePairCoordinates (pivotPermutation j)
      (fun b => prefixNet c n (i,b)))) =
    Ideal.span (Set.range fun i : Fin n.val => pivot01Equation (permutePairCoordinates (pivotPermutation j)
      (fun b => c (Fin.castLE (show n.val ≤ 3 by omega) i,b)))) := by
  classical
  have zero : pivot01Equation (permutePairCoordinates (pivotPermutation j) (0 : Fin 10 → k)) = 0 := by
    have h : permutePairCoordinates (pivotPermutation j) (0 : Fin 10 → k) = 0 := by
      funext t
      unfold permutePairCoordinates
      generalize pivotPermutation j (Plucker.pairs t).val.1 = a
      generalize pivotPermutation j (Plucker.pairs t).val.2 = b
      fin_cases a <;> fin_cases b <;> simp [Plucker.entries]
    rw [h]
    simp [pivot01Equation,pivot01Value]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i.val < n.val
    · convert Ideal.subset_span (Set.mem_range_self (⟨i.val,hi⟩ : Fin n.val)) using 1
      simp [prefixNet,hi]
    · have absent : (fun b => prefixNet c n (i,b)) = (0 : Fin 10 → k) := by
        funext b
        simp [prefixNet,hi]
      change pivot01Equation (permutePairCoordinates (pivotPermutation j)
        (fun b => prefixNet c n (i,b))) ∈ Ideal.span _
      rw [absent,zero] <;> exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    convert Ideal.subset_span (Set.mem_range_self (Fin.castLE (show n.val ≤ 3 by omega) i)) using 1
    simp [prefixNet,i.isLt]

/-- The actual closed subscheme of each prefix is smooth in its expected relative dimension,
uniformly in the supplied smooth threefold and its original ground field. -/
theorem prefixNet_smoothOfRelativeDimension {k : Type u} [Field k] [IsAlgClosed k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 4) :
    SmoothOfRelativeDimension (6 - n.val)
      ((linearSectionIdeal k (coefficientLinearForms k (prefixNet c n))).subschemeι ≫ projToSpecCoeff k 9) := by
  apply linearSection_smoothOfRelativeDimension_of_charts_at
  intro j
  let e := Fin.castLEEmb (show n.val ≤ 3 by omega)
  let z := (Ideal.quotientEquivAlgOfEq k (prefixSpan c n j)).symm
  have iso := RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 6 - n.val))
  convert iso.1 _ z.toRingEquiv (prefixChart_locallyStandardSmooth e c j
    (no_degenerate_net_of_smoothExpectedSection c h)) using 1
  ext a
  exact (z.commutes a).symm

theorem prefixNet_topologicalKrullDim {k : Type u} [Field k] [IsAlgClosed k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 4) :
    topologicalKrullDim (linearSectionIdeal k (coefficientLinearForms k (prefixNet c n))).subscheme =
      ↑(6-n.val : ℕ) := by
  letI := prefixNet_smoothOfRelativeDimension c h n
  letI := coefficient_linearSection_nonempty (prefixNet c n)
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (6-n.val)
    ((linearSectionIdeal k (coefficientLinearForms k (prefixNet c n))).subschemeι ≫ projToSpecCoeff k 9)

/-- With no equations the Jacobian minor is the empty determinant, equal to one.
This gives the ambient smooth sixfold without a chosen smooth threefold section. -/
theorem prefixZero_smoothOfRelativeDimension {k : Type u} [Field k] [IsAlgClosed k]
    (c : Fin 3 × Fin 10 → k) :
    SmoothOfRelativeDimension 6
      ((linearSectionIdeal k (coefficientLinearForms k (prefixNet c 0))).subschemeι ≫ projToSpecCoeff k 9) := by
  have smoothEmpty (v : Fin 0 → MvPolynomial (Fin 6) k) :
      RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 6)
        (algebraMap k (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range v))) := by
    apply affineFiniteCut_locallyStandardSmooth v
    intro x hx
    exact ⟨Fin.castLEEmb (Nat.zero_le 6),Matrix.det_fin_zero.trans_ne one_ne_zero⟩
  apply linearSection_smoothOfRelativeDimension_of_charts_at
  intro j
  let z := (Ideal.quotientEquivAlgOfEq k (prefixSpan c 0 j)).symm
  have iso := RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 6))
  convert iso.1 _ z.toRingEquiv (smoothEmpty _) using 1
  ext a
  exact (z.commutes a).symm

end FanoThreefolds.PanelB
end
end

