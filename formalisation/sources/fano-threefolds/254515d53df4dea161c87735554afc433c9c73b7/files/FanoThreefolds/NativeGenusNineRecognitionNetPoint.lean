import FanoThreefolds.NativeGenusNineRecognitionNetKernel

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open FanoThreefolds.PanelG.RegularCut (equationIdeal cutBaseInvertible)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusBound.Products

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {r : Seven k →ₗ[k] PlaneForms k 2}

theorem mem_equation_support {n d : ℕ} (F : polyGrading k n d)
    (x : AlgebraicGeometry.Proj (polyGrading k n)) :
    x ∈ (equationIdeal F).support ↔ F.val ∈ x.asHomogeneousIdeal.toIdeal := by
  let G := polyGrading k n
  let P := AlgebraicGeometry.Proj G
  let M : P.Modules := twistingSheaf G (d : ℤ)
  letI : Stacks.Ample.IsInvertibleModule P M := cutBaseInvertible k n d
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property M :=
    @FanoThreefolds.recognitionDivisorInvertible P M (cutBaseInvertible k n d)
  let comparison (n : ℕ) : Prop := ∀ f : G n,
    Stacks.Ample.nonvanishingLocus (X := P) (twistingSheaf G (n : ℤ)) (degreeSection G n f) =
      (Proj.basicOpen G f.val : Set P)
  have prod : comparison (d * 1) :=
    Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
      G (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n+1)) k) (d := 1) Nat.one_pos d
  have h : comparison d := (congrArg comparison (Nat.mul_one d)).mp prod
  have zero := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme (X := P) M
    (degreeSection G d F) x
  rw [h F] at zero
  change (F.val ∉ x.asHomogeneousIdeal.toIdeal) ↔ x ∉ (equationIdeal F).support at zero
  exact not_iff_not.mp zero.symm

theorem cubic_smul {D : Type*} [CommRing D] (c : D) (v : Six D) :
    cubic (c • v) = c^3 * cubic v := by
  simp only [cubic,Pi.smul_apply,smul_eq_mul]
  ring

@[simp] theorem cubic_zero {D : Type*} [CommRing D] : cubic (0 : Six D) = 0 := by
  simp [cubic]

@[simp] theorem cubic_sq {D : Type*} [CommRing D] (x : Vec D) : cubic (sq x) = 0 := by
  simp [cubic,sq]
  ring

theorem Frame.nonsingular_point [IsAlgClosed k] [CharZero k] (f : Frame r)
    (a : Vec (Six k)) (p : Vec (Seven k)) (n : Net a) :
    ∃ π : Seven k →ₗ[k] k, π f.z = 0 ∧ cubic (π ∘ f.y) ≠ 0 ∧
      ∀ t, onForms π (f.relation (a t,p t)).val = 0 := by
  obtain ⟨v,nonzero,rows⟩ := n.nonsingular
  obtain ⟨π,hy,hz⟩ := f.assign v 0
  refine ⟨π,hz,?_,fun t => ?_⟩
  · exact (congrArg cubic (show π ∘ f.y = v from funext hy)).trans_ne nonzero
  · rw [f.evaluate_z π hz,show (fun j => π (f.y j)) = v from funext hy]
    exact rows t

theorem Frame.lift_point (f : Frame r) {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsProper j]
    (F : Vec (Quad k)) (ker : (⨆ i, equationIdeal (F i)) = j.ker)
    (π : Seven k →ₗ[k] k) (nz : cubic (π ∘ f.y) ≠ 0)
    (van : ∀ t, onForms π (F t).val = 0) :
    ∃ x : X, ∀ L : Seven k, L.val ∈ (j x).asHomogeneousIdeal ↔ π L = 0 := by
  let h := (onForms π).toRingHom
  let I := RingHom.ker h
  have eval (L : Seven k) : L.val ∈ I ↔ π L = 0 := by
    change onForms π L.val = 0 ↔ _
    rw [onForms_val]
  let ξ : AlgebraicGeometry.Proj (polyGrading k 6) :=
    ⟨I.homogeneousCore (polyGrading k 6),(RingHom.ker_isPrime h).homogeneousCore, by
      intro le
      have zero : π ∘ f.y = 0 := funext fun i => (eval _).mp
        (Ideal.toIdeal_homogeneousCore_le _ I
          (le (HomogeneousIdeal.mem_irrelevant_of_mem (polyGrading k 6) Nat.one_pos
            (f.y i).property)))
      exact nz ((congrArg cubic zero).trans cubic_zero)⟩
  have hit : ξ ∈ (j.ker.support : Set _) := by
    rw [← ker,Scheme.IdealSheafData.support_iSup]
    apply Closeds.mem_iInf.mpr
    intro t
    exact (mem_equation_support (F t) ξ).mpr
      (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨2,(F t).property⟩
        (RingHom.mem_ker.mpr (van t)))
  rw [j.support_ker,j.isClosedMap.isClosed_range.closure_eq] at hit
  obtain ⟨x,hx⟩ := hit
  refine ⟨x,fun L => ?_⟩
  rw [hx,← eval]
  exact ⟨fun h => Ideal.toIdeal_homogeneousCore_le _ _ h,
    fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨1,L.property⟩ h⟩

/-- At the selected point it suffices to compare the vanishing of linear
forms. This also works at points with larger residue field. -/
theorem Frame.cubic_compare (f : Frame r) {D : Type v} [CommRing D] [IsDomain D] [Algebra k D]
    (π : Seven k →ₗ[k] k) (R : Seven k →ₗ[k] D)
    (nz : cubic (π ∘ f.y) ≠ 0) (h : ∀ x, R x = 0 ↔ π x = 0) :
    cubic (R ∘ f.y) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, π (f.y i) ≠ 0 := by
    by_contra! e
    exact nz ((congrArg cubic (show π ∘ f.y = 0 from funext e)).trans cubic_zero)
  let w := (π (f.y i))⁻¹ • f.y i
  have one : π w = 1 := (map_smul π _ _).trans (inv_mul_cancel₀ hi)
  have nw : R w ≠ 0 := fun hw => zero_ne_one (((h w).mp hw).symm.trans one)
  have values : R ∘ f.y = R w • (algebraMap k D ∘ (π ∘ f.y)) := by
    funext j
    have van : R (f.y j - π (f.y j) • w) = 0 :=
      (h _).mpr (by rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul,Algebra.smul_def] at van
    exact (sub_eq_zero.mp van).trans (mul_comm _ _)
  rw [values,cubic_smul,cubic_map]
  exact mul_ne_zero (pow_ne_zero 3 nw) ((map_ne_zero_iff _ (algebraMap k D).injective).mpr nz)

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
