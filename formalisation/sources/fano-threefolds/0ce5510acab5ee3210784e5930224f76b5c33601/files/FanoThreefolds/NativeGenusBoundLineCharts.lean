import FanoThreefolds.NativeGenusBoundTangent
import FanoThreefolds.PanelEPointProjAtlasRestriction
import FanoThreefolds.PanelEPointProjAtlasTransitions

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas

universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
open Projection

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section
variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (i : Fin (n+1))

abbrev chart : Type u := Γ(Y,subschemeChart j i)

abbrev chartAlgebra : Algebra k (chart j i) :=
  (openCoeffHom (j ≫ projToSpecCoeff k n) (subschemeChart j i)).hom.toAlgebra

/-- Present the affine chart in all ambient variables, sending the pivot to one. -/
def normalized : MvPolynomial (Fin (n+1)) k →+* chart j i :=
  (chartPresentation j i).comp (dehomCoeff k i)

theorem normalized_C (r : k) :
    normalized j i (C r) =
      (openCoeffHom (j ≫ projToSpecCoeff k n) (subschemeChart j i)).hom r := by
  rw [normalized,RingHom.comp_apply,dehomCoeff_eq_aeval,MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq,chartPresentation_C] <;> rfl

theorem normalized_X (r : Fin (n+1)) : normalized j i (X r) = coordRatio j i r := rfl

theorem normalized_self : coordRatio j i i = 1 := by
  unfold coordRatio
  rw [dehomCoeff_X_self,map_one]

/-- Multiplying homogeneous terms by powers of the pivot homogenizes
an arbitrary chart polynomial without changing its value on that chart. -/
theorem homogenize_at (f : MvPolynomial (Fin (n+1)) k) :
    ∃ d : ℕ, ∃ G : polyGrading k n d, dehomCoeff k i G.val = dehomCoeff k i f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,⟨C c,isHomogeneous_C _ _⟩,rfl⟩
  | add a b ha hb =>
    obtain ⟨d,F,hf⟩ := ha
    obtain ⟨e,G,hg⟩ := hb
    let J : polyGrading k n (d+e) :=
      ⟨F.val * X i ^ e + X i ^ d * G.val,
        (F.property.mul (isHomogeneous_X_pow i e)).add ((isHomogeneous_X_pow i d).mul G.property)⟩
    refine ⟨d+e,J,?_⟩
    change dehomCoeff k i (F.val * X i ^ e + X i ^ d * G.val) = _
    rw [map_add,map_mul,map_mul,map_pow,map_pow,dehomCoeff_X_self,one_pow,one_pow,mul_one,
      one_mul,hf,hg,map_add]
  | mul_X f r h =>
    obtain ⟨d,G,hg⟩ := h
    refine ⟨d+1,⟨G.val * X r,G.property.mul (isHomogeneous_X k r)⟩,?_⟩
    change dehomCoeff k i (G.val * X r) = _
    rw [map_mul,hg,map_mul]

variable [IsClosedImmersion j]

theorem normalized_surjective : Function.Surjective (normalized j i) :=
  (chartPresentation_surjective j i).comp (dehom_surjective k i)

theorem chart_finite :
    letI := chartAlgebra j i
    Algebra.FiniteType k (chart j i) := by
  letI := chartAlgebra j i
  let f : MvPolynomial (Fin (n+1)) k →ₐ[k] chart j i :=
    { normalized j i with commutes' := normalized_C j i }
  exact Algebra.FiniteType.of_surjective f (normalized_surjective j i)

theorem chart_ext {B : Type v} [CommRing B] (f g : chart j i →+* B)
    (scalar : ∀ r : k, f (normalized j i (C r)) = g (normalized j i (C r)))
    (coordinates : ∀ r, f (coordRatio j i r) = g (coordRatio j i r)) : f = g := by
  have eq : f.comp (normalized j i) = g.comp (normalized j i) :=
    MvPolynomial.ringHom_ext (f := f.comp (normalized j i)) (g := g.comp (normalized j i))
      scalar coordinates
  ext x
  obtain ⟨a,rfl⟩ := normalized_surjective j i x
  exact DFunLike.congr_fun eq a

theorem homogeneous_surjective (x : chart j i) :
    ∃ d : ℕ, ∃ F : polyGrading k n d, normalized j i F.val = x := by
  obtain ⟨f,rfl⟩ := normalized_surjective j i x
  obtain ⟨d,G,e⟩ := homogenize_at i f
  exact ⟨d,G,congrArg (chartPresentation j i) e⟩

variable [IsIntegral Y] [Nonempty (subschemeChart j i)]

theorem normalized_zero_iff (d : ℕ) :
    ∀ F : polyGrading k n d, normalized j i F.val = 0 ↔
      F.val ∈ (j (genericPoint Y)).asHomogeneousIdeal := by
  rw [← Nat.mul_one d]
  intro F
  have e := QuadricNet.equationIdeal_le_iff_chart j i F
  exact ⟨fun h => LowGenus.mem_imagePrime_of_equation j d F (e.mpr h) (genericPoint Y),
    fun h => e.mp (equation_of_generic j _ F h)⟩

/-- Any normalized polynomial-valued point satisfying the homogeneous
image equations induces a homomorphism on the actual chart. -/
theorem chart_evaluation {B : Type v} [CommRing B] [Algebra k B] (v : Fin (n+1) → B)
    (one : v i = 1)
    (eqs : ∀ G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal, aeval v G = 0) :
    ∃ φ : chart j i →+* B, ∀ f, φ (normalized j i f) = aeval v f := by
  let g : MvPolynomial (Fin (n+1)) k →+* B := (aeval v).toRingHom
  have ev : g = (aeval (fun r => v (i.succAbove r)) :
      MvPolynomial (Fin n) k →ₐ[k] B).toRingHom.comp (dehomCoeff k i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change aeval v (C c) = aeval (fun r => v (i.succAbove r)) (dehomCoeff k i (C c))
      rw [dehomCoeff_eq_aeval,aeval_C,aeval_C,MvPolynomial.algebraMap_eq,aeval_C]
    · intro r
      change aeval v (X r : MvPolynomial (Fin (n+1)) k) =
        aeval (fun l => v (i.succAbove l)) (dehomCoeff k i (X r))
      rw [aeval_X]
      rcases Fin.eq_self_or_eq_succAbove i r with h | ⟨l,rfl⟩
      · rw [h,one,dehomCoeff_X_self,map_one]
      · rw [dehomCoeff_X_succAbove,aeval_X]
  have ker : RingHom.ker (normalized j i) ≤ RingHom.ker g := by
    intro f hf
    obtain ⟨d,G,e⟩ := homogenize_at i f
    have van : normalized j i G.val = 0 :=
      (congrArg (chartPresentation j i) e).trans (RingHom.mem_ker.mp hf)
    have val : g G.val = g f := by rw [ev,RingHom.comp_apply,RingHom.comp_apply,e]
    exact RingHom.mem_ker.mpr (val.symm.trans (eqs _ ((normalized_zero_iff j i d G).mp van)))
  exact ⟨(normalized j i).liftOfSurjective (normalized_surjective j i) ⟨g,ker⟩,
    (normalized j i).liftOfSurjective_comp_apply (normalized_surjective j i) ⟨g,ker⟩⟩

theorem chart_point_injective {K : Type v} [Field K] [Algebra k K] (φ : chart j i →+* K)
    (v : Fin (n+1) → K) (eq : ∀ f, φ (normalized j i f) = aeval v f)
    (rep : presents k (j (genericPoint Y)) v) : Function.Injective φ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  obtain ⟨d,F,rfl⟩ := homogeneous_surjective j i x
  exact (normalized_zero_iff j i d F).mpr ((rep d F).mp ((eq F.val).symm.trans h))

end
end FanoThreefolds.PanelE.GenusBound.GenericLine
