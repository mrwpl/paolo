import RationalCurves.JetAlgebra.ConeVectorMinors
import RationalCurves.ParameterChart
import RationalCurves.SpecializeAffineBase
import MiyaokaMori.AlgebraicGeometry.Morphisms.ClosedPointResidueUnique

/-! A surviving polynomial seed minor forces the actual P1 parameter
to be nonconstant. Constant underlying maps into the closed original
K-point agree as morphisms on the reduced parameter open. The actual
cone minor criterion and injective localization give the contradiction. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [LocallyOfFiniteType (Cone.overField K X)]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)

theorem projective_parameter_nonconstant {U : X.Opens} (hU : IsAffineOpen U)
    {a : Γ(Cone.M e,U)} (ha : IsFrame (Cone.M e) U a)
    (α : Γ(X,U) →+* K) (hα : α.comp (Cone.fieldOn K U) = RingHom.id K)
    (s : Fin (N+1) → K) (P : Fin (N+1) → Polynomial K)
    (p : Polynomial K) (hp : p ≠ 0)
    (o : AffinePoint.space K ⟶ Extension.patch p)
    (h : Extension.patch p ⟶ Cone.punctured E)
    (hvec : h ≫ Cone.embed E =
      (Cone.vector (Cone.M e) hU a ((Extension.scalars p).comp α)
        (algebraMap (Polynomial K) (Localization.Away p) ∘ P)).left)
    (hseed : (AffinePoint.point hU α ≫ Cone.seed E) ≫ Cone.embed E =
      (Cone.vector (Cone.M e) hU a α s).left)
    (hzero : o ≫ h = AffinePoint.point hU α ≫ Cone.seed E)
    (φ : ProjectiveLine K ⟶ X)
    (hreal : Extension.inclusion p ≫ φ = h ≫ Cone.π₂ E)
    (hfield : φ ≫ Cone.overField K X = ProjectiveLine K ↘ Spec (CommRingCat.of K))
    (hminor : ∃ i j, Polynomial.C (s i) * P j ≠ Polynomial.C (s j) * P i) :
    ∃ z z', φ z ≠ φ z' := by
  classical
  letI : IsDomain (Localization.Away p) := Localization.Away.isDomain hp
  let q := AffinePoint.point hU α
  let t₀ : AffinePoint.space K := IsLocalRing.closedPoint K
  let x := q t₀
  have hq : q ≫ Cone.overField K X = 𝟙 _ := RationalCurves.Specialize.above_field hU α hα
  have hx : IsClosed ({x} : Set X) :=
    (pointEquivClosedPoint (Cone.overField K X) ⟨q,hq⟩).2
  by_contra! hn
  have hc : ∀ z, φ z = x := by
    intro z
    calc
      φ z = φ (Extension.inclusion p (o t₀)) := hn _ _
      _ = x := by
        change (o ≫ Extension.inclusion p ≫ φ) t₀ = x
        rw [hreal,← Category.assoc,hzero,Category.assoc,Cone.seed_right,Category.comp_id]
  let r := Spec.map (CommRingCat.ofHom (Extension.scalars p))
  let b := r ≫ q
  have heq : h ≫ Cone.π₂ E = b := by
    apply eq_of_constant_at_closedPoint (Cone.overField K X) x hx
    · intro z
      change (h ≫ Cone.π₂ E) z = x
      rw [← hreal]
      exact hc _
    · intro z
      change q (r z) = q t₀
      exact congrArg q (Subsingleton.elim _ _)
    · calc
        (h ≫ Cone.π₂ E) ≫ Cone.overField K X = r := by
          rw [← hreal,Category.assoc,hfield,Extension.inclusion_over]
        _ = b ≫ Cone.overField K X := by
          dsimp only [b]
          rw [Category.assoc,hq,Category.comp_id]
  let h₂ := b ≫ Cone.seed E
  have hsame : h ≫ Cone.π₂ E = h₂ ≫ Cone.π₂ E := by
    dsimp only [h₂]
    rw [Category.assoc,Cone.seed_right,Category.comp_id]
    exact heq
  have hv₂ : h₂ ≫ Cone.embed E =
      (Cone.vector (Cone.M e) hU a ((Extension.scalars p).comp α)
        ((Extension.scalars p) ∘ s)).left := by
    calc
      h₂ ≫ Cone.embed E = r ≫ ((q ≫ Cone.seed E) ≫ Cone.embed E) := by
        dsimp only [h₂,b]
        simp only [Category.assoc]
      _ = r ≫ (Cone.vector (Cone.M e) hU a α s).left := congrArg (r ≫ ·) hseed
      _ = _ := Cone.vector_change (Cone.M e) hU a α s (Extension.scalars p)
  obtain ⟨i,j,hij⟩ := hminor
  have hm := cone_vector_minors_of_second_eq E hU ha ((Extension.scalars p).comp α)
    (algebraMap (Polynomial K) (Localization.Away p) ∘ P) ((Extension.scalars p) ∘ s)
    h h₂ hvec hv₂ hsame i j
  apply hij
  apply IsLocalization.injective (Localization.Away p)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  rw [map_mul,map_mul]
  change Extension.scalars p (s i) * algebraMap (Polynomial K) (Localization.Away p) (P j) =
    Extension.scalars p (s j) * algebraMap (Polynomial K) (Localization.Away p) (P i)
  calc
    _ = algebraMap (Polynomial K) (Localization.Away p) (P j) * Extension.scalars p (s i) := mul_comm _ _
    _ = algebraMap (Polynomial K) (Localization.Away p) (P i) * Extension.scalars p (s j) := hm.symm
    _ = _ := mul_comm _ _

end
end RationalCurves.JetAlgebra
