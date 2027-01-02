import RationalCurves.GlobalHomogeneousSections
import RationalCurves.AmbientBaseChange

/-! For k at least two, each of the two graded rings in
a plot has at least two variables, including when the rank
of the directed bundle is one. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3400
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

namespace ProjectiveSections
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {m k r : ℕ}
    {R : Type u} [CommRing R] [IsDomain R]

theorem polynomial [NeZero r] (hk : 2 ≤ k) (e : A ≃+* Parameters k (Fin r) R)
    (he : ∀ d a, a ∈ 𝒜 d ↔ (e a).IsWeightedHomogeneous wt d)
    (hd : k.factorial ∣ m) (hm : 0 < m) :
    Function.Bijective (fun a : 𝒜 m => Proj.twistSection 𝒜 a.1 a.2) := by
  apply bijective 𝒜 wt e he (⟨0,by omega⟩,0) (⟨1,by omega⟩,0) _ _ hm
  · intro h
    exact Nat.zero_ne_one (congrArg (fun t : Fin k × Fin r => t.1.val) h)
  · exact fun t => dvd_trans (Nat.dvd_factorial (Nat.succ_pos _) t.1.isLt) hd

end ProjectiveSections

namespace Ambient
variable {C : Scheme.{u}} [IsIntegral C] {L : C.Modules} [L.IsLineBundle]
  {U A : C.Opens} {x : Γ(L,U)} (k r : ℕ) [NeZero r]

theorem twist_bijective (hk : 2 ≤ k) (h : IsFrame L U x) (a : A ≤ U)
    (ha : IsAffineOpen A) [Nonempty A] {m : ℕ} (hd : k.factorial ∣ m) (hm : 0 < m) :
    Function.Bijective (fun z : (algebra L k r).sectionsGrading A m =>
      Proj.twistSection ((algebra L k r).sectionsGrading A) z.1 z.2) :=
  ProjectiveSections.polynomial _ hk (localPoly k r h a ha) (local_weight k r h a ha) hd hm

end Ambient

namespace Cone.Data.Plot

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)


variable {d f} {n r k : ℕ} (P : d.Plot f n r k) [IsIntegral C]
attribute [local instance] inhabited

theorem twist_bijective (hk : 2 ≤ k) {m : ℕ} (hd : k.factorial ∣ m) (hm : 0 < m) :
    Function.Bijective (fun z : P.degree m => Proj.twistSection P.degree z.1 z.2) := by
  apply ProjectiveSections.polynomial P.degree (r := r+1) (R := Γ(C,P.site.toOpens))
    hk (RingEquiv.refl _) _ hd hm
  exact fun _ _ => Iff.rfl

end Cone.Data.Plot
end
end RationalCurves
