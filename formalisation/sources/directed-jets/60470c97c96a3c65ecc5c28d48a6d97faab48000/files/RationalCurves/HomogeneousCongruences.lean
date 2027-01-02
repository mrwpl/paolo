import RationalCurves.SeedScalars

/-! The two stated congruences on the ambient tuple represent precisely
the same functor as the lifted directed arcs of the seed chart. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}

namespace Data.Chart
variable {d} (P : d.Chart n r)

open Jets
variable {R : Type u} [CommRing R] (α : Γ(X,P.c.base) →+* R) {k : ℕ}

def origin (x : Fin (d.N+1) → Trunc R (k+1)) : Prop :=
  ∀ j, atZero k (x j) = α (P.seedValues j)

def pfaffEquations (x : Fin (d.N+1) → Trunc R (k+1)) : Prop :=
  ∀ j, (d.system.polynomial j).value
    (((reduce k).comp Polynomial.C).comp (α.comp (fieldOn K P.c.base)))
    (cut (Nat.le_succ k) ∘ x) (speed ∘ x) = 0

def satisfies (x : Fin (d.N+1) → Trunc R (k+1)) : Prop :=
  P.origin α x ∧ P.coneEquations α x ∧ P.pfaffEquations α x

variable {f : Γ(punctured d.equations,P.c.domain) →+* Trunc R (k+1)}

theorem arc_origin (hf : P.c.BasedArc α f) : P.origin α (f ∘ P.w) :=
  fun j => hf.2 (P.w j)

theorem arc_cone (hf : P.c.BasedArc α f) : P.coneEquations α (f ∘ P.w) := by
  apply (P.through_seed α _ (P.arc_origin α hf)).mpr
  refine ⟨f,⟨hf,rfl⟩,?_⟩
  intro g hg
  apply AffinePoint.point_inj P.c.affine
  apply (cancel_mono (embed d.equations)).mp
  rw [P.to_vector _ g ((P.c.pointed α g).mp hg.1).1,
    P.to_vector _ f ((P.c.pointed α f).mp hf).1,hg.2]

theorem arc_pfaff (hf : P.c.BasedArc α f) :
    P.c.DirectedArc α f ↔ P.pfaffEquations α (f ∘ P.w) := by
  rw [P.pfaffian, P.scalar_arc α hf, and_iff_right hf]
  rfl

theorem from_tuple (x : Fin (d.N+1) → Trunc R (k+1)) :
    P.satisfies α x ↔ ∃! f : Γ(punctured d.equations,P.c.domain) →+* Trunc R (k+1),
      P.c.DirectedArc α f ∧ f ∘ P.w = x := by
  constructor
  · rintro ⟨h0,h1,h2⟩
    obtain ⟨f,⟨hf,he⟩,hu⟩ := (P.through_seed α x h0).mp h1
    exact ⟨f,⟨(P.arc_pfaff α hf).mpr (he.symm ▸ h2),he⟩,fun g hg => hu g ⟨hg.1.1,hg.2⟩⟩
  · rintro ⟨f,⟨hf,rfl⟩,_⟩
    exact ⟨P.arc_origin α hf.1,P.arc_cone α hf.1,(P.arc_pfaff α hf.1).mp hf⟩

def ambientEquiv (k : ℕ) :
    {f : Γ(punctured d.equations,P.c.domain) →+* Trunc R (k+1) // P.c.DirectedArc α f} ≃
    {x : Fin (d.N+1) → Trunc R (k+1) // P.satisfies α x} :=
  Equiv.ofBijective (fun f => ⟨f.val ∘ P.w,P.arc_origin α f.property.1,
    P.arc_cone α f.property.1,(P.arc_pfaff α f.property.1).mp f.property⟩)
    ⟨fun f g he => Subtype.ext (((P.through_seed α _ (P.arc_origin α g.property.1)).mp
      (P.arc_cone α g.property.1)).unique
        ⟨f.property.1,congrArg Subtype.val he⟩ ⟨g.property.1,rfl⟩),
      fun x => by
        obtain ⟨f,⟨hf,he⟩,_⟩ := (P.from_tuple α x.val).mp x.property
        exact ⟨⟨f,hf⟩,Subtype.ext he⟩⟩

end Data.Chart
end Cone
end
end RationalCurves
