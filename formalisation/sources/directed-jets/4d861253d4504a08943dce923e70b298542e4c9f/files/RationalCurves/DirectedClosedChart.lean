import RationalCurves.DirectedRestrictions
import MiyaokaMori.AlgebraicGeometry.Proj.RelativeProj.ProjMapClosedImmersionOfSurjective
import MiyaokaMori.AlgebraicGeometry.Proj.WeightedProj.WeightedProjectiveSpaceIsIntegral

/-! The projectivised equations give a closed immersion from a free
weighted projective space. On an integral base its zero homogeneous
prime is a generic point. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3400
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)

namespace Plot
variable {d f} {n r k : ℕ} (P : d.Plot f n r k)

theorem irrelevant :
    HomogeneousIdeal.irrelevant P.degree ≤
      (HomogeneousIdeal.irrelevant ((d.gradedRing f k).grading P.site)).map P.cut := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro m hm q hq
  obtain ⟨z,hz,rfl⟩ := P.onto m q hq
  exact Ideal.mem_map_of_mem P.cut (HomogeneousIdeal.mem_irrelevant_of_mem _ hm hz)

def closed : Proj P.degree ⟶ Proj ((d.gradedRing f k).grading P.site) :=
  Proj.map P.cut P.irrelevant

instance closed_immersion : IsClosedImmersion P.closed :=
  Proj.isClosedImmersion_map P.cut P.irrelevant (fun m _ => P.onto m)

def includeFree : Proj P.degree ⟶ (d.projective f k).left :=
  P.closed ≫ (d.gradedRing f k).projChart P.site

variable [IsIntegral C] [NeZero k]

attribute [local instance] inhabited

theorem has_variable : ∃ (m : ℕ) (z : P.poly), 0 < m ∧ z ∈ P.degree m ∧ z ≠ 0 := by
  let b : Fin k × Fin (r+1) := (0,0)
  exact ⟨wt b,MvPolynomial.X b,Nat.succ_pos _,MvPolynomial.isWeightedHomogeneous_X _ wt b,
    MvPolynomial.X_ne_zero _⟩

instance integral : IsIntegral (Proj P.degree) :=
  Proj.isIntegral_of_isDomain P.degree P.has_variable

def point : Proj P.degree :=
  show ProjectiveSpectrum P.degree from
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := by
        intro e
        obtain ⟨m,z,hm,hz,hn⟩ := P.has_variable
        exact hn (show z ∈ (⊥ : HomogeneousIdeal P.degree) from
          e (HomogeneousIdeal.mem_irrelevant_of_mem _ hm hz)) }

theorem dense_point : closure ({P.point} : Set (Proj P.degree)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  apply (ProjectiveSpectrum.le_iff_mem_closure (𝒜 := P.degree) P.point q).mp
  exact (bot_le : (⊥ : HomogeneousIdeal P.degree) ≤ q.asHomogeneousIdeal)

def center : (d.projective f k).left := P.includeFree P.point

theorem zero_prime (z : (Ambient.algebra (d.curveLine f) k (d.N+1)).sectionsRing P.site.toOpens) :
    z ∈ (P.closed P.point).asHomogeneousIdeal ↔ P.cut z = 0 := Iff.rfl

end Plot
end
end RationalCurves.Cone.Data
