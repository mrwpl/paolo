import RationalCurves.ConePointScale
import RationalCurves.ConeEulerLine

/-! The common-kernel description, now on the actual punctured cone,
over affine subopens in the regular locus of the distribution. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i]

def toFields {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
    (i : V ⟶ Tangent.fields (overField K X)) :
    upstairs E i ⟶ Tangent.fields (π₁ E) :=
  Tangent.incl (overField K X) (overField K X) (τ E) i

theorem Data.common_kernel (d : Data i) {U : X.Opens} {r : ℕ}
    (F : Pfaffian.SplitFrame i U r)
    {B : (punctured d.equations).Opens} {v : Γ(fibreLine d.equations,B)}
    (hv : IsFrame (fibreLine d.equations) B v)
    {A : (ProjectiveSpace d.N K).Opens} {l : Fin (d.N+1)}
    (a : B ≤ π₂ d.equations ⁻¹ᵁ (d.e.emb ⁻¹ᵁ A))
    (ha : IsAffineOpen A) (hl : A ≤ Projective.D K l) (hb : IsAffineOpen B)
    (hu : d.e.emb ⁻¹ᵁ A ≤ U) (z : Γ(Tangent.fields (π₁ d.equations),B)) :
    let w := Projective.inFrame hv (tupleSection d.equations)
    let ρ := Projective.coordRing (π₂ d.equations ≫ d.e.emb) a hl
    (∃ u, (toFields d.equations i).app B u = z) ↔
      ∀ j, (d.system.polynomial j).value (ρ.comp (Projective.scalarOn K l)) w
        (fun b => Projective.velocity z (w b)) = 0 := by
  have := smooth_τ d.equations
  obtain ⟨h₁,h₂⟩ := scale_tuple d.equations hv a hl
  exact d.system.homogeneous_criterion (τ d.equations) ha hl hb a F hu z _ h₁ h₂

end
end RationalCurves.Cone
