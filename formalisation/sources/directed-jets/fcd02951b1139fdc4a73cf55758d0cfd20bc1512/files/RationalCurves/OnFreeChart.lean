import RationalCurves.ChartEvaluation

/-! Restriction of the ambient evaluation to the actual
closure, and reading a homogeneous section on a free chart. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)


variable {d f} {n r k : ℕ} (P Q : d.Plot f n r k)
variable [IsIntegral C] [NeZero k]

abbrev graded (d : Data i) (f : C ⟶ X) (k : ℕ) :=
  Ambient.algebra (d.curveLine f) k (d.N+1)

abbrev source (d : Data i) (f : C ⟶ X) (k ℓ : ℕ) := (graded d f k).part (ℓ * k.factorial)

variable (ℓ : ℕ)

def restriction : source d f k ℓ ⟶ P.sections ℓ :=
  let m := ℓ*k.factorial
  ProjectiveSections.compare (graded d f k) m ≫
    (pushforward (d.projective f k).hom).map
      ((pullbackPushforwardAdjunction P.ι).unit.app
        (Ambient.twist (d.curveLine f) k (d.N+1) m)) ≫
    (pushforwardComp P.ι (d.projective f k).hom).hom.app _

def base : C.affineOpens := ⟨Q.site.toOpens,Q.site.2⟩

abbrev domain := (d.projective f k).hom ⁻¹ᵁ Q.site.toOpens

theorem chart_full : ⊤ ≤ P.chart Q ⁻¹ᵁ P.ι ⁻¹ᵁ Q.domain := by
  change ⊤ ≤ P.chart Q ⁻¹ᵁ (P.π ⁻¹ᵁ Q.site.toOpens)
  rw [← P.chart_range Q,Scheme.Hom.preimage_opensRange]

def toFree :
    Ambient.twist (d.curveLine f) k (d.N+1) (ℓ * k.factorial) ⟶
      (pushforward (P.chart Q ≫ P.ι)).obj (Proj.twist Q.degree ((ℓ * k.factorial : ℕ) : ℤ)) :=
  OnChart.cutTwist (graded d f k) Q.base Q.cut Q.irrelevant (ℓ * k.factorial)
    (P.chart Q ≫ P.ι) (P.chart_ι Q).symm

def readFree (s : Γ(P.sections ℓ,Q.site.toOpens)) :
    Γ(Proj.twist Q.degree ((ℓ * k.factorial : ℕ) : ℤ),⊤) :=
  OnChart.read (P.chart Q) P.ι (P.toFree Q ℓ) Q.domain (P.chart_full Q) s

end
end RationalCurves.Cone.Data.Plot
