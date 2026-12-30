import RationalCurves.OnFreeChart

/-! On the good chart the global restriction is literally
the graded quotient map on the coefficient polynomials. -/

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

variable (ℓ : ℕ)

def substitute (s : Γ(source d f k ℓ,Q.site.toOpens)) : Q.degree (ℓ*k.factorial) :=
  let z := (graded d f k).sectionsOf Q.site.toOpens (ℓ*k.factorial) s
  ⟨Q.cut z.1,Q.cut.map_mem z.2⟩

theorem substitute_onto : Function.Surjective (Q.substitute ℓ) := by
  rintro ⟨q,hq⟩
  obtain ⟨a,ha,h⟩ := Q.onto _ q hq
  obtain ⟨s,hs⟩ := (ProjectiveSections.grading_bijective (graded d f k) (ℓ*k.factorial)
    Q.base).2 ⟨a,ha⟩
  refine ⟨s,Subtype.ext ?_⟩
  exact (congrArg Q.cut (congrArg Subtype.val hs)).trans h

theorem read_eval (s : Γ(source d f k ℓ,Q.site.toOpens)) :
    P.readFree Q ℓ ((P.restriction ℓ).app Q.site.toOpens s) =
      Proj.twistSection Q.degree (Q.substitute ℓ s).1 (Q.substitute ℓ s).2 := by
  let m := ℓ*k.factorial
  let G := Ambient.twist (d.curveLine f) k (d.N+1) m
  change OnChart.read (P.chart Q) P.ι (P.toFree Q ℓ) Q.domain (P.chart_full Q)
    (Tangent.along P.ι G Q.domain
      ((ProjectiveSections.compare (graded d f k) m).app Q.base.1 s)) = _
  rw [ProjectiveSections.compare_eval (graded d f k) m Q.base,OnChart.read_unit]
  exact OnChart.cut_value (graded d f k) Q.base Q.cut Q.irrelevant m
    (P.chart Q ≫ P.ι) (P.chart_ι Q).symm (P.chart_full Q) s

theorem covers_free (hk : 2 ≤ k) (hl : 0 < ℓ) :
    Function.Surjective (fun s => P.readFree Q ℓ ((P.restriction ℓ).app Q.site.toOpens s)) := by
  intro t
  obtain ⟨q,hq⟩ := (Q.twist_bijective hk (dvd_mul_left k.factorial ℓ)
    (Nat.mul_pos hl (Nat.factorial_pos _))).2 t
  obtain ⟨s,rfl⟩ := Q.substitute_onto ℓ q
  exact ⟨s,(P.read_eval Q ℓ s).trans hq⟩

end
end RationalCurves.Cone.Data.Plot
