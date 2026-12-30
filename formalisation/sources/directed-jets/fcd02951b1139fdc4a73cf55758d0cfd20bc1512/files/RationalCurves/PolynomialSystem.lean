import RationalCurves.GlobalForms
import RationalCurves.EulerRepresentation
import RationalCurves.AffineGenerators
import RationalCurves.AdaptedFrames

/-! Version 13, lines 149–169. Attach the actual Euler polynomials to
the global generators and identify their span on the affine charts.
The surjectivity assertion only uses opens above the subbundle locus. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {K : Type u} [Field K] {N δ : ℕ} {Y : Scheme.{u}}
  {q : Y ⟶ base K} {j : Y ⟶ ProjectiveSpace N K}
  {hj : j ≫ proj K N = q} {V : Y.Modules} {i : V ⟶ dualSheaf (Omega q)}

def expression {e : ℕ} (b : EulerForm K (Fin (N+1)) e) (l : Fin (N+1)) :
    Γ(cot K N,D K l) :=
  ∑ a, divided l (b.coeff a) (b.homogeneous a) • diff (ratio K l a)

theorem represent_pos (h : 0 < δ) (ω : negLine K N δ ⟶ cot K N) :
    ∃ p : EulerForm K (Fin (N+1)) (δ-1), ∀ l : Fin (N+1),
      expression p l = ω.app _ (inverseFrame K δ l) := by
  cases δ with
  | zero => omega
  | succ n => exact represent ω

namespace BoundedSystem
variable (B : BoundedSystem q j hj i)
abbrev arrow (a : Fin B.count) : negLine K N B.δ ⟶ cot K N :=
  B.forms a ≫ Pfaffian.generatorsMap (proj K N) q j hj i

def polynomial (a : Fin B.count) : EulerForm K (Fin (N+1)) (B.δ-1) :=
  (represent_pos B.pos (B.arrow a)).choose

theorem chart_formula (a : Fin B.count) (l : Fin (N+1)) :
    expression (B.polynomial a) l = (B.arrow a).app _ (inverseFrame K B.δ l) :=
  (represent_pos B.pos (B.arrow a)).choose_spec l

theorem affine_exact [V.IsCoherent] [IsClosedImmersion j]
    {A : (ProjectiveSpace N K).Opens} (hA : IsAffineOpen A)
    {l : Fin (N+1)} (h : A ≤ D K l) (s : Γ(cot K N,A)) :
    (Pfaffian.restrictCovectors (proj K N) q j hj i).app A s = 0 ↔
      ∃ c : Fin B.count → Γ(ProjectiveSpace N K,A),
      ∑ a, c a • (cot K N).res h (expression (B.polynomial a) l) = s := by
  have : LocallyOfFiniteType (proj K N) := by unfold proj base; infer_instance
  have : IsLocallyNoetherian (ProjectiveSpace N K) :=
    LocallyOfFiniteType.isLocallyNoetherian (proj K N)
  have : (annihilator q j hj i).IsCoherent :=
    Pfaffian.coherent (proj K N) q j hj (projectiveSpaceTwist K N 1)
      (projectiveSpaceTwist_one_isAmple K N) i
  have hqc : (annihilator q j hj i).IsQuasicoherent := IsCoherent.quasicoherent
  unfold annihilator Pfaffian.ambientKernel at hqc
  simp only [B.chart_formula]
  exact Pfaffian.affine_kernel _ B.forms B.generates hA h
    (inverseFrame_basis K B.δ l) s

end BoundedSystem
end
end RationalCurves.Projective
