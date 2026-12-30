import RationalCurves.DifferentialEvaluation
import RationalCurves.AnnihilatorBaseChange
import RationalCurves.EulerBaseEvaluation

/-! The Pfaffian pairing evaluates to the polynomial in normalized
coordinates and their actual relative velocities. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Tangent
universe u
namespace RationalCurves.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {K : Type u} [Field K] {N n : ℕ} {X W Y : Scheme.{u}}
  {s : X ⟶ base K} {j : X ⟶ ProjectiveSpace N K} (hj : j ≫ proj K N = s)
  {A : (ProjectiveSpace N K).Opens} {B : W.Opens}
  {t : Y ⟶ base K} (p : W ⟶ Limits.pullback t s)
  (a : B ≤ right t s p ⁻¹ᵁ (j ⁻¹ᵁ A))

def velocity {S : Scheme.{u}} {r : W ⟶ S} (z : Γ(fields r,B)) (x : Γ(W,B)) : Γ(W,B) :=
  dualPair z le_rfl (Tangent.d r x)

theorem velocity_mul {S : Scheme.{u}} {r : W ⟶ S} (z : Γ(fields r,B)) (x y : Γ(W,B)) :
    velocity z (x*y) = x * velocity z y + y * velocity z x := by
  have h : Tangent.d r (x*y) = x • Tangent.d r y + y • Tangent.d r x :=
    (Omega.universalDerivation r).d_mul (X := Opposite.op B) x y
  unfold velocity
  rw [h, map_add, _root_.map_smul, _root_.map_smul,
    smul_eq_mul, smul_eq_mul]

variable [Smooth s] (z : Γ(fields (left t s p),B))

theorem value_diff (v : Γ(ProjectiveSpace N K,A)) :
    letI := Omega_isFiniteType s
    letI := isLocallyFree_omega_of_smooth s
    ambientValue (right t s p) a hj ((dRel t s p).app B z) (diff v) =
      velocity z (((right t s p ≫ j).appLE A B a).hom v) := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  have h : (Pfaffian.differential (proj K N) s j hj).app A (diff v) =
      Tangent.d s ((j.app A).hom v) :=
    Omega.squareToPushforward_app_d (proj K N) s j (𝟙 (base K)) (by rw [hj, Category.comp_id]) A v
  change evaluate (right t s p) a ((dRel t s p).app B z)
    ((Pfaffian.differential (proj K N) s j hj).app A (diff v)) = _
  rw [h, directional,Scheme.Hom.comp_appLE]
  rfl

variable {l : Fin (N+1)} (hl : A ≤ D K l)

def coordRing (f : W ⟶ ProjectiveSpace N K) (b : B ≤ f ⁻¹ᵁ A)
    (h : A ≤ D K l) : Γ(ProjectiveSpace N K,D K l) →+* Γ(W,B) :=
  (f.appLE A B b).hom.comp (restriction h)

theorem normalized_value (ω : EulerForm K (Fin (N+1)) n) :
    letI := Omega_isFiniteType s
    letI := isLocallyFree_omega_of_smooth s
    let ρ := coordRing (right t s p ≫ j) a hl
    let x := fun i => ρ (ratio K l i)
    ambientValue (right t s p) a hj ((dRel t s p).app B z)
      ((cot K N).res hl (expression ω l)) =
      ω.value (ρ.comp (scalarOn K l)) x (fun i => velocity z (x i)) := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  intro ρ x
  let ψ := ambientValue (right t s p) a hj ((dRel t s p).app B z)
  change ψ (sectionRes (cot K N) hl (expression ω l)) = _
  unfold expression EulerForm.value
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, diff_res,map_smulₛₗ,smul_eq_mul]
  unfold ψ
  rw [value_diff]
  exact congrArg (· * velocity z (x i)) (pull_divided l ρ (ω.coeff i) (ω.homogeneous i))

end
end RationalCurves.Projective
