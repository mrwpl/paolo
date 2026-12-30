import RationalCurves.CoefficientExtension
import RationalCurves.ChartFibres

/-! On a split-frame locus the actual generators of the twisted
annihilator test membership after pullback to any affine test open.
We use no reducedness assumption on the test scheme. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open RationalCurves.Tangent
universe u
namespace RationalCurves.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {K : Type u} [Field K] {N d : ℕ} {X W : Scheme.{u}}
  {s : X ⟶ base K} {j : X ⟶ ProjectiveSpace N K} {hj : j ≫ proj K N = s}
  {V : X.Modules} {i : V ⟶ dualSheaf (Omega s)}
  {U : X.Opens} {A : (ProjectiveSpace N K).Opens} {B : W.Opens}
  (f : W ⟶ X) (a : B ≤ f ⁻¹ᵁ (j ⁻¹ᵁ A))
  [(Omega s).IsLocallyFree] [(Omega s).IsFiniteType]

def ambientValue (hj : j ≫ proj K N = s) (z : Γ((Scheme.Modules.pullback f).obj (dualSheaf (Omega s)),B)) :
    Γ(cot K N,A) →ₛₗ[((f ≫ j).appLE A B a).hom] Γ(W,B) where
  toFun x := evaluate f a z ((Pfaffian.differential (proj K N) s j hj).app A x)
  map_add' x y := by rw [map_add,map_add]
  map_smul' r x := by
    rw [Pfaffian.differential_smul, map_smulₛₗ, Scheme.Hom.comp_appLE]
    rfl

variable [V.IsCoherent] [IsClosedImmersion j] (D : BoundedSystem s j hj i)
  {l : Fin (N+1)} (ha : IsAffineOpen A) (hl : A ≤ Projective.D K l)
  (C : Pfaffian.SplitFrame i U d) (hU : j ⁻¹ᵁ A ≤ U) (hb : IsAffineOpen B)

include ha C hU hb in
theorem BoundedSystem.field_on_chart
    (z : Γ((Scheme.Modules.pullback f).obj (dualSheaf (Omega s)),B)) :
    (∃ v, ((Scheme.Modules.pullback f).map i).app B v = z) ↔
      ∀ t, ambientValue f a hj z ((cot K N).res hl (expression (D.polynomial t) l)) = 0 := by
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  rw [field_iff f a C hU (ha.preimage j) hb]
  constructor
  · intro h t
    refine h _ ((D.affine_exact ha hl _).mpr ?_)
    refine ⟨fun b => if t = b then 1 else 0,?_⟩
    simp
  · intro h v hv
    obtain ⟨y,rfl⟩ := Pfaffian.differential_surjective (proj K N) s j hj ha v
    obtain ⟨r,hy⟩ := (D.affine_exact ha hl y).mp hv
    change ambientValue f a hj z y = 0
    rw [← hy,map_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [map_smulₛₗ,h,smul_zero]

end
end RationalCurves.Projective
