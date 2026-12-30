import RationalCurves.DualEmbedding
import RationalCurves.AmbientKernel

/-! Independent expanded tests of the ambient map on sections and forms. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Y P S : Scheme.{u}} (p : P ⟶ S) (q : Y ⟶ S) (j : Y ⟶ P) (hj : j ≫ p = q)
  {V : Y.Modules} (i : V ⟶ dualSheaf (Omega q))

theorem all_opens_checked (A : P.Opens) (w : Γ(Omega p,A)) :
    (∃ t : Γ(kernel ((Omega.squareToPushforward p q j (𝟙 S)
        (by rw [hj, Category.comp_id])) ≫ (pushforward j).map (transpose i)), A),
      (kernel.ι ((Omega.squareToPushforward p q j (𝟙 S) (by rw [hj, Category.comp_id])) ≫
        (pushforward j).map (transpose i))).app A t = w) ↔
    ∀ (B : Y.Opens) (h : B ≤ j ⁻¹ᵁ A) (v : Γ(V,B)),
      dualPair (i.app B v) le_rfl ((Omega q).res h
        ((Omega.squareToPushforward p q j (𝟙 S) (by rw [hj, Category.comp_id])).app A w)) = 0 :=
  kernel_sections p q j hj i A w

theorem differential_checked (A : P.Opens) (f : Γ(P,A))
    (B : Y.Opens) (h : B ≤ j ⁻¹ᵁ A) (v : Γ(V,B)) :
    dualPair (((Omega.squareToPushforward p q j (𝟙 S) (by rw [hj, Category.comp_id])) ≫
        (pushforward j).map (transpose i)).app A
      ((Omega.homEquivDerivation p (Omega p) (𝟙 _)).d (X := op A) f)) h v =
    dualPair (i.app B v) le_rfl ((Omega q).res h
      ((Omega.homEquivDerivation q (Omega q) (𝟙 _)).d (X := op (j ⁻¹ᵁ A)) ((j.app A).hom f))) :=
  restrict_d p q j hj i A f B h v

#check kernel_sections
#check all_opens_checked
#check differential_checked
#print axioms res_apply
#print axioms pair
#print axioms pair_res
#print axioms transposeSection
#print axioms transpose_eval
#print axioms transposeLinear
#print axioms transpose
#print axioms transpose_zero_iff
#print axioms transpose_twice
#print axioms precompose
#print axioms dual_mono
#print axioms differential
#print axioms restrictCovectors
#print axioms ambientKernel
#print axioms generatorsMap
#print axioms restriction_zero
#print axioms kernel_sections
#print axioms restrict_d
#print axioms all_opens_checked
#print axioms differential_checked
end
end RationalCurves.Pfaffian
