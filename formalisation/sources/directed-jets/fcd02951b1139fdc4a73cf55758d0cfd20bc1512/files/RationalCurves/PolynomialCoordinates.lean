import MiyaokaMori.AlgebraicGeometry.Modules.Algebra.WeightedSymSectionsRingEquivSym
import MiyaokaMori.RingTheory.WeightedSymEquivMvPolynomial

/-! Coordinates for the graded sections ring on an affine open with
prescribed dual bases. We keep the formula on each generator. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000


open scoped DirectSum
open Scheme.weightedSymAlgebra
open MvPolynomial
variable {C : Scheme.{u}} {k r : ℕ} (V : Fin k → C.Modules)
  [∀ q, (V q).IsLocallyFree] [∀ q, (V q).IsFiniteType]
  {U : C.Opens} (hu : IsAffineOpen U)
  (b : ∀ q, Module.Basis (Fin r) Γ(C,U) Γ(dual (V q),U))

def symEquiv :=
  RingEquiv.ofBijective (symLiftHom V U) (symLiftHom_bijective V hu)

def polys : (Scheme.weightedSymAlgebra V).sectionsRing U ≃+*
    MvPolynomial (Σ _ : Fin k, Fin r) Γ(C,U) :=
  (symEquiv V hu).symm.trans (WeightedSym.equivMvPolynomial b).toRingEquiv

theorem polys_weight (m : ℕ) (z : (Scheme.weightedSymAlgebra V).sectionsRing U) :
    z ∈ (Scheme.weightedSymAlgebra V).sectionsGrading U m ↔
    (polys V hu b z).IsWeightedHomogeneous (fun a => a.1.val + 1) m := by
  obtain ⟨a,rfl⟩ := (symEquiv V hu).surjective z
  refine (symLiftHom_mem_sectionsGrading_iff V U (symLiftHom_bijective V hu).1 m a).trans ?_
  rw [polys,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact WeightedSym.mem_piece_iff_isWeightedHomogeneous b _ _ _

theorem polys_scalar (x : Γ(C,U)) :
    polys V hu b ((Scheme.weightedSymAlgebra V).sectionsUnitHom U x) =
      MvPolynomial.C x := by
  let y := algebraMap Γ(C,U) (SymmetricAlgebra Γ(C,U) (⨁ q, Γ(dual (V q),U))) x
  have h : symEquiv V hu y = (Scheme.weightedSymAlgebra V).sectionsUnitHom U x :=
    symLiftHom_algebraMap V U _
  rw [← h,polys,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact (WeightedSym.equivMvPolynomial b).commutes x

theorem polys_generator (q : Fin k) (j : Fin r) :
    polys V hu b (genSections V U q (b q j)) = X ⟨q,j⟩ := by
  have h : symEquiv V hu (WeightedSym.gen Γ(C,U) (genSectionsModule V U) q (b q j)) =
      genSections V U q (b q j) := symLiftHom_gen V U _ _
  rw [← h,polys,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact WeightedSym.equivMvPolynomial_gen_basis b _ _

end
end RationalCurves.Ambient
