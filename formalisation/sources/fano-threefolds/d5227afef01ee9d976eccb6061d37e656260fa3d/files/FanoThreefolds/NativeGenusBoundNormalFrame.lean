import FanoThreefolds.NativeGenusBoundNormalSection
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.HullExtensionUniqueness
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TorsionFree
import StacksFrontier.AlgebraicGeometry.ReflexiveHull.DualStalk
import StacksFrontier.AlgebraicGeometry.FiberRank.GenericPoint
import StacksFrontier.AlgebraicGeometry.InvertibleLocallyFree.Basic
import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! A generic frame of functionals trivializes a rank-two bundle
with two independent global sections and constant global functions. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Module
open Stacks.AlgebraicGeometry.ReflexiveModules
universe u v
namespace FanoThreefolds.PanelE.GenusBound.Conic.GenericNormal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem two_by_two {K : Type u} [Field K] {M : Type v} [AddCommGroup M]
    [Module K M] (dim : finrank K M = 2) (a b : M →ₗ[K] K)
    (v w : M) (ind : a v * b w ≠ b v * a w) : Function.Injective (a.prod b) := by
  letI : Module.Finite K M := Module.finite_of_finrank_pos (by omega : 0 < finrank K M)
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank K M = finrank K (K × K) by rw [dim,finrank_prod,finrank_self])).mpr
  rintro ⟨x,y⟩
  let det := a v * b w - b v * a w
  have nz : det ≠ 0 := sub_ne_zero.mpr ind
  refine ⟨((x * b w - y * a w)/det) • v + ((y * a v - x * b v)/det) • w,?_⟩
  apply Prod.ext
  · change a _ = x
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff nz]
    unfold det
    ring
  · change b _ = y
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff nz]
    unfold det
    ring

private theorem onto_pair {K : Type u} [Field K] {M N : Type v}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (many : 2 ≤ finrank K M) (one : finrank K N = 1) (a b : M →ₗ[K] N)
    (inj : Function.Injective (a.prod b)) : Function.Surjective (a.prod b) := by
  letI : Module.Finite K M := Module.finite_of_finrank_pos (by omega : 0 < finrank K M)
  letI : Module.Finite K N := Module.finite_of_finrank_pos (by omega : 0 < finrank K N)
  have h : finrank K M = finrank K (N × N) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_
    rw [finrank_prod,one]
    exact many
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp inj

variable {T : Scheme.{u}} [IsIntegral T] (E : T.Modules)

private def genericFunctional (a : E ⟶ functions T) :
    E.presheaf.stalk (genericPoint T) →ₗ[T.functionField] T.functionField :=
  (unitStalkEquiv T (genericPoint T)).symm.toLinearMap.comp (stalkHom a (genericPoint T))

private theorem genericFunctional_germ (a : E ⟶ functions T)
    (U : T.Opens) (h : genericPoint T ∈ U) (v : Γ(E,U)) :
    genericFunctional E a (E.presheaf.germ U (genericPoint T) h v) = atGeneric E a U h v :=
  (congrArg (unitStalkEquiv T (genericPoint T)).symm
    (stalkHom_germAt a (genericPoint T) U h v)).trans
    (unitStalkEquiv_symm_germAt T (genericPoint T) U h (a.val.app (op U) v))

variable [E.IsQuasicoherent] [E.IsFiniteType]
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]

theorem separate (a b : E ⟶ functions T) (ind : IndependentPair E a b) (U : T.Opens)
    (v w : Γ(E,U)) (h₀ : a.app U v = a.app U w) (h₁ : b.app U v = b.app U w) :
    v = w := by
  by_cases h : genericPoint T ∈ U
  · letI : Stacks.FiniteLocallyFree.IsFiniteLocallyFree.{u,u,u} (R := T.ringCatSheaf) E :=
      Stacks.InvertibleLocallyFree.finiteLocallyFree_isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank
        T.sheaf.obj T.ringCatSheaf.property E 2
    have tf := AlgebraicGeometry.isTorsionFree_of_isFlat E
      (Scheme.Modules.isFlat_of_isFiniteLocallyFree E)
    apply AlgebraicGeometry.injective_generic_germ_of_isTorsionFree E tf h
    have dim : finrank T.functionField (E.presheaf.stalk (genericPoint T)) = 2 := by
      rw [← Scheme.Modules.fiberRank_genericPoint_eq_finrank_stalk E]
      exact Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank E 2 _
    obtain ⟨V,η,p,q,ne⟩ := ind
    let g := E.presheaf.germ V (genericPoint T) η
    have rank : genericFunctional E a (g p) * genericFunctional E b (g q) ≠
        genericFunctional E b (g p) * genericFunctional E a (g q) := by
      simpa only [g,genericFunctional_germ] using ne
    apply two_by_two dim (genericFunctional E a) (genericFunctional E b) (g p) (g q) rank
    apply Prod.ext
    · exact (genericFunctional_germ E a U h v).trans
        ((congrArg (T.presheaf.germ U (genericPoint T) h) h₀).trans
          (genericFunctional_germ E a U h w).symm)
    · exact (genericFunctional_germ E b U h v).trans
        ((congrArg (T.presheaf.germ U (genericPoint T) h) h₁).trans
          (genericFunctional_germ E b U h w).symm)
  · exact (AlgebraicGeometry.subsingleton_sections_of_notMem_genericPoint E U h).elim _ _

private theorem sections_comp (a : E ⟶ functions T) (x : Γ(E,⊤))
    (q : functions T ⟶ functions T)
    (hq : a.app ⊤ x = ((functions T).unitHomEquiv q).eval (op ⊤)) :
    E.unitHomEquiv.symm (Stacks.Divisors.sectionsOfTop E x) ≫ a = q := by
  let v := Stacks.Divisors.sectionsOfTop E x
  have h := (Scheme.Modules.unitHomEquiv_symm_comp_eq_iff v
    ((functions T).unitHomEquiv q) a).2 (Scheme.Modules.sections_ext_of_eval_top (by
      change a.app ⊤ (v.eval (op ⊤)) = _
      exact (congrArg (a.app ⊤) (Stacks.Divisors.sectionsOfTop_eval_top E x)).trans hq))
  exact h.trans ((functions T).unitHomEquiv.symm_apply_apply q)

theorem trivial_of_sections {k : Type u} [Field k] (p : T ⟶ Spec (.of k))
    (many : 2 ≤ finrank k (globalSectionsOverField k p E))
    (one : finrank k (globalSectionsOverField k p (functions T)) = 1)
    (a b : E ⟶ functions T) (ind : IndependentPair E a b) :
    Nonempty (E ≅ functions T ⊞ functions T) := by
  let A := (globalSectionsOverFieldMap k p a).hom
  let B := (globalSectionsOverFieldMap k p b).hom
  have inj : Function.Injective (A.prod B) := by
    intro x y h
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    exact separate E a b ind ⊤ x y h₀ h₁
  have onto := onto_pair many one A B inj
  have lift (r s : functions T ⟶ functions T) :
      ∃ u : functions T ⟶ E, u ≫ a = r ∧ u ≫ b = s := by
    obtain ⟨x,hx⟩ := onto (((functions T).unitHomEquiv r).eval (op ⊤),
      ((functions T).unitHomEquiv s).eval (op ⊤))
    have h₀ := congrArg Prod.fst hx
    have h₁ := congrArg Prod.snd hx
    exact ⟨E.unitHomEquiv.symm (Stacks.Divisors.sectionsOfTop E x),
      sections_comp E a x r h₀,sections_comp E b x s h₁⟩
  obtain ⟨m,ma,mb⟩ := lift (𝟙 _) 0
  obtain ⟨n,na,nb⟩ := lift 0 (𝟙 _)
  have right : biprod.desc m n ≫ biprod.lift a b = 𝟙 _ := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc,ma,mb,na,nb]
  have left : biprod.lift a b ≫ biprod.desc m n = 𝟙 E := by
    let u := biprod.lift a b ≫ biprod.desc m n
    have h : u ≫ biprod.lift a b = 𝟙 E ≫ biprod.lift a b := by
      rw [show u = biprod.lift a b ≫ biprod.desc m n from rfl,Category.assoc,right,
        Category.comp_id,Category.id_comp]
    have h₀ : u ≫ a = 𝟙 E ≫ a := by
      simpa only [Category.assoc,biprod.lift_fst] using congrArg (· ≫ biprod.fst) h
    have h₁ : u ≫ b = 𝟙 E ≫ b := by
      simpa only [Category.assoc,biprod.lift_snd] using congrArg (· ≫ biprod.snd) h
    refine Scheme.Modules.hom_ext_iff.mpr fun U => ?_
    ext x
    exact separate E a b ind U _ _
      (congrArg (fun t : E ⟶ functions T => t.app U x) h₀)
      (congrArg (fun t : E ⟶ functions T => t.app U x) h₁)
  exact ⟨⟨biprod.lift a b,biprod.desc m n,left,right⟩⟩

end
end FanoThreefolds.PanelE.GenusBound.Conic.GenericNormal
