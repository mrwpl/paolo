import FanoThreefolds.NativeGenusEightRecognitionLinearTests
import FanoThreefolds.NativeGenusEightRecognitionIndependentValues

open Matrix Module

universe u v w z w'
namespace FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
open API20261208.GenusEight

variable {k : Type u} [Field k]
    {V : Type v} [AddCommGroup V] [Module k V]
    {U : Type w} [AddCommGroup U] [Module k U]
    {P : Type z} [AddCommGroup P] [Module k P]
    {A : Type w'} [AddCommGroup A] [Module k A]

def Tests (k : Type u) [Field k] [Module k P] (a : Fin 15 → P) : Prop :=
  ∀ v : Fin 6 → k, ∃ r s : Fin 4 → k, ∀ x : k, ∀ t : Fin 3 → k,
    ∃ l : P →ₗ[k] k, l ∘ a = pack x (first t + r) (second t + s) v

theorem tests_span [FiniteDimensional k P] (dim : finrank k P = 10)
    (a : Fin 15 → P) (h : Tests k a) : Submodule.span k (Set.range a) = ⊤ := by
  let c : Fin 10 → Fin 15 := ![0,1,2,3,9,10,11,12,13,14]
  have ind : LinearIndependent k (a ∘ c) := by
    apply independent_of_tests
    intro v
    obtain ⟨r,s,eq⟩ := h ![v 4,v 5,v 6,v 7,v 8,v 9]
    obtain ⟨l,hl⟩ := eq (v 0) ![v 1-r 0,v 2-r 1,v 3-r 2]
    refine ⟨l,fun i => ?_⟩
    change (l ∘ a) (c i) = _
    rw [hl]
    fin_cases i <;> simp [c,pack,first]
  have top := ind.span_eq_top_of_card_eq_finrank ((Fintype.card_fin _).trans dim.symm)
  exact top_unique (top.ge.trans (Submodule.span_mono (Set.range_comp_subset_range _ _)))

theorem tests_independent (a : Fin 15 → P) (h : Tests k a) (c : Fin 15 → k)
    (eq : ∀ l : P →ₗ[k] k, ∑ i, c i * TestSlice.quadValues (l ∘ a) i = 0) :
    ∀ i, c i = 0 := by
  apply independent_values
  intro v
  obtain ⟨r,s,hv⟩ := h v
  refine ⟨r,s,fun x t => ?_⟩
  obtain ⟨l,hl⟩ := hv x t
  rw [← hl]
  exact eq l

private theorem extend_at (J : U →ₗ[k] P) (inj : Function.Injective J)
    (z : P) (hz : z ∉ LinearMap.range J) (l : U →ₗ[k] k) (x : k) :
    ∃ f : P →ₗ[k] k, f z = x ∧ ∀ u, f (J u) = l u := by
  obtain ⟨B,hB⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨f,ext,h⟩ := ((l.comp B).comp (LinearMap.range J).subtype).exists_extend_of_notMem hz x
  refine ⟨f,h,fun u => ?_⟩
  have equ : f (J u) = l (B (J u)) := LinearMap.congr_fun ext ⟨J u,u,rfl⟩
  exact equ.trans (congrArg l (LinearMap.congr_fun hB u))

theorem tests_from_jets (F : V →ₗ[k] U) (J : U →ₗ[k] P)
    (iF : Function.Injective F) (iJ : Function.Injective J)
    (L : U →ₗ[k] A) (hL : ∀ x, L (F x) = 0)
    (y : Fin 6 → V) (iy : LinearIndependent k y)
    (t : Fin 3 → U) (it : LinearIndependent k (L ∘ t))
    (z : P) (nz : z ∉ LinearMap.range J) (r s : Fin 4 → V) :
    Tests k (pack z (J ∘ (first t - F ∘ r)) (J ∘ (second t - F ∘ s)) ((J ∘ F) ∘ y)) := by
  intro v
  obtain ⟨g,hg⟩ := basis_tests iy v
  obtain ⟨B,hB⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr iF)
  let l := g.comp B
  refine ⟨-(g ∘ r),-(g ∘ s),fun x a => ?_⟩
  obtain ⟨m,hm⟩ := basis_tests it (fun i => a i - l (t i))
  let n := l + m.comp L
  have nf (w) : n (F w) = g w := by
    change g (B (F w)) + m (L (F w)) = g w
    rw [hL,map_zero,add_zero]
    exact congrArg g (LinearMap.congr_fun hB w)
  have nt (i) : n (t i) = a i := by
    change l (t i) + m ((L ∘ t) i) = a i
    rw [hm, add_comm, sub_add_cancel]
  obtain ⟨f,hz,hf⟩ := extend_at J iJ z nz n x
  refine ⟨f,?_⟩
  funext i
  fin_cases i <;> simp [pack,first,second,hz,hf,nf,nt,hg,sub_eq_add_neg]
  all_goals exact nf _

end FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
