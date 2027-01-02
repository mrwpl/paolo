import RationalCurves.LinearCurveGrowth
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.Stacks0c4k_IsAmplePullbackIso
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.AmpleFiniteTypeQuotient
import MiyaokaMori.AlgebraicGeometry.Modules.Stacks0892_TensorPowSectionLocus

/-! Basepoint-free powers of ample lines and the behavior under pullback
of the uniform degree test on the original field's integral curves. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable {X Y : Scheme.{u}} {T H : X.Modules}

def Free (L : X.Modules) [L.IsLineBundle] : Prop :=
  ∀ x : X, ∃ s : Γ(L,⊤), x ∈ L.nonvanishingLocus s

variable [T.IsLineBundle] [H.IsLineBundle]

theorem Free.pull (ht : Free T) (i : Y ⟶ X) : Free ((Scheme.Modules.pullback i).obj T) := by
  intro y
  obtain ⟨s,h⟩ := ht (i y)
  exact ⟨sectionPullbackAlong i s,(mem_nonvanishingLocus_sectionPullbackAlong i T s y).mpr h⟩

theorem Free.section [Nonempty X] (ht : Free T) : ∃ s : Γ(T,⊤), s ≠ 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨s,h⟩ := ht x
  refine ⟨s,fun e => h ?_⟩
  change T.presheaf.germ ⊤ x trivial s ∈ _
  rw [e,map_zero]
  exact Submodule.zero_mem _

theorem Free.pow (ht : Free T) (n : ℕ) (hn : 0 < n) : Free (tensorPow T n) := by
  intro x
  obtain ⟨s,h⟩ := ht x
  exact ⟨tensorPowSection s n, by rwa [nonvanishingLocus_tensorPowSection T s hn]⟩

theorem ample_free (ht : IsAmple T) : ∃ n : ℕ, 0 < n ∧ Free (tensorPow T n) := by
  classical
  obtain ⟨t,m,s,hm,_,he⟩ := IsAmple.exists_finite_nonvanishingLocus_cover T ht
  let n := ∏ i, m i
  have hn : 0 < n := Finset.prod_pos fun i _ => hm i
  refine ⟨n,hn,fun x => ?_⟩
  have hx : x ∈ ⨆ i, (tensorPow T (m i)).nonvanishingLocus (s i) := he.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨q,hq⟩ : m i ∣ n := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have hpos : 0 < q := Nat.pos_of_ne_zero (fun h => by rw [hq,h,mul_zero] at hn; omega)
  let e := tensorPowMulIso T (m i) q ≪≫ eqToIso (congrArg (tensorPow T) hq.symm)
  exact ⟨e.hom.app ⊤ (tensorPowSection (s i) q),
    by rw [nonvanishingLocus_iso,nonvanishingLocus_tensorPowSection _ _ hpos]; exact hi⟩

end
end RationalCurves.Positivity
