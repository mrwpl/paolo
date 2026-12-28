import RationalCurves.KernelCoherence
import RationalCurves.ProjectiveEquations
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.ProjectiveSpaceTwistAmple
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.ProjectiveSpaceOverCoherentQuotientTwists

/-! Version 13, lines 148–155. One twist simultaneously bounds all
homogeneous degrees and generates the ambient annihilator. Express a section of
G(δ) first in adjoint form as an arrow O(-δ) ⟶ G. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {K : Type u} [Field K] {N : ℕ} {Y : Scheme.{u}}
  (q : Y ⟶ Spec (CommRingCat.of K))
  (j : Y ⟶ ProjectiveSpace N K)
  (hj : j ≫ (ProjectiveSpace N K ↘ Spec (CommRingCat.of K)) = q)
  {V : Y.Modules} (i : V ⟶ dualSheaf (Omega q))

abbrev annihilator :=
  Pfaffian.ambientKernel (ProjectiveSpace N K ↘ Spec (CommRingCat.of K)) q j hj i

structure BoundedSystem where
  equations : Equations j
  δ : ℕ
  pos : 0 < δ
  bounded : ∀ a, equations.deg a ≤ δ
  count : ℕ
  forms : Fin count → (projectiveSpaceTwist K N (-(δ : ℤ)) ⟶ annihilator q j hj i)
  generates : Epi (biproduct.desc forms)

theorem bounded_system [IsClosedImmersion j] [Nonempty Y] [V.IsCoherent] :
    Nonempty (BoundedSystem q j hj i) := by
  let p := (ProjectiveSpace N K ↘ Spec (CommRingCat.of K))
  have : LocallyOfFiniteType p := by unfold p; infer_instance
  have : IsLocallyNoetherian (ProjectiveSpace N K) := LocallyOfFiniteType.isLocallyNoetherian p
  let G := annihilator q j hj i
  let L := projectiveSpaceTwist K N 1
  have hL : IsAmple L := projectiveSpaceTwist_one_isAmple K N
  have : G.IsCoherent := Pfaffian.coherent p q j hj L hL i
  have : G.IsQuasicoherent := IsCoherent.quasicoherent
  have : G.IsFiniteType := IsCoherent.finiteType
  obtain ⟨E⟩ := finite_equations j
  obtain ⟨n, hn, t, φ, hφ⟩ := high_generators L hL G (E.bound j)
  have hn' := Nat.zero_lt_of_lt hn
  let e : projectiveSpaceTwist K N (-(n : ℤ)) ≅ L ^ (-(n : ℤ)) :=
    (projectiveSpaceOverTwist_zpowNegIso K N n hn').symm
  refine ⟨E, n, hn', fun a => (E.le_bound j a).trans hn.le,
    t, fun a => e.hom ≫ φ a, ?_⟩
  have he : biproduct.desc (fun a => e.hom ≫ φ a) =
      (biproduct.mapIso (fun _ : Fin t => e)).hom ≫ biproduct.desc φ := by
    refine biproduct.hom_ext' _ _ (fun a => ?_)
    simp
  rw [he]
  exact epi_comp _ _

end
end RationalCurves.Projective
