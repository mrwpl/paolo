import RationalCurves.JetAlgebra.MixedIdealDictionary
import RationalCurves.JetAlgebra.CoherentDoubleFiltration
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.Stacks01ic

/-! Section-level kernel criteria for the actual affine cokernels, and
homogeneous decomposition of a sum of homogeneous ideals. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem mono_app_injective {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N) [Mono φ]
    (W : Y.Opens) : Function.Injective (φ.app W) := by
  let S := ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
  exact (ModulesLocLiftAux.sections_of_exact_mono S (ShortComplex.exact_cokernel φ) W).1

theorem affine_cokernel_zero_iff {Y : Scheme.{u}} {M N : Y.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    (V : Y.affineOpens) (x : Γ(N,V.1)) :
    (cokernel.π φ).app V.1 x = 0 ↔ ∃ y : Γ(M,V.1), φ.app V.1 y = x := by
  letI : (cokernel φ).IsQuasicoherent := (isQuasicoherent_kernel φ).2
  let S := ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
  exact ((gammaAffine_exact_iff S).mp (ShortComplex.exact_cokernel φ) V) x

theorem homogeneous_sup_components {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (I J : Ideal A)
    (hI : I.IsHomogeneous 𝒜) (hJ : J.IsHomogeneous 𝒜)
    (m : ℕ) (x : A) (hx : x ∈ 𝒜 m) (h : x ∈ I ⊔ J) :
    ∃ a b : 𝒜 m, (a : A) ∈ I ∧ (b : A) ∈ J ∧ x = (a : A)+(b : A) := by
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp h
  refine ⟨DirectSum.decompose 𝒜 a m,DirectSum.decompose 𝒜 b m,hI m ha,hJ m hb,?_⟩
  have ep := congrArg (GradedRing.proj 𝒜 m) he
  rw [map_add,GradedRing.proj_apply,GradedRing.proj_apply,GradedRing.proj_apply,
    DirectSum.decompose_of_mem_same 𝒜 hx] at ep
  exact ep.symm

end
end RationalCurves.JetAlgebra
