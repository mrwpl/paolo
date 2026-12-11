import FanoThreefolds.ClaudeDeformationInvariantsUnit16

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_comp_apply pullbackPicardHom_id)
universe u
namespace FanoThreefolds.PanelF.Claude20261208

/-- If restriction from the full base change to the specified fibre is
surjective, every finite set of fibre classes extends on one finite type
base. Both projection triangles refer to the given fibre. -/
theorem finite_fibre_restriction_descends {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {X F P : Scheme.{u}} (f : X ⟶ Spec (.of A)) [CompactSpace X] [QuasiSeparatedSpace X]
    (i : F ⟶ fullBC₁₆ X f R) (v : P ⟶ Spec (.of R)) (z : F ⟶ P) (j : F ⟶ X)
    (h₁ : i ≫ pullback.fst _ f = z ≫ v) (h₂ : i ≫ pullback.snd _ f = j)
    (hsurj : Function.Surjective (pullbackPicardHom i)) (s : Finset F.picardGroup) :
    ∃ S : Subalgebra A R, S.FG ∧
      ∃ iS : F ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap A S))),
        iS ≫ pullback.fst _ _ = j ∧
        iS ≫ pullback.snd _ _ = z ≫ v ≫ Spec.map (CommRingCat.ofHom S.val.toRingHom) ∧
        ∀ c ∈ s, ∃ a, pullbackPicardHom iS a = c := by
  classical
  let lift := Function.surjInv hsurj
  have lift_eq (c : F.picardGroup) : pullbackPicardHom i (lift c) = c :=
    Function.rightInverse_surjInv hsurj c
  obtain ⟨S, hS, classes⟩ := exists_descent_finset₁₆ X f (s.image lift)
  let e := pullbackSymmetry (Spec.map (CommRingCat.ofHom (algebraMap A S))) f
  refine ⟨S, hS, i ≫ toSub₁₆ X f S ≫ e.hom, ?_, ?_, ?_⟩
  · simp only [e, Category.assoc, pullbackSymmetry_hom_comp_fst, toSub_snd₁₆, h₂]
  · simp only [e, Category.assoc, pullbackSymmetry_hom_comp_snd, toSub_fst₁₆]
    rw [← Category.assoc, h₁, Category.assoc]
  · intro c hc
    obtain ⟨a, ha⟩ := classes (lift c) (Finset.mem_image_of_mem lift hc)
    refine ⟨pullbackPicardHom e.inv a, ?_⟩
    rw [pullbackPicardHom_comp_apply, pullbackPicardHom_comp_apply,
      ← pullbackPicardHom_comp_apply e.hom e.inv, e.hom_inv_id, pullbackPicardHom_id]
    exact (congrArg (pullbackPicardHom i) ha).trans (lift_eq c)

end FanoThreefolds.PanelF.Claude20261208
