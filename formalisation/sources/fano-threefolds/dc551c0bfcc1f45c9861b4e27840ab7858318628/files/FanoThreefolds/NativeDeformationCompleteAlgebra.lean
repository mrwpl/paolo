import FanoThreefolds.NativeDeformationVanishingRestriction
import FanoThreefolds.NativeDeformationFibreSquare
import FanoThreefolds.NativeDeformationFiniteRestriction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules (pullbackPicardHom)
universe u
namespace FanoThreefolds.PanelF.Claude20261208


/-- Extend finitely many actual fibre classes at one rational point of an
affine base onto a single finitely generated subalgebra of the completion.
The algebra and both triangles of the fibre inclusion are retained. -/
theorem finite_picard_extension_from_complete_algebra {k A R : Type u} [Field k]
    [CommRing A] [IsNoetherianRing A] [CommRing R] [Algebra A R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] [Smooth f]
    (φ : A →+* k) (a : R →+* k) (ha : Function.Surjective a)
    [(RingHom.ker a).IsMaximal] [IsAdicComplete (RingHom.ker a) R]
    (fac : a.comp (algebraMap A R) = φ)
    (h₂ : ∀ c : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (pullback f (Spec.map (CommRingCat.ofHom φ))).ringCatSheaf).obj
        (SheafOfModules.unit (pullback f (Spec.map (CommRingCat.ofHom φ))).ringCatSheaf)) 2, c = 0)
    (s : Finset (pullback f (Spec.map (CommRingCat.ofHom φ))).picardGroup) :
    ∃ S : Subalgebra A R, S.FG ∧
      ∃ yS : Spec (.of k) ⟶ Spec (.of S),
        yS ≫ Spec.map (CommRingCat.ofHom (algebraMap A S)) = Spec.map (CommRingCat.ofHom φ) ∧
        ∃ j : pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶
              pullback f (Spec.map (CommRingCat.ofHom (algebraMap A S))),
          j ≫ pullback.fst _ _ = pullback.fst _ _ ∧
          j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yS ∧
          ∀ c ∈ s, ∃ a, pullbackPicardHom j a = c := by
  let y :=  Spec.map (CommRingCat.ofHom φ)
  let v := Spec.map (CommRingCat.ofHom a)
  let t := Spec.map (CommRingCat.ofHom (algebraMap A R))
  have vt : v ≫ t = y := by
    dsimp only [v, t, y]
    rw [← Spec.map_comp]
    exact congrArg (fun θ : A →+* k => Spec.map (CommRingCat.ofHom θ))
      fac
  let Z := pullback f y
  let z : Z ⟶ Spec (.of k) := pullback.snd f y
  obtain ⟨j, hf, hs, sq⟩ := fibre_into_base_change f y v t vt
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : IsLocallyNoetherian (fullBC₁₆ X f R) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst t f)
  have surj := surjective_picard_of_fibre_H2 a ha
    (pullback.fst t f) j z sq h₂
  obtain ⟨S, hS, jS, hX, hP, hc⟩ :=
    finite_fibre_restriction_descends (R := R) f j v z (pullback.fst f y) hf hs surj s
  refine ⟨S, hS, v ≫ Spec.map (CommRingCat.ofHom S.val.toRingHom), ?_, jS, hX, hP, hc⟩
  rw [Category.assoc, specMap_val₁₆, vt]

end FanoThreefolds.PanelF.Claude20261208
