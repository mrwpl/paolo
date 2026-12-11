import FanoThreefolds.ClaudeGenusEightExistenceUnit03

/-! The literal cut over a field-valued coefficient point is the cartesian fibre of the
universal family. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap)

universe u

namespace FanoThreefolds.PanelE.Claude20261209.GenusEight.Ring
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

theorem comap_cut {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S)
    (L : Fin 5 → polyGrading R 14 1) (L' : Fin 5 → polyGrading S 14 1)
    (hL : ∀ i, MvPolynomial.map h (L i).val = (L' i).val) :
    (cut R L).comap (projModelMap 14 h) = cut S L' := by
  simp only [cut, grass, Scheme.IdealSheafData.comap_sup, comap_iSup]
  congr 1
  · congr 1; funext i; exact comap_formIdeal h _ _ (map_quadrics h i)
  · congr 1; funext i; exact comap_formIdeal h _ _ (hL i)

theorem ambient_cartesian {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    IsPullback (projModelMap 14 f) (projToSpecCoeff S 14) (projToSpecCoeff R 14)
      (Spec.map (CommRingCat.ofHom f)) := by
  rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
    Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
  exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec R S 14 f).flip

theorem closed_square {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    (J : X.IdealSheafData) (h : I.comap f = J) :
    ∃ g : J.subscheme ⟶ I.subscheme, IsPullback g J.subschemeι I.subschemeι f := by
  subst J
  let g := Scheme.IdealSheafData.subschemeMap _ _ f (I.le_map_comap f)
  have q : IsPullback (I.comap f).subschemeι g f I.subschemeι :=
    IsPullback.of_iso_pullback ⟨by simp [g]⟩ (I.comapIso f)
      (I.comapIso_hom_fst f) (I.comapIso_hom_snd f)
  exact ⟨g, q.flip⟩

/-- The universal projection. -/
abbrev project (k : Type u) [CommRing k] : (univ k).subscheme ⟶ Space k :=
  (univ k).subschemeι ≫ projToSpecCoeff (Coeff k) 14

/-- **Fibre comparison.** -/
theorem fibre_cartesian (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 5 → Lin K) :
    ∃ g : (cutIdeal L).subscheme ⟶ (univ k).subscheme,
      IsPullback g ((cutIdeal L).subschemeι ≫ projToSpecCoeff K 14) (project k) (point k L) := by
  have eq : (univ k).comap (projModelMap 14 (specialize k L)) = cutIdeal L := by
    rw [univ, comap_cut (specialize k L) (uLin k) L (map_uLin k L)]
    exact cut_field K L
  obtain ⟨g, sq⟩ := closed_square (univ k) (projModelMap 14 (specialize k L)) _ eq
  exact ⟨g, sq.paste_vert (ambient_cartesian (specialize k L))⟩

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight.Ring
