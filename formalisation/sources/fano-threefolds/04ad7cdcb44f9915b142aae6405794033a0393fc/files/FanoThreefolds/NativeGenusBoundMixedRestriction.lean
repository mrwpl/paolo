import FanoThreefolds.PanelBMarkedExceptional
import FanoThreefolds.PanelBCartierCutDegree

open AlgebraicGeometry CategoryTheory TopologicalSpace DelPezzo
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)

universe u

namespace FanoThreefolds.PanelE.GenusBound.Section

variable {k : Type u} [Field k] {S X Y : Scheme.{u}}

/-- The subscheme defining the scheme-theoretic image of a surface
closed immersion has dimension two. -/
theorem surface_image_dim (j : S ⟶ X) [IsClosedImmersion j]
    (dim : topologicalKrullDim S = 2) :
    topologicalKrullDim j.ker.subscheme = 2 := by
  letI : IsIso j.toImage :=
    IsClosedImmersion.isIso_of_ker_eq j j.imageι j.toImage j.toImage_imageι
      (Scheme.IdealSheafData.ker_subschemeι j.ker).symm
  exact (IsHomeomorph.topologicalKrullDim_eq j.toImage
    j.toImage.homeomorph.isHomeomorph).symm.trans dim

private theorem cut_modules (s : X ⟶ Spec (.of k)) [IsProper s]
    (hd : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (dim : topologicalKrullDim D.subscheme ≤ 2)
    (U V : X.Modules) [u : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 U]
    [v : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 V] :
    letI := DelPezzo.invertible_pair U V
    picardIntersection k s (𝟙 X) 3 hd.le
      ![picardClass D,X.picardClass U u,X.picardClass V v] =
      intersectionNumber k s D.subschemeι 2 dim ![U,V] := by
  letI := DelPezzo.invertible_pair U V
  let L : Fin 3 → X.Modules := ![Stacks.Divisors.divisorSheaf D,U,V]
  letI hL (j : Fin 3) : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j) := by
    fin_cases j <;> dsimp [L] <;> infer_instance
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 hd.le L D dim
    ((Scheme.Modules.pullbackId X).app (Stacks.Divisors.divisorSheaf D))
  have eq : (fun j => X.picardClass (L j) (hL j)) =
      ![picardClass D,X.picardClass U u,X.picardClass V v] := by funext j; fin_cases j <;> rfl
  rw [← eq]
  refine (picardIntersection_picardClass k s (𝟙 X) 3 hd.le L).trans ?_
  refine Eq.trans (b := intersectionNumber k s D.subschemeι 2 dim
    (fun j => L j.succ)) (by simpa only [Category.comp_id] using cut) ?_
  exact intersectionNumber_congr_family k s D.subschemeι 2 dim
    (M := ![U,V]) (funext fun j => by fin_cases j <;> rfl)

private theorem restrict_modules (s : X ⟶ Spec (.of k)) [IsProper s]
    (j : S ⟶ X) [IsClosedImmersion j] (surf : IsSmoothProjectiveIntegralSurface (j ≫ s))
    (U V : X.Modules) [u : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 U]
    [v : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 V] :
    letI := DelPezzo.invertible_pair U V
    intersectionNumber k s j.ker.subschemeι 2 (surface_image_dim j surf.2.2).le ![U,V] =
      CubicPicard.form (j ≫ s) surf
        (schemePullbackClassHom j (X.picardClass U u))
        (schemePullbackClassHom j (X.picardClass V v)) := by
  letI : IsIntegral S := surf.1.toIsVariety.toIsIntegral
  letI := DelPezzo.invertible_pair U V
  let L := (Scheme.Modules.pullback j).obj U
  let M := (Scheme.Modules.pullback j).obj V
  letI := DelPezzo.invertible_pair L M
  have eu := CubicPicard.pullbackClass_of_iso j U L u inferInstance (Iso.refl _)
  have ev := CubicPicard.pullbackClass_of_iso j V M v inferInstance (Iso.refl _)
  rw [eu,ev]
  refine (intersectionNumber_subschemeι_ker_eq k s j 2 surf.2.2
    (surface_image_dim j surf.2.2).le ![U,V]).symm.trans ?_
  refine Eq.trans ?_ (surfacePicardForm_picardClass (j ≫ s) surf.2.2.le L M).symm
  exact intersectionNumber_congr_family k (j ≫ s) (𝟙 S) 2 surf.2.2.le
    (M := ![L,M]) (funext fun i => by fin_cases i <;> rfl)

/-- Compute an arbitrary pair of classes against an actual Cartier
surface, allowing a specified isomorphic copy over the base field. -/
theorem cartier_pair (s : X ⟶ Spec (.of k)) [IsProper s]
    (hd : topologicalKrullDim X = 3)
    (q : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface q)
    (j : S ⟶ X) [IsClosedImmersion j] (tri : j ≫ s = q)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (image : j.ker = D)
    (a b : X.picardGroup) :
    picardIntersection k s (𝟙 X) 3 hd.le ![picardClass D,a,b] =
      CubicPicard.form q surf (schemePullbackClassHom j a) (schemePullbackClassHom j b) := by
  subst q
  subst D
  obtain ⟨U,u,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf a
  obtain ⟨V,v,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf b
  letI := u.toAlgebraicGeometry
  letI := v.toAlgebraicGeometry
  exact (cut_modules s hd j.ker (surface_image_dim j surf.2.2).le U V).trans
    (restrict_modules s j surf U V)

/-- A common smooth Cartier section compares all mixed products of classes
identified on the section, even when the two threefolds differ. -/
theorem pair_transfer (s : X ⟶ Spec (.of k)) [IsProper s] (hd : topologicalKrullDim X = 3)
    (t : Y ⟶ Spec (.of k)) [IsProper t] (he : topologicalKrullDim Y = 3)
    (q : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface q)
    (j : S ⟶ X) [IsClosedImmersion j] (tri : j ≫ s = q)
    (i : S ⟶ Y) [IsClosedImmersion i] (face : i ≫ t = q)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (image : j.ker = D)
    (F : Y.IdealSheafData) [IsEffectiveCartierDivisor F] (image' : i.ker = F)
    (a b : X.picardGroup) (a' b' : Y.picardGroup)
    (ha : schemePullbackClassHom j a = schemePullbackClassHom i a')
    (hb : schemePullbackClassHom j b = schemePullbackClassHom i b') :
    picardIntersection k s (𝟙 X) 3 hd.le ![picardClass D,a,b] =
      picardIntersection k t (𝟙 Y) 3 he.le ![picardClass F,a',b'] := by
  rw [cartier_pair s hd q surf j tri D image,cartier_pair t he q surf i face F image',ha,hb]

end FanoThreefolds.PanelE.GenusBound.Section
