import FanoThreefolds.ClaudeDeformationInvariantsUnit45
import FanoThreefolds.ClaudeDeformationInvariantsUnit43
import FanoThreefolds.APIDeformationRelationUnit02
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Unit 46: assembly of the comparison data from actual fibre squares

Everything here is phrased with actual cartesian squares of schemes (`IsPullback`):
* `core_of_squares₄₆`: two actual Fano families over connected bases of finite type, related by
  one common rational fibre `W` (on which the restriction of every class of the first total space
  is the restriction of a class of the second), give the comparison data of `compare_of_core₄₅`
  between a rational fibre of the first and a rational fibre of the second.  Kernels are
  controlled by the kernel constancy of Unit 37 on each base.
* `core_of_data₄₆`: the geometric glue — the families are base changes of `D` along `T ⟶ B` and
  `Spec R ⟶ B` (`R` regular Noetherian domain), joined on an open `V ⊆ Spec R` mapping to `T`;
  classes are extended from the preimage of `V` by Tag 0BD9 (Unit 43).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_comp_apply pullbackPicardHom_id)

variable {k : Type u} [Field k]

theorem pullbackPicardHom_inv_hom₄₆ {X Y : Scheme.{u}} (e : X ≅ Y) (x : Y.picardGroup) :
    pullbackPicardHom e.inv (pullbackPicardHom e.hom x) = x := by
  rw [← pullbackPicardHom_comp_apply, e.inv_hom_id, pullbackPicardHom_id]
  rfl

theorem injective_pullbackPicardHom_iso₄₆ {X Y : Scheme.{u}} (e : X ≅ Y) :
    Function.Injective (pullbackPicardHom e.hom) := by
  intro a b hab
  rw [← pullbackPicardHom_inv_hom₄₆ e a, ← pullbackPicardHom_inv_hom₄₆ e b, hab]

/-- The anticanonical class pulls back to the anticanonical class along an over-isomorphism. -/
theorem pullback_antiClass₄₆ {X Z : SchemeOverField k} (hX : FanoMember X) (hZ : FanoMember Z)
    (e : X.obj ≅ Z.obj) (tri : e.hom ≫ Z.map = X.map) :
    pullbackPicardHom e.hom (antiClass₄₅ Z hZ) = antiClass₄₅ X hX := by
  obtain ⟨projZ, smZ, dimZ, _⟩ := id hZ
  letI := projZ
  letI := smZ
  letI : MMP.Mori.IsVariety k Z.map := projZ.toIsVariety
  letI : SmoothOfRelativeDimension 3 Z.map :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety Z.map 3 dimZ
  letI : Stacks.Ample.IsInvertibleModule Z.obj (canonicalBundle Z.map) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms Z.map 3
  have hZinv : Stacks.SheafOfModules.IsInvertible Z.obj.presheaf Z.obj.ringCatIsSheaf
      (sheafDual (canonicalBundle Z.map)) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
      (PanelG.threefoldAnticanonicalInvertible Z.map dimZ)
  have hPinv := Stacks.RingedSpace.modulePullback_isInvertible_of e.hom.toLRSHom.toShHom
    (sheafDual (canonicalBundle Z.map)) hZinv
  have h1 : pullbackPicardHom e.hom (antiClass₄₅ Z hZ) =
      X.obj.picardClass ((Scheme.Modules.pullback e.hom).obj
        (sheafDual (canonicalBundle Z.map))) hPinv :=
    Stacks.SheafOfModules.pullbackPicardHom_picardClass _ _ _
  rw [h1]
  exact (Scheme.picardClass_eq_iff _ _ _ _ _).2
    ⟨PanelE.pointBase_anticanonicalIso X.map Z.map e tri⟩

/-- Fibre restriction of the relative anticanonical class is the anticanonical class. -/
theorem fibreRestrict_relAnti₄₆ {S : Scheme.{u}} {σ : S ⟶ Spec (.of k)}
    (F : FanoFamily S σ) [ConnectedSpace S] (s₀ : Spec (.of k) ⟶ S) (hs₀ : s₀ ≫ σ = 𝟙 _)
    (s : Spec (.of k) ⟶ S) (hs : s ≫ σ = 𝟙 _) :
    fibreRestrict₃₇ F s (relAnticanonicalClass₄₄ F s₀ hs₀) =
      antiClass₄₅ (fiberObject F.f s) (F.fano s hs) := by
  have hinv := isInvertible_fibre₃₇ F _ (relAnticanonical_invertible F s₀ hs₀) s
  have e1 : fibreRestrict₃₇ F s (relAnticanonicalClass₄₄ F s₀ hs₀) =
      (fiberObject F.f s).obj.picardClass _ hinv :=
    Stacks.SheafOfModules.pullbackPicardHom_picardClass _ _ _
  rw [e1]
  exact ((fiberObject F.f s).obj.picardClass_eq_iff _ _ _ _).2
    ⟨fibreAnticanonicalIso F s₀ hs₀ s⟩

/-- Facts about an actual fibre square of a Fano family. -/
theorem square_kernel₄₆ {S : Scheme.{u}} {σ : S ⟶ Spec (.of k)} (F : FanoFamily S σ)
    {p : Spec (.of k) ⟶ S} {X : SchemeOverField k} {j : X.obj ⟶ F.total}
    (sq : IsPullback j X.map F.f p) (a : F.total.picardGroup) :
    pullbackPicardHom j a = 0 ↔ fibreRestrict₃₇ F p a = 0 := by
  have hj : sq.isoPullback.hom ≫ pullback.fst F.f p = j := IsPullback.isoPullback_hom_fst sq
  have e : pullbackPicardHom j a =
      pullbackPicardHom sq.isoPullback.hom (pullbackPicardHom (pullback.fst F.f p) a) := by
    rw [← pullbackPicardHom_comp_apply, hj]
  rw [e]
  change _ ↔ pullbackPicardHom (pullback.fst F.f p) a = 0
  constructor
  · intro h
    apply injective_pullbackPicardHom_iso₄₆ sq.isoPullback
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

theorem square_anti₄₆ {S : Scheme.{u}} {σ : S ⟶ Spec (.of k)} (F : FanoFamily S σ)
    [ConnectedSpace S] (s₀ : Spec (.of k) ⟶ S) (hs₀ : s₀ ≫ σ = 𝟙 _)
    {p : Spec (.of k) ⟶ S} (hp : p ≫ σ = 𝟙 _) {X : SchemeOverField k} (hX : FanoMember X)
    {j : X.obj ⟶ F.total} (sq : IsPullback j X.map F.f p) :
    pullbackPicardHom j (relAnticanonicalClass₄₄ F s₀ hs₀) = antiClass₄₅ X hX := by
  have hj : sq.isoPullback.hom ≫ pullback.fst F.f p = j := IsPullback.isoPullback_hom_fst sq
  have e : pullbackPicardHom j (relAnticanonicalClass₄₄ F s₀ hs₀) =
      pullbackPicardHom sq.isoPullback.hom
        (pullbackPicardHom (pullback.fst F.f p) (relAnticanonicalClass₄₄ F s₀ hs₀)) := by
    rw [← pullbackPicardHom_comp_apply, hj]
  rw [e]
  exact (congrArg (pullbackPicardHom sq.isoPullback.hom)
    (fibreRestrict_relAnti₄₆ F s₀ hs₀ p hp)).trans
    (pullback_antiClass₄₆ hX (F.fano p hp) sq.isoPullback (IsPullback.isoPullback_hom_snd sq))

/-- **Assembly from actual fibre squares.** -/
theorem core_of_squares₄₆ [IsAlgClosed k] [CharZero k]
    {T E : Scheme.{u}} {σT : T ⟶ Spec (.of k)} {σE : E ⟶ Spec (.of k)}
    (FT : FanoFamily T σT) (FE : FanoFamily E σE) [LocallyOfFiniteType σT] [ConnectedSpace T]
    [LocallyOfFiniteType σE] [ConnectedSpace E]
    {t₁ t₂ : Spec (.of k) ⟶ T} {e₁ e₂ : Spec (.of k) ⟶ E}
    (ht₁ : t₁ ≫ σT = 𝟙 _) (ht₂ : t₂ ≫ σT = 𝟙 _) (he₁ : e₁ ≫ σE = 𝟙 _) (he₂ : e₂ ≫ σE = 𝟙 _)
    {X Z W : SchemeOverField k} (hX : FanoMember X) (hZ : FanoMember Z) (hW : FanoMember W)
    (jX : X.obj ⟶ FT.total) (sX : IsPullback jX X.map FT.f t₁)
    (jZ : Z.obj ⟶ FE.total) (sZ : IsPullback jZ Z.map FE.f e₁)
    (mT : W.obj ⟶ FT.total) (sWT : IsPullback mT W.map FT.f t₂)
    (mE : W.obj ⟶ FE.total) (sWE : IsPullback mE W.map FE.f e₂)
    (ext : ∀ a, ∃ e, pullbackPicardHom mT a = pullbackPicardHom mE e)
    (s : Finset X.obj.picardGroup) (hs : ∀ c ∈ s, ∃ a, pullbackPicardHom jX a = c) :
    ∃ (G : Type (u + 1)) (_ : AddCommGroup G)
      (α : G →+ X.obj.picardGroup) (β : G →+ Z.obj.picardGroup),
      (∀ g, α g = 0 ↔ β g = 0) ∧ (∀ c ∈ s, ∃ g, α g = c) ∧
      ∃ κ, α κ = antiClass₄₅ X hX ∧ β κ = antiClass₄₅ Z hZ := by
  let Hm : FT.total.picardGroup × FE.total.picardGroup →+ W.obj.picardGroup :=
    (pullbackPicardHom mT).comp (AddMonoidHom.fst _ _) -
      (pullbackPicardHom mE).comp (AddMonoidHom.snd _ _)
  have hmem : ∀ g : FT.total.picardGroup × FE.total.picardGroup, g ∈ Hm.ker ↔
      pullbackPicardHom mT g.1 = pullbackPicardHom mE g.2 := by
    intro g
    rw [AddMonoidHom.mem_ker]
    change pullbackPicardHom mT g.1 - pullbackPicardHom mE g.2 = 0 ↔ _
    exact sub_eq_zero
  refine ⟨Hm.ker, inferInstance,
    (pullbackPicardHom jX).comp ((AddMonoidHom.fst _ _).comp Hm.ker.subtype),
    (pullbackPicardHom jZ).comp ((AddMonoidHom.snd _ _).comp Hm.ker.subtype), ?_, ?_, ?_⟩
  · rintro ⟨⟨a, e⟩, hg⟩
    have hg' := (hmem _).1 hg
    change pullbackPicardHom jX a = 0 ↔ pullbackPicardHom jZ e = 0
    rw [square_kernel₄₆ FT sX, square_kernel₄₆ FE sZ,
      fibreRestrict_eq_zero_iff₃₇ FT a ht₁ ht₂, fibreRestrict_eq_zero_iff₃₇ FE e he₁ he₂,
      ← square_kernel₄₆ FT sWT, ← square_kernel₄₆ FE sWE, hg']
  · intro c hc
    obtain ⟨a, rfl⟩ := hs c hc
    obtain ⟨e, he⟩ := ext a
    exact ⟨⟨(a, e), (hmem _).2 he⟩, rfl⟩
  · refine ⟨⟨(relAnticanonicalClass₄₄ FT t₁ ht₁, relAnticanonicalClass₄₄ FE e₁ he₁),
      (hmem _).2 ?_⟩, ?_, ?_⟩
    · exact (square_anti₄₆ FT t₁ ht₁ ht₂ hW sWT).trans
        (square_anti₄₆ FE e₁ he₁ he₂ hW sWE).symm
    · exact square_anti₄₆ FT t₁ ht₁ ht₁ hX sX
    · exact square_anti₄₆ FE e₁ he₁ he₁ hZ sZ

/-- The base change of an actual Fano family. -/
noncomputable def baseFamily₄₆ {B : Scheme.{u}} {b : B ⟶ Spec (.of k)}
    (D : FanoFamily B b) {T : Scheme.{u}} (g : T ⟶ B) : FanoFamily T (g ≫ b) where
  total := pullback D.f g
  f := pullback.snd D.f g
  smooth := (API20261208.deformation_base_change B b D T (g ≫ b) g rfl).1
  proper := (API20261208.deformation_base_change B b D T (g ≫ b) g rfl).2.1
  fano p hp := ((API20261208.deformation_base_change B b D T (g ≫ b) g rfl).2.2 p hp).2

/-- A fibre square of `f` at `p ≫ g` is a fibre square of the base change `f_S` at `p`. -/
theorem isPullback_fibre₄₆ {Y B S P : Scheme.{u}} (f : Y ⟶ B) (g : S ⟶ B)
    (q : Spec (.of k) ⟶ B) (p : Spec (.of k) ⟶ S) (hq : p ≫ g = q)
    (fst : P ⟶ Y) (w : P ⟶ Spec (.of k)) (hP : IsPullback fst w f q)
    (j : P ⟶ pullback f g) (hj1 : j ≫ pullback.fst f g = fst)
    (hj2 : j ≫ pullback.snd f g = w ≫ p) :
    IsPullback j w (pullback.snd f g) p :=
  IsPullback.of_right (by rw [hj1, hq]; exact hP) hj2 (IsPullback.of_hasPullback f g)

/-- Rational points in the image of an open set under a morphism locally of finite type lift. -/
theorem exists_rational_lift₄₆ [IsAlgClosed k] {B T : Scheme.{u}} (g : T ⟶ B)
    [LocallyOfFiniteType g] (W' : Set T) (hW' : IsOpen W') (q : Spec (.of k) ⟶ B)
    (hq : q (IsLocalRing.closedPoint k) ∈ g '' W') :
    ∃ q' : Spec (.of k) ⟶ T, q' ≫ g = q ∧ q' (IsLocalRing.closedPoint k) ∈ W' := by
  classical
  obtain ⟨x, hxW, hx⟩ := hq
  obtain ⟨z, hz1, -⟩ := @AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback _ _ _ g q x
    (IsLocalRing.closedPoint k) hx
  have hJ := LocallyOfFiniteType.jacobsonSpace (pullback.snd g q)
  have hopen : IsOpen ((pullback.fst g q) ⁻¹' W') := hW'.preimage (pullback.fst g q).continuous
  have hne : ((pullback.fst g q) ⁻¹' W').Nonempty := ⟨z, by
    show pullback.fst g q z ∈ W'
    rw [hz1]; exact hxW⟩
  obtain ⟨w, hwW, hwc⟩ := nonempty_inter_closedPoints hne hopen.isLocallyClosed
  have hwc' : IsClosed ({w} : Set (pullback g q : Scheme.{u})) := hwc
  refine ⟨pointOfClosedPoint (pullback.snd g q) w hwc' ≫ pullback.fst g q, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  · have h1 : (pointOfClosedPoint (pullback.snd g q) w hwc' ≫ pullback.fst g q)
        (IsLocalRing.closedPoint k) = pullback.fst g q w :=
      (AlgebraicGeometry.Scheme.Hom.comp_apply _ _ _).trans
        (congrArg _ (pointOfClosedPoint_apply _ _ _ _))
    exact (congrArg (· ∈ W') h1).mpr hwW

/-- **Geometric glue.** -/
theorem core_of_data₄₆ [IsAlgClosed k] [CharZero k] {B : Scheme.{u}} {b : B ⟶ Spec (.of k)}
    (D : FanoFamily B b) {x y : Spec (.of k) ⟶ B} (hx : x ≫ b = 𝟙 _) (hy : y ≫ b = 𝟙 _)
    {T : Scheme.{u}} (tT : T ⟶ B) [ConnectedSpace T] [LocallyOfFiniteType (tT ≫ b)]
    (t₁ : Spec (.of k) ⟶ T) (ht₁ : t₁ ≫ tT = y)
    (j : pullback D.f y ⟶ pullback D.f tT) (hj1 : j ≫ pullback.fst D.f tT = pullback.fst D.f y)
    (hj2 : j ≫ pullback.snd D.f tT = pullback.snd D.f y ≫ t₁)
    {R : Type u} [CommRing R] [IsDomain R] [IsRegularRing R]
    (eE : Spec (.of R) ⟶ B) [LocallyOfFiniteType (eE ≫ b)]
    (xE : Spec (.of k) ⟶ Spec (.of R)) (hxE : xE ≫ eE = x)
    (V : (Spec (.of R)).Opens) (h : V.toScheme ⟶ T) (hV : h ≫ tT = V.ι ≫ eE)
    (v : Spec (.of k) ⟶ V.toScheme) (hv : v ≫ V.ι ≫ eE ≫ b = 𝟙 _)
    (s : Finset (fiberObject D.f y).obj.picardGroup)
    (hs : ∀ c ∈ s, ∃ a, pullbackPicardHom j a = c) :
    ∃ (G : Type (u + 1)) (_ : AddCommGroup G)
      (α : G →+ (fiberObject D.f y).obj.picardGroup)
      (β : G →+ (fiberObject D.f x).obj.picardGroup),
      (∀ g, α g = 0 ↔ β g = 0) ∧ (∀ c ∈ s, ∃ g, α g = c) ∧
      ∃ κ, α κ = antiClass₄₅ _ (D.fano y hy) ∧ β κ = antiClass₄₅ _ (D.fano x hx) := by
  classical
  have : Smooth D.f := D.smooth
  let FT := baseFamily₄₆ D tT
  let FE := baseFamily₄₆ D eE
  have ht₁' : t₁ ≫ tT ≫ b = 𝟙 _ := by rw [← Category.assoc, ht₁, hy]
  have he₁' : xE ≫ eE ≫ b = 𝟙 _ := by rw [← Category.assoc, hxE, hx]
  let e₂ : Spec (.of k) ⟶ Spec (.of R) := v ≫ V.ι
  let t₂ : Spec (.of k) ⟶ T := v ≫ h
  have he₂ : e₂ ≫ eE ≫ b = 𝟙 _ := by
    simpa only [e₂, Category.assoc] using hv
  have hq : t₂ ≫ tT = e₂ ≫ eE := by
    simp only [t₂, e₂, Category.assoc, hV]
  have ht₂ : t₂ ≫ tT ≫ b = 𝟙 _ := by
    rw [← Category.assoc, hq, Category.assoc]; exact he₂
  -- the square at `y`
  have sX : IsPullback j (fiberObject D.f y).map FT.f t₁ :=
    isPullback_fibre₄₆ D.f tT y t₁ ht₁ (pullback.fst D.f y) (pullback.snd D.f y)
      (IsPullback.of_hasPullback _ _) j hj1 hj2
  -- the square at `x`
  let jZ : pullback D.f x ⟶ pullback D.f eE :=
    pullback.lift (pullback.fst D.f x) (pullback.snd D.f x ≫ xE)
      (by rw [pullback.condition, Category.assoc, hxE])
  have sZ : IsPullback jZ (fiberObject D.f x).map FE.f xE :=
    isPullback_fibre₄₆ D.f eE x xE hxE (pullback.fst D.f x) (pullback.snd D.f x)
      (IsPullback.of_hasPullback _ _) jZ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  -- the middle fibre
  let W := fiberObject FE.f e₂
  have hW : FanoMember W := FE.fano e₂ he₂
  let mE : W.obj ⟶ pullback D.f eE := pullback.fst FE.f e₂
  have sWE : IsPullback mE W.map FE.f e₂ := IsPullback.of_hasPullback _ _
  let U : (pullback D.f eE).Opens := (pullback.snd D.f eE) ⁻¹ᵁ V
  have hHw : (U.ι ≫ pullback.fst D.f eE) ≫ D.f = ((pullback.snd D.f eE ∣_ V) ≫ h) ≫ tT := by
    rw [Category.assoc, Category.assoc, hV, ← Category.assoc (pullback.snd D.f eE ∣_ V),
      morphismRestrict_ι, Category.assoc, pullback.condition]
  let H : U.toScheme ⟶ pullback D.f tT :=
    pullback.lift (U.ι ≫ pullback.fst D.f eE) ((pullback.snd D.f eE ∣_ V) ≫ h) hHw
  have hcondE : mE ≫ pullback.snd D.f eE = W.map ≫ e₂ := pullback.condition
  have hrange : Set.range mE ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show (pullback.snd D.f eE) (mE z) ∈ V
    rw [← Scheme.Hom.comp_apply, hcondE, Scheme.Hom.comp_apply]
    show (v ≫ V.ι) (W.map z) ∈ V
    rw [Scheme.Hom.comp_apply]
    have hmem : V.ι (v (W.map z)) ∈ Set.range V.ι := Set.mem_range_self _
    rwa [Scheme.Opens.range_ι] at hmem
  let u' : W.obj ⟶ U.toScheme := IsOpenImmersion.lift U.ι mE hrange
  have hu' : u' ≫ U.ι = mE := IsOpenImmersion.lift_fac _ _ _
  let mT : W.obj ⟶ pullback D.f tT := u' ≫ H
  have hmT1 : mT ≫ pullback.fst D.f tT = mE ≫ pullback.fst D.f eE := by
    simp only [mT, H, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, hu']
  have hres : u' ≫ (pullback.snd D.f eE ∣_ V) = W.map ≫ v := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hu',
      hcondE, Category.assoc]
  have hmT2 : mT ≫ pullback.snd D.f tT = W.map ≫ t₂ := by
    simp only [mT, H, Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, hres, Category.assoc]
  have sWT : IsPullback mT W.map FT.f t₂ :=
    isPullback_fibre₄₆ D.f tT (e₂ ≫ eE) t₂ hq (mE ≫ pullback.fst D.f eE) W.map
      (IsPullback.paste_horiz sWE (IsPullback.of_hasPullback D.f eE)) mT hmT1 hmT2
  have ext : ∀ a, ∃ e, pullbackPicardHom mT a = pullbackPicardHom mE e := by
    intro a
    obtain ⟨e, he⟩ := surjective_pullbackPicardHom_of_smooth₄₃ (pullback.snd D.f eE) U
      (pullbackPicardHom H a)
    refine ⟨e, ?_⟩
    rw [← hu', pullbackPicardHom_comp_apply, pullbackPicardHom_comp_apply, he]
  exact core_of_squares₄₆ FT FE ht₁' ht₂ he₁' he₂ (D.fano y hy) (D.fano x hx) hW
    j sX jZ sZ mT sWT mE sWE ext s hs

end FanoThreefolds.PanelF.Claude20261208
