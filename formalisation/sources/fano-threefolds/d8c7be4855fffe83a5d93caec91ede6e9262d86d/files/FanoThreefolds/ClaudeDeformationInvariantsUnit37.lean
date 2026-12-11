import FanoThreefolds.ClaudeDeformationInvariantsUnit35
import FanoThreefolds.ClaudeDeformationInvariantsUnit36
import FanoThreefolds.ClaudeDeformationInvariantsUnit05
import FanoThreefolds.ClaudeDeformationInvariantsUnit11
import FanoThreefolds.APIFanoVanishingProof
import FanoThreefolds.RecognitionSectionsCohomology
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.SupportedDevissage
import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback

/-!
# Unit 37: kernel constancy of the fibre restriction of Picard classes

For an actual `FanoFamily` over a connected base locally of finite type over an algebraically
closed field of characteristic zero, and a Picard class `x` of the total space, the restriction
of `x` to the rational fibre over `p` vanishes iff its restriction to the fibre over `q` does.

Proof: on a Fano fibre, `L` is trivial iff `h⁰(L) > 0` and `h⁰(L⁻¹) > 0` (Unit 35). Where `L_r`
is trivial, the higher cohomology of `L_r, L_r⁻¹` vanishes (Fano vanishing), hence vanishes
nearby (semicontinuity, Unit 36), so nearby `h⁰ = χ = χ(𝒪) = 1` (constancy of `χ`, Unit 05).
Where `L_r` is not trivial, `h⁰(L_r) = 0` or `h⁰(L_r⁻¹) = 0`, an open condition. Connectedness
(Unit 11) concludes. Nothing is assumed constant.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

theorem finrank_cohomologyOverField_congr₃₇ {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    {F G : X.Modules} (e : F ≅ G) (n : ℕ) :
    Module.finrank k (cohomologyOverField k s F n) =
      Module.finrank k (cohomologyOverField k s G n) :=
  ((ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom).mapIso
      (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).mapIso
        e)).toLinearEquiv.finrank_eq

theorem eulerSum_eq_finrank_zero₃₇ {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (G : X.Modules)
    (hv : ∀ q : ℕ, 0 < q → Module.finrank k (cohomologyOverField k s G q) = 0) :
    eulerSum k s G = (Module.finrank k (cohomologyOverField k s G 0) : ℤ) := by
  unfold eulerSum
  rw [finsum_eq_single _ 0]
  · simp
  · intro n hn
    simp [hv n (Nat.pos_of_ne_zero hn)]

theorem fano_h0_unit₃₇ [IsAlgClosed k] {X : SchemeOverField k} (hX : FanoMember X) :
    Module.finrank k (cohomologyOverField k X.map (SheafOfModules.unit X.obj.ringCatSheaf) 0)
      = 1 := by
  obtain ⟨v, sm, dim, ample⟩ := hX
  letI := v
  exact FanoThreefolds.recognitionConstantRank X.map

theorem fano_hq_unit₃₇ [IsAlgClosed k] [CharZero k] {X : SchemeOverField k} (hX : FanoMember X)
    (q : ℕ) (hq : 0 < q) :
    Module.finrank k (cohomologyOverField k X.map (SheafOfModules.unit X.obj.ringCatSheaf) q)
      = 0 := by
  obtain ⟨v, sm, dim, ample⟩ := hX
  letI := v
  letI := sm
  have := FanoThreefolds.PanelG.API20261207.fanoStructureSheafVanishingStatement_proved
    k X.obj X.map dim ample q hq
  exact Module.finrank_zero_of_subsingleton

theorem fano_high₃₇ {X : SchemeOverField k} (hX : FanoMember X) (F : X.obj.Modules) (q : ℕ)
    (hq : 3 < q) : Module.finrank k (cohomologyOverField k X.map F q) = 0 := by
  obtain ⟨v, sm, dim, -⟩ := hX
  letI := v
  have hz := AlgebraicGeometry.TopDegreeFiniteness.isZero_cohomologyOverField_of_finiteType_of_topologicalKrullDim_le
    k X.map F (d := 3) (by rw [dim]; rfl) hq
  haveI : Subsingleton (cohomologyOverField k X.map F q) :=
    (ModuleCat.isZero_iff_subsingleton).1 hz
  exact Module.finrank_zero_of_subsingleton

/-- On an actual Fano threefold, with `M` inverse to `L`: `L` is trivial iff both `L` and `M`
have nonzero global sections. -/
theorem fano_class_eq_zero_iff₃₇ [IsAlgClosed k] [CharZero k] {X : SchemeOverField k}
    (hX : FanoMember X) (L M : X.obj.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.obj.presheaf X.obj.ringCatIsSheaf L)
    (hM : Stacks.SheafOfModules.IsInvertible X.obj.presheaf X.obj.ringCatIsSheaf M)
    (inv : X.obj.picardClass L hL + X.obj.picardClass M hM = 0) :
    X.obj.picardClass L hL = 0 ↔
      (0 < Module.finrank k (cohomologyOverField k X.map L 0) ∧
        0 < Module.finrank k (cohomologyOverField k X.map M 0)) := by
  have triv : ∀ (N : X.obj.Modules)
      (hN : Stacks.SheafOfModules.IsInvertible X.obj.presheaf X.obj.ringCatIsSheaf N),
      X.obj.picardClass N hN = 0 →
      Module.finrank k (cohomologyOverField k X.map N 0) = 1 := by
    intro N hN h0
    obtain ⟨e⟩ := (X.obj.picardClass_eq_zero_iff N hN).1 h0
    exact (finrank_cohomologyOverField_congr₃₇ X.map e 0).trans (fano_h0_unit₃₇ hX)
  constructor
  · intro h
    have hM0 : X.obj.picardClass M hM = 0 := by rw [h, zero_add] at inv; exact inv
    rw [triv L hL h, triv M hM hM0]
    exact ⟨one_pos, one_pos⟩
  · rintro ⟨pL, pM⟩
    obtain ⟨v, sm, dim, ample⟩ := hX
    letI := v
    letI := sm
    letI invA : Stacks.Ample.IsInvertibleModule X.obj (sheafDual (canonicalBundle X.map)) :=
      PanelG.threefoldAnticanonicalInvertible X.map dim
    letI hl : Stacks.Ample.IsInvertibleModule X.obj L :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hL
    letI hm : Stacks.Ample.IsInvertibleModule X.obj M :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).1 hM
    rw [← finrank_globalSectionsOverField] at pL pM
    haveI := Module.nontrivial_of_finrank_pos pL
    haveI := Module.nontrivial_of_finrank_pos pM
    obtain ⟨a, ha⟩ := exists_ne (0 : globalSectionsOverField k X.map L)
    obtain ⟨c, hc⟩ := exists_ne (0 : globalSectionsOverField k X.map M)
    exact picardClass_eq_zero_of_sections₃₅ X.map dim ample inv a ha c hc

/-- The restriction homomorphism `Pic(Y) → Pic(Y_p)` to the actual rational fibre. -/
noncomputable def fibreRestrict₃₇ {B : Scheme.{u}} {b : B ⟶ Spec (.of k)} (D : FanoFamily B b)
    (p : Spec (.of k) ⟶ B) : D.total.picardGroup →+ (fiberObject D.f p).obj.picardGroup :=
  Stacks.SheafOfModules.pullbackPicardHom (pullback.fst D.f p)

/-- A proper smooth morphism is of finite presentation. -/
theorem finitePresentation_fanoFamily₃₇ {B : Scheme.{u}} {b : B ⟶ Spec (.of k)}
    (D : FanoFamily B b) : FinitePresentation D.f := by
  haveI := D.smooth
  haveI := D.proper
  exact finitePresentation_of_isProper₃₆ D.f

theorem fibreBetti_eq₃₇ {B : Scheme.{u}} {b : B ⟶ Spec (.of k)} (D : FanoFamily B b)
    (F : D.total.Modules)
    (hF : Stacks.SheafOfModules.IsInvertible D.total.presheaf D.total.ringCatSheaf.2 F)
    (r : Spec (.of k) ⟶ B) (j : ℕ) :
    FibreBetti.fibreBetti D.f F j (r (IsLocalRing.closedPoint k)) =
      Module.finrank k (cohomologyOverField k (fiberObject D.f r).map
        ((Scheme.Modules.pullback (pullback.fst D.f r)).obj F) j) := by
  haveI := D.smooth
  haveI := D.proper
  exact fibreBetti_fieldPoint₃₆
    (isFlatFamily_of_isInvertible₃₆ D.f (finitePresentation_fanoFamily₃₇ D) F hF) r
    (pullback.snd D.f r) (pullback.fst D.f r) (IsPullback.of_hasPullback D.f r) j _

theorem zero_near₃₇ {B : Scheme.{u}} {b : B ⟶ Spec (.of k)} (D : FanoFamily B b)
    (F : D.total.Modules)
    (hF : Stacks.SheafOfModules.IsInvertible D.total.presheaf D.total.ringCatSheaf.2 F)
    (r : Spec (.of k) ⟶ B) (j : ℕ)
    (h : Module.finrank k (cohomologyOverField k (fiberObject D.f r).map
      ((Scheme.Modules.pullback (pullback.fst D.f r)).obj F) j) = 0) :
    ∃ W : Set B, IsOpen W ∧ r (IsLocalRing.closedPoint k) ∈ W ∧
      ∀ r' : Spec (.of k) ⟶ B, r' (IsLocalRing.closedPoint k) ∈ W →
        Module.finrank k (cohomologyOverField k (fiberObject D.f r').map
          ((Scheme.Modules.pullback (pullback.fst D.f r')).obj F) j) = 0 := by
  haveI := D.smooth
  haveI := D.proper
  obtain ⟨W, oW, mW, hW⟩ := exists_open_fibreBetti_eq_zero₃₆
    (isFlatFamily_of_isInvertible₃₆ D.f (finitePresentation_fanoFamily₃₇ D) F hF) j _
    ((fibreBetti_eq₃₇ D F hF r j).trans h)
  exact ⟨W, oW, mW, fun r' hr' => (fibreBetti_eq₃₇ D F hF r' j).symm.trans (hW _ hr')⟩

theorem allVanish_near₃₇ {B : Scheme.{u}} {b : B ⟶ Spec (.of k)} (D : FanoFamily B b)
    (F : D.total.Modules)
    (hF : Stacks.SheafOfModules.IsInvertible D.total.presheaf D.total.ringCatSheaf.2 F)
    (r : Spec (.of k) ⟶ B)
    (h : ∀ j : ℕ, 0 < j → Module.finrank k (cohomologyOverField k (fiberObject D.f r).map
      ((Scheme.Modules.pullback (pullback.fst D.f r)).obj F) j) = 0) :
    ∃ W : Set B, IsOpen W ∧ r (IsLocalRing.closedPoint k) ∈ W ∧
      ∀ r' : Spec (.of k) ⟶ B, r' ≫ b = 𝟙 _ → r' (IsLocalRing.closedPoint k) ∈ W →
        ∀ j : ℕ, 0 < j → Module.finrank k (cohomologyOverField k (fiberObject D.f r').map
          ((Scheme.Modules.pullback (pullback.fst D.f r')).obj F) j) = 0 := by
  obtain ⟨W1, o1, m1, h1⟩ := zero_near₃₇ D F hF r 1 (h 1 (by norm_num))
  obtain ⟨W2, o2, m2, h2⟩ := zero_near₃₇ D F hF r 2 (h 2 (by norm_num))
  obtain ⟨W3, o3, m3, h3⟩ := zero_near₃₇ D F hF r 3 (h 3 (by norm_num))
  refine ⟨W1 ∩ W2 ∩ W3, (o1.inter o2).inter o3, ⟨⟨m1, m2⟩, m3⟩, ?_⟩
  rintro r' hr' ⟨⟨w1, w2⟩, w3⟩ j hj
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ 3 < j by omega) with rfl | rfl | rfl | hj3
  · exact h1 r' w1
  · exact h2 r' w2
  · exact h3 r' w3
  · exact fano_high₃₇ (D.fano r' hr') _ j hj3

/-- The pullback of an invertible module along the fibre inclusion is invertible. -/
theorem isInvertible_fibre₃₇ {B : Scheme.{u}} {b : B ⟶ Spec (.of k)} (D : FanoFamily B b)
    (L : D.total.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible D.total.presheaf D.total.ringCatIsSheaf L)
    (r : Spec (.of k) ⟶ B) :
    Stacks.SheafOfModules.IsInvertible (pullback D.f r).presheaf (pullback D.f r).ringCatIsSheaf
      ((Scheme.Modules.pullback (pullback.fst D.f r)).obj L) :=
  Stacks.RingedSpace.modulePullback_isInvertible_of (pullback.fst D.f r).toLRSHom.toShHom L hL

/-- **Kernel constancy.** The restriction of a Picard class of the total space of an actual
Fano family to a rational fibre vanishes at one rational point iff it vanishes at any other. -/
theorem fibreRestrict_eq_zero_iff₃₇ [IsAlgClosed k] [CharZero k] {B : Scheme.{u}}
    {b : B ⟶ Spec (.of k)} (D : FanoFamily B b) [LocallyOfFiniteType b] [ConnectedSpace B]
    (x : D.total.picardGroup) {p q : Spec (.of k) ⟶ B} (hp : p ≫ b = 𝟙 _)
    (hq : q ≫ b = 𝟙 _) :
    fibreRestrict₃₇ D p x = 0 ↔ fibreRestrict₃₇ D q x = 0 := by
  obtain ⟨L, hL, hLx⟩ := Stacks.SheafOfModules.exists_picardClass_eq D.total.presheaf
    D.total.ringCatIsSheaf x
  obtain ⟨M, hM, hMx⟩ := Stacks.SheafOfModules.exists_picardClass_eq D.total.presheaf
    D.total.ringCatIsSheaf (-x)
  have hLr : ∀ r : Spec (.of k) ⟶ B, Stacks.SheafOfModules.IsInvertible
      (fiberObject D.f r).obj.presheaf (fiberObject D.f r).obj.ringCatIsSheaf
      ((Scheme.Modules.pullback (pullback.fst D.f r)).obj L) := fun r =>
    isInvertible_fibre₃₇ D L hL r
  have hMr : ∀ r : Spec (.of k) ⟶ B, Stacks.SheafOfModules.IsInvertible
      (fiberObject D.f r).obj.presheaf (fiberObject D.f r).obj.ringCatIsSheaf
      ((Scheme.Modules.pullback (pullback.fst D.f r)).obj M) := fun r =>
    isInvertible_fibre₃₇ D M hM r
  have repL : ∀ r : Spec (.of k) ⟶ B, fibreRestrict₃₇ D r x =
      (fiberObject D.f r).obj.picardClass _ (hLr r) := fun r => by
    rw [← hLx]
    exact Stacks.SheafOfModules.pullbackPicardHom_picardClass _ L hL
  have repM : ∀ r : Spec (.of k) ⟶ B, fibreRestrict₃₇ D r (-x) =
      (fiberObject D.f r).obj.picardClass _ (hMr r) := fun r => by
    rw [← hMx]
    exact Stacks.SheafOfModules.pullbackPicardHom_picardClass _ M hM
  have hA : ∀ r : Spec (.of k) ⟶ B, r ≫ b = 𝟙 _ → (fibreRestrict₃₇ D r x = 0 ↔
      (0 < Module.finrank k (cohomologyOverField k (fiberObject D.f r).map
        ((Scheme.Modules.pullback (pullback.fst D.f r)).obj L) 0) ∧
       0 < Module.finrank k (cohomologyOverField k (fiberObject D.f r).map
        ((Scheme.Modules.pullback (pullback.fst D.f r)).obj M) 0))) := by
    intro r hr
    rw [repL r]
    refine fano_class_eq_zero_iff₃₇ (D.fano r hr) _ _ (hLr r) (hMr r) ?_
    rw [← repL r, ← repM r, ← map_add, add_neg_cancel, map_zero]
  have hχ : ∀ (F : D.total.Modules)
      (hF : Stacks.SheafOfModules.IsInvertible D.total.presheaf D.total.ringCatSheaf.2 F)
      (r r' : Spec (.of k) ⟶ B), r ≫ b = 𝟙 _ → r' ≫ b = 𝟙 _ →
      (∀ j : ℕ, 0 < j → Module.finrank k (cohomologyOverField k (fiberObject D.f r).map
        ((Scheme.Modules.pullback (pullback.fst D.f r)).obj F) j) = 0) →
      (∀ j : ℕ, 0 < j → Module.finrank k (cohomologyOverField k (fiberObject D.f r').map
        ((Scheme.Modules.pullback (pullback.fst D.f r')).obj F) j) = 0) →
      Module.finrank k (cohomologyOverField k (fiberObject D.f r').map
        ((Scheme.Modules.pullback (pullback.fst D.f r')).obj F) 0) =
      Module.finrank k (cohomologyOverField k (fiberObject D.f r).map
        ((Scheme.Modules.pullback (pullback.fst D.f r)).obj F) 0) := by
    intro F hF r r' _ _ v v'
    have e := fanoFamily_eulerSum_eq D F hF r' r
    rw [eulerSum_eq_finrank_zero₃₇ _ _ v, eulerSum_eq_finrank_zero₃₇ _ _ v'] at e
    exact_mod_cast e
  have loc : ∀ r : Spec (.of k) ⟶ B, r ≫ b = 𝟙 _ → ∃ W : Set B, IsOpen W ∧
      r (IsLocalRing.closedPoint k) ∈ W ∧
      ∀ r' : Spec (.of k) ⟶ B, r' ≫ b = 𝟙 _ → r' (IsLocalRing.closedPoint k) ∈ W →
        (fibreRestrict₃₇ D r' x = 0 ↔ fibreRestrict₃₇ D r x = 0) := by
    intro r hr
    by_cases h : fibreRestrict₃₇ D r x = 0
    · have hM0 : fibreRestrict₃₇ D r (-x) = 0 := by rw [map_neg, h, neg_zero]
      have vanL : ∀ j : ℕ, 0 < j → Module.finrank k (cohomologyOverField k
          (fiberObject D.f r).map ((Scheme.Modules.pullback (pullback.fst D.f r)).obj L) j)
          = 0 := by
        intro j hj
        obtain ⟨e⟩ := ((fiberObject D.f r).obj.picardClass_eq_zero_iff _ (hLr r)).1
          ((repL r).symm.trans h)
        exact (finrank_cohomologyOverField_congr₃₇ _ e j).trans
          (fano_hq_unit₃₇ (D.fano r hr) j hj)
      have vanM : ∀ j : ℕ, 0 < j → Module.finrank k (cohomologyOverField k
          (fiberObject D.f r).map ((Scheme.Modules.pullback (pullback.fst D.f r)).obj M) j)
          = 0 := by
        intro j hj
        obtain ⟨e⟩ := ((fiberObject D.f r).obj.picardClass_eq_zero_iff _ (hMr r)).1
          ((repM r).symm.trans hM0)
        exact (finrank_cohomologyOverField_congr₃₇ _ e j).trans
          (fano_hq_unit₃₇ (D.fano r hr) j hj)
      obtain ⟨WL, oL, mL, hWL⟩ := allVanish_near₃₇ D L hL r vanL
      obtain ⟨WM, oM, mM, hWM⟩ := allVanish_near₃₇ D M hM r vanM
      have pos := (hA r hr).1 h
      refine ⟨WL ∩ WM, oL.inter oM, ⟨mL, mM⟩, fun r' hr' hw => ⟨fun _ => h, fun _ => ?_⟩⟩
      rw [hA r' hr', hχ L hL r r' hr hr' vanL (hWL r' hr' hw.1),
        hχ M hM r r' hr hr' vanM (hWM r' hr' hw.2)]
      exact pos
    · have npos := mt (hA r hr).2 h
      by_cases hL0 : Module.finrank k (cohomologyOverField k (fiberObject D.f r).map
          ((Scheme.Modules.pullback (pullback.fst D.f r)).obj L) 0) = 0
      · obtain ⟨W, oW, mW, hW⟩ := zero_near₃₇ D L hL r 0 hL0
        refine ⟨W, oW, mW, fun r' hr' hw => ⟨fun h' => absurd h' ?_, fun h' => absurd h' h⟩⟩
        rw [hA r' hr', hW r' hw]
        exact fun hh => lt_irrefl 0 hh.1
      · have hM0 : Module.finrank k (cohomologyOverField k (fiberObject D.f r).map
            ((Scheme.Modules.pullback (pullback.fst D.f r)).obj M) 0) = 0 := by
          by_contra hne
          exact npos ⟨Nat.pos_of_ne_zero hL0, Nat.pos_of_ne_zero hne⟩
        obtain ⟨W, oW, mW, hW⟩ := zero_near₃₇ D M hM r 0 hM0
        refine ⟨W, oW, mW, fun r' hr' hw => ⟨fun h' => absurd h' ?_, fun h' => absurd h' h⟩⟩
        rw [hA r' hr', hW r' hw]
        exact fun hh => lt_irrefl 0 hh.2
  exact rational_iff_of_locallyConstant b (fun r => fibreRestrict₃₇ D r x = 0) loc hp hq

end FanoThreefolds.PanelF.Claude20261208
