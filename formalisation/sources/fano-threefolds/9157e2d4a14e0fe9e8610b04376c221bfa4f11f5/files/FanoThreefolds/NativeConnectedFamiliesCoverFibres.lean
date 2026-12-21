import FanoThreefolds.NativeConnectedFamiliesCoverFrames
import FanoThreefolds.ClaudeGenusEightExistenceUnit04
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
open MMP.Mori (cyclicCoverSituation symSpec symSpecToBase symSpecFunction
  cyclicCoverIdeal cyclicCoverGenerator cyclicCover cyclicCoverToBase)
open Stacks.RingedSpace (pullbackUnit)
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies.Covers
noncomputable section
variable {X Y Z : Scheme.{u}}

attribute [local instance] line_invertible
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Ring (closed_square)

section Squares
variable {g : Y ⟶ X} {s : X ⟶ Y}

/-- A section of the original morphism induces a section on the
cartesian square, and the new section is itself cartesian. -/
theorem pulled_section {T : Scheme.{u}} {a : T ⟶ Z} {q : T ⟶ Y} {p : Z ⟶ X}
    (sq : IsPullback a q p g) (sg : s ≫ g = 𝟙 _) :
    ∃ l : Z ⟶ T, l ≫ a = 𝟙 _ ∧ IsPullback l p q s := by
  obtain ⟨l,e,w⟩ := sq.exists_lift (𝟙 _) (p ≫ s) (by rw [Category.assoc,sg]; simp)
  refine ⟨l,e,IsPullback.of_right ?_ w sq⟩
  rw [e,sg]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem ret_le (sg : s ≫ g = 𝟙 _) (U : X.Opens) : U ≤ s ⁻¹ᵁ g ⁻¹ᵁ U :=
  (congrArg (fun a : X ⟶ X => a ⁻¹ᵁ U) sg).ge

private theorem appLE_same {f h : X ⟶ Y} (eq : f = h) (U : Y.Opens) (V : X.Opens)
    (a : V ≤ f ⁻¹ᵁ U) (b : V ≤ h ⁻¹ᵁ U) :
    f.appLE U V a = h.appLE U V b := by
  subst h
  rfl

theorem ret_appLE (sg : s ≫ g = 𝟙 _) (U : X.Opens) (V : Y.Opens)
    (a : V ≤ g ⁻¹ᵁ U) (b : U ≤ s ⁻¹ᵁ V) (z : Γ(X,U)) :
    s.appLE V U b (g.appLE U V a z) = z := by
  have eq : g.appLE U V a ≫ s.appLE V U b = 𝟙 _ := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact (appLE_same sg U U (ret_le sg U) le_rfl).trans
      ((Scheme.Hom.appLE_eq_app (𝟙 X)).trans rfl)
  exact ConcreteCategory.congr_hom eq z

theorem ret_app (sg : s ≫ g = 𝟙 _) (U : X.Opens) (z : Γ(X,U)) :
    s.appLE (g ⁻¹ᵁ U) U (ret_le sg U) (g.app U z) = z := by
  rw [g.app_eq_appLE]
  exact ret_appLE sg U (g ⁻¹ᵁ U) le_rfl (ret_le sg U) z

theorem comm_app {T : Scheme.{u}} {l : Z ⟶ T} {q : T ⟶ Y} {p : Z ⟶ X}
    (w : l ≫ q = p ≫ s) (U : Y.Opens) (V : X.Opens) (e : V ≤ s ⁻¹ᵁ U)
    (h : p ⁻¹ᵁ V ≤ l ⁻¹ᵁ q ⁻¹ᵁ U) (z : Γ(Y,U)) :
    l.appLE (q ⁻¹ᵁ U) (p ⁻¹ᵁ V) h (q.app U z) = p.app V (s.appLE U V e z) := by
  have eq : q.app U ≫ l.appLE _ _ h = s.appLE U V e ≫ p.app V := by
    rw [q.app_eq_appLE,p.app_eq_appLE,Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
    exact appLE_same w U (p ⁻¹ᵁ V) h (p.preimage_mono e)
  exact ConcreteCategory.congr_hom eq z

end Squares

variable (g : Y ⟶ X) (s : X ⟶ Y) (sg : s ≫ g = 𝟙 _) (N : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
  (m : RelativePair g N) (σ : Pair N)

def Specializes : Prop :=
  ∀ (U : X.Opens) (z : Γ(piece N 2,U)),
    s.appLE (g ⁻¹ᵁ U) U (ret_le sg U) (m.val.app (op U) z) = σ.val.app (op U) z

abbrev coverMap : symSpec (line g N) ⟶ symSpec N :=
  (cyclicCoverSituation N).baseChangeToTotalSpace g

theorem coverSquare :
    IsPullback (coverMap g N) (symSpecToBase (line g N)) (symSpecToBase N) g :=
  (cyclicCoverSituation N).isPullback_baseChange g

variable (l : symSpec N ⟶ symSpec (line g N)) (ret : l ≫ coverMap g N = 𝟙 _)
  (w : l ≫ symSpecToBase (line g N) = symSpecToBase N ≫ s)

include ret in
theorem read_coord (U : X.Opens) (b : Γ(N,U))
    (h : symSpecToBase N ⁻¹ᵁ U ≤ l ⁻¹ᵁ symSpecToBase (line g N) ⁻¹ᵁ g ⁻¹ᵁ U) :
    l.appLE (symSpecToBase (line g N) ⁻¹ᵁ g ⁻¹ᵁ U) (symSpecToBase N ⁻¹ᵁ U) h
        (coord (cyclicCoverSituation (line g N)) (g ⁻¹ᵁ U) (doubleSolidPulledFrame g N U b)) =
      coord (cyclicCoverSituation N) U b := by
  let p := symSpecToBase N
  let q := symSpecToBase (line g N)
  have incl : q ⁻¹ᵁ g ⁻¹ᵁ U ≤ coverMap g N ⁻¹ᵁ p ⁻¹ᵁ U :=
    (congrArg (fun a : symSpec (line g N) ⟶ X => a ⁻¹ᵁ U) (coverSquare g N).w).ge
  have a := coord_baseChange (cyclicCoverSituation N) g U b incl
  exact (congrArg (l.appLE _ _ h).hom a.symm).trans
    (ret_appLE ret (p ⁻¹ᵁ U) (q ⁻¹ᵁ g ⁻¹ᵁ U) incl h _)

include ret w in
theorem read_generator (sp : Specializes g s sg N m σ)
    (U : X.Opens) (b : Γ(N,U))
    (h : symSpecToBase N ⁻¹ᵁ U ≤ l ⁻¹ᵁ symSpecToBase (line g N) ⁻¹ᵁ g ⁻¹ᵁ U) :
    l.appLE (symSpecToBase (line g N) ⁻¹ᵁ g ⁻¹ᵁ U) (symSpecToBase N ⁻¹ᵁ U) h
      (cyclicCoverGenerator (line g N) 2 (onBase g N m) (g ⁻¹ᵁ U)
        (square (line g N) (g ⁻¹ᵁ U) (doubleSolidPulledFrame g N U b))) =
      cyclicCoverGenerator N 2 σ U (square N U b) := by
  rw [cyclicCoverGenerator,cyclicCoverGenerator,map_sub,square_function,square_function,
    map_mul,read_coord g N l ret U b h]
  let a := square N U b
  have e : (onBase g N m).val.app (op (g ⁻¹ᵁ U))
      (square (line g N) (g ⁻¹ᵁ U) (doubleSolidPulledFrame g N U b)) =
      m.val.app (op U) a := by
    rw [← lifted_square]
    exact onBase_app g N m U a
  rw [e]
  have read := comm_app w (g ⁻¹ᵁ U) U (ret_le sg U) h (m.val.app (op U) a)
  have value := read.trans (congrArg ((symSpecToBase N).app U).hom (sp U a))
  let c : Γ(symSpec N,symSpecToBase N ⁻¹ᵁ U) := coord (cyclicCoverSituation N) U b
  exact congrArg (fun z : Γ(symSpec N,symSpecToBase N ⁻¹ᵁ U) => c * c - z) value

variable [IsAffineHom g]

include ret w in
theorem ideal_local (sp : Specializes g s sg N m σ)
    (U : X.affineOpens) (b : Γ(N,U.1))
    (hb : Function.Bijective (fun a : Γ(X,U.1) => a • b)) :
    ((cyclicCoverIdeal (line g N) 2 (onBase g N m)).comap l).ideal (upstairs N U) =
      (cyclicCoverIdeal N 2 σ).ideal (upstairs N U) := by
  let V : Y.affineOpens := ⟨g ⁻¹ᵁ U.1,U.2.preimage g⟩
  let W := upstairs (line g N) V
  let c := doubleSolidPulledFrame g N U.1 b
  letI : N.IsQuasicoherent := Stacks.Divisors.isQuasicoherent_of_isInvertible N
  have hc : Function.Bijective (fun a : Γ(Y,V.1) => a • c) :=
    doubleSolid_frame_pullback g N U b hb
  have incl : (upstairs N U).1 ≤ l ⁻¹ᵁ W.1 := by
    have e := congrArg (fun a : symSpec N ⟶ Y => a ⁻¹ᵁ V.1) w
    exact ((symSpecToBase N).preimage_mono (ret_le sg U.1)).trans e.ge
  rw [Stacks.IdealSheaf.ideal_comap_appLE _ l W (upstairs N U) incl,
      ideal_chart (line g N) (onBase g N m) V c hc,ideal_chart N σ U b hb,
      Ideal.map_span,Set.image_singleton]
  exact congrArg (fun z : Γ(symSpec N,(upstairs N U).1) => Ideal.span {z})
    (read_generator g s sg N m σ l ret w sp U.1 b incl)

include ret w in
theorem ideal_fibre (sp : Specializes g s sg N m σ) :
    (cyclicCoverIdeal (line g N) 2 (onBase g N m)).comap l = cyclicCoverIdeal N 2 σ := by
  choose U inside b hb using exists_frame N
  have top : (⨆ x, (U x).1) = ⊤ :=
    eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,inside x⟩
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top (fun x => upstairs N (U x))
    ((symSpecToBase N).iSup_preimage_eq_top top)
    (fun x => ideal_local g s sg N m σ l ret w sp (U x) (b x) (hb x))

/-- A section of the affine base change recovers the double cover of
the specialized pairing, including the equation ideal on every chart. -/
theorem fibre (sp : Specializes g s sg N m σ) :
    ∃ i : cyclicCover N 2 σ ⟶ cyclicCover (line g N) 2 (onBase g N m),
      IsPullback i (cyclicCoverToBase N 2 σ)
        (cyclicCoverToBase (line g N) 2 (onBase g N m)) s := by
  obtain ⟨a,ha,sq⟩ := pulled_section (coverSquare g N) sg
  have e := ideal_fibre g s sg N m σ a ha sq.w sp
  obtain ⟨i,cut⟩ := closed_square _ _ _ e
  exact ⟨i,cut.paste_vert sq⟩

end
end FanoThreefolds.PanelF.ConnectedFamilies.Covers
