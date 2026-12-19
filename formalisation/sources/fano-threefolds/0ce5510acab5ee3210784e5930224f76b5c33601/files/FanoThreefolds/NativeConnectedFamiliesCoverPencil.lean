import FanoThreefolds.NativeConnectedFamiliesCoverFibres
import FanoThreefolds.NativeConnectedFamiliesParameters
import FanoThreefolds.NativeSpecialFamilyComparisonPencil
import StacksFrontier.AlgebraicGeometry.SymmetricDehomogenize.UnitScaling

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

open Stacks.AlgebraicGeometry.ProjF1Dehomogenization (unitMulBy)
open FanoThreefolds.PanelF.SpecialFamilyComparison (Presented)
open FanoThreefolds.PanelF.SpecialFamilyComparison.GM
  (LineRing parameter lineMap parameterPoint value parameter_over value_scalar line_finiteType)

attribute [local instance] line_invertible

section Vary

abbrev structureHom (g : Y ⟶ X) :
    structureModule X ⟶ (Scheme.Modules.pushforward g).obj (structureModule Y) :=
  _root_.SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom

abbrev res (U : X.Opens) : Γ(X,⊤) →+* Γ(X,U) :=
  (X.presheaf.map (homOfLE le_top).op).hom

theorem res_app (s : X ⟶ Y) (V : Y.Opens) (U : X.Opens) (h : U ≤ s ⁻¹ᵁ V) (t : Γ(Y,⊤)) :
    s.appLE V U h (res V t) = res U (s.appTop t) := by
  have eq : Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ s.appLE V U h =
      s.appTop ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    rw [s.map_appLE]
    rfl
  exact ConcreteCategory.congr_hom eq t

variable (N : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
  (a b : Pair N)

def interpolate (u : Γ(X,⊤)) : Pair N := a + ((b - a) ≫ unitMulBy u)

private def sumMaps (S : Scheme.{u}) (A B : _root_.SheafOfModules.{u} S.ringCatSheaf)
    (f h : A ⟶ B) : A ⟶ B := f + h

def moving (g : Y ⟶ X) (t : Γ(Y,⊤)) : RelativePair g N :=
  let scale : structureModule Y ⟶ structureModule Y := unitMulBy t
  let initial : RelativePair g N := a ≫ structureHom g
  let variation : RelativePair g N :=
    (b - a) ≫ structureHom g ≫ (Scheme.Modules.pushforward g).map scale
  sumMaps X (piece N 2) ((Scheme.Modules.pushforward g).obj (structureModule Y)) initial variation

abbrev pairSection (U : X.Opens) (z : Γ(piece N 2,U)) : Γ(X,U) :=
  a.val.app (op U) z

theorem interpolate_app (u : Γ(X,⊤)) (U : X.Opens) (z : Γ(piece N 2,U)) :
    pairSection N (interpolate N a b u) U z =
      pairSection N a U z + (pairSection N b U z - pairSection N a U z) * res U u := rfl

theorem moving_app (g : Y ⟶ X) (t : Γ(Y,⊤)) (U : X.Opens) (z : Γ(piece N 2,U)) :
    ((moving N a b g t).val.app (op U) z : Γ(Y,g ⁻¹ᵁ U)) =
      g.app U (pairSection N a U z) +
        g.app U (pairSection N b U z - pairSection N a U z) * res (g ⁻¹ᵁ U) t := rfl

theorem interpolate_zero : interpolate N a b 0 = a := by
  ext U z
  exact (interpolate_app N a b 0 U.unop z).trans (by rw [map_zero,mul_zero,add_zero])

theorem interpolate_one : interpolate N a b 1 = b := by
  ext U z
  exact (interpolate_app N a b 1 U.unop z).trans
    (by rw [map_one,mul_one,add_comm,sub_add_cancel])

theorem specializes (g : Y ⟶ X) (s : X ⟶ Y) (sg : s ≫ g = 𝟙 _) (t : Γ(Y,⊤)) :
    Specializes g s sg N (moving N a b g t) (interpolate N a b (s.appTop t)) := by
  intro U z
  refine (congrArg (s.appLE _ _ (ret_le sg U)).hom (moving_app N a b g t U z)).trans ?_
  refine Eq.trans ?_ (interpolate_app N a b (s.appTop t) U z).symm
  rw [map_add,map_mul]
  exact congrArg₂ (· + ·) (ret_app sg U (pairSection N a U z))
    (congrArg₂ (· * ·) (ret_app sg U (pairSection N b U z - pairSection N a U z))
      (res_app s (g ⁻¹ᵁ U) U (ret_le sg U) t))

end Vary

variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k))

abbrev product := pullback p (lineMap k)
abbrev first : product p ⟶ X := pullback.fst p (lineMap k)
abbrev second : product p ⟶ parameter k := pullback.snd p (lineMap k)

theorem affine_first : IsAffineHom (first p) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback p (lineMap k)).flip (inferInstance : IsAffineHom (lineMap k))

def graph (x : Spec (.of k) ⟶ parameter k) (hx : x ≫ lineMap k = 𝟙 _) : X ⟶ product p :=
  pullback.lift (𝟙 X) (p ≫ x) (by rw [Category.assoc,hx]; simp)

theorem graph_first (x : Spec (.of k) ⟶ parameter k) (hx : x ≫ lineMap k = 𝟙 _) :
    graph p x hx ≫ first p = 𝟙 _ := pullback.lift_fst _ _ _

theorem graph_second (x : Spec (.of k) ⟶ parameter k) (hx : x ≫ lineMap k = 𝟙 _) :
    graph p x hx ≫ second p = p ≫ x := pullback.lift_snd _ _ _

theorem graph_square (x : Spec (.of k) ⟶ parameter k) (hx : x ≫ lineMap k = 𝟙 _) :
    IsPullback (graph p x hx) p (second p) x := by
  refine IsPullback.of_right ?_ (graph_second p x hx) (IsPullback.of_hasPullback p (lineMap k))
  rw [graph_first,hx]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

abbrev coordinate : Γ(product p,⊤) :=
  (second p).appTop ((Scheme.ΓSpecIso (.of (LineRing k))).inv (MvPolynomial.X 0))

theorem read_coordinate (c : k) :
    (graph p (parameterPoint (value c)) (parameter_over _ (value_scalar c))).appTop (coordinate p) =
      p.appTop ((Scheme.ΓSpecIso (.of k)).inv c) := by
  let x := parameterPoint (value c)
  let s := graph p x (parameter_over _ (value_scalar c))
  let z := (Scheme.ΓSpecIso (.of (LineRing k))).inv (MvPolynomial.X 0)
  have point : x.appTop z = (Scheme.ΓSpecIso (.of k)).inv c := by
    change ((Scheme.ΓSpecIso (.of (LineRing k))).inv ≫
      (Spec.map (CommRingCat.ofHom (value c))).appTop).hom (MvPolynomial.X 0) = _
    rw [← Scheme.ΓSpecIso_inv_naturality]
    change (Scheme.ΓSpecIso (.of k)).inv (MvPolynomial.eval (fun _ => c) (MvPolynomial.X (0 : Fin 1))) = _
    rw [MvPolynomial.eval_X]
  change (s ≫ second p).appTop z = _
  rw [show s ≫ second p = p ≫ x from graph_second p x _]
  exact congrArg p.appTop.hom point

variable (N : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
  (a b : Pair N)

abbrev modelOver : SchemeOverField k :=
  ⟨cyclicCover N 2 a,cyclicCoverToBase N 2 a ≫ p⟩

abbrev familyPair : Pair (line (first p) N) :=
  onBase (first p) N (moving N a b (first p) (coordinate p))

abbrev projection :=
  cyclicCoverToBase (line (first p) N) 2 (familyPair p N a b)
abbrev family := projection p N a b ≫ second p

/-- Every rational fibre of the pencil is the actual quadratic cover of
the corresponding pairing on the original base. -/
theorem presented (x : Spec (.of k) ⟶ parameter k) (hx : x ≫ lineMap k = 𝟙 _) :
    Presented (family p N a b) x (modelOver p N
      (interpolate N a b ((graph p x hx).appTop (coordinate p)))) := by
  letI := affine_first p
  have h := graph_first p x hx
  have sp := specializes N a b (first p) (graph p x hx) h (coordinate p)
  obtain ⟨i,sq⟩ := fibre (first p) (graph p x hx) h N _ _ sp
  exact ⟨i,sq.paste_vert (graph_square p x hx)⟩

theorem mark (c : k) (σ : Pair N)
    (e : interpolate N a b (p.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) = σ)
    (sm : Smooth (modelOver p N σ).map) :
    SmoothMark (lineMap k) (family p N a b) (modelOver p N σ) := by
  let x := parameterPoint (value c)
  have hx : x ≫ lineMap k = 𝟙 _ := parameter_over _ (value_scalar c)
  have pr := presented p N a b (parameterPoint (value c)) (parameter_over _ (value_scalar c))
  rw [read_coordinate,e] at pr
  exact ⟨x,hx,pr,sm⟩

/-- Finite flatness of the cyclic algebra supplies flatness of the pencil.
The smooth-fibre locus then gives a single connected smooth proper family. -/
theorem compare [IsProper p] [Smooth p]
    (good : ∀ σ : Pair N, Smooth (modelOver p N σ).map → FanoMember (modelOver p N σ))
    (sa : Smooth (modelOver p N a).map) (sb : Smooth (modelOver p N b).map) :
    DeformationEquivalent (modelOver p N a) (modelOver p N b) := by
  letI := line_finiteType k
  have sq := IsPullback.of_hasPullback p (lineMap k)
  let _ : IsProper (second p) := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  let _ : Smooth (second p) := MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance
  letI : IsFinite (projection p N a b) :=
    MMP.Mori.isFinite_cyclicCoverToBase _ 2 (familyPair p N a b) (by decide)
  letI : Flat (projection p N a b) :=
    MMP.Mori.flat_cyclicCoverToBase _ 2 (familyPair p N a b) (by decide)
  letI : IsProper (family p N a b) := by unfold family; infer_instance
  letI : Flat (family p N a b) := by unfold family; infer_instance
  letI : LocallyOfFinitePresentation (family p N a b) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have ma := mark p N a b 0 a (by rw [map_zero,map_zero,interpolate_zero]) sa
  have mb := mark p N a b 1 b (by rw [map_one,map_one,interpolate_one]) sb
  exact connect_flat (fun x hx => ⟨_,presented p N a b x hx,good _⟩) ma mb

end
end FanoThreefolds.PanelF.ConnectedFamilies.Covers
