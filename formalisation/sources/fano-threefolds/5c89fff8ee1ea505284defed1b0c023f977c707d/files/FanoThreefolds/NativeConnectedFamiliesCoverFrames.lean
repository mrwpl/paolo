import FanoThreefolds.NativeConnectedFamiliesTarget
import FanoThreefolds.DoubleSolidConstructionRatios
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.TotalSpaceBaseChange
import StacksFrontier.AlgebraicGeometry.SymmetricPullback.Iso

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

abbrev structureModule (S : Scheme.{u}) := _root_.SheafOfModules.unit S.ringCatSheaf
abbrev line (g : Y ⟶ X) (M : X.Modules) := (Scheme.Modules.pullback g).obj M

theorem line_invertible (g : Y ⟶ X) (N : X.Modules)
    [hN : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N] :
    AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property (line g N) :=
  @Stacks.InvertiblePullback.isInvertible_pullback_ringCatSheaf Y X g N hN

attribute [local instance] line_invertible

section Coordinate
open Stacks.LineBundle

/-- Evaluate a point of a relative spectrum on a smaller open. Restricting
after the evaluation makes this independent of how the base map is written. -/
def readPoint {M : X.Modules}
    (p : Σ f : Z ⟶ X, (M ⟶ (Scheme.Modules.pushforward f).obj (structureModule Z)))
    (U : X.Opens) (V : Z.Opens) (h : V ≤ p.1 ⁻¹ᵁ U) (x : Γ(M,U)) : Γ(Z,V) :=
  Z.presheaf.map (homOfLE h).op (p.2.val.app (op U) x)

theorem readPoint_congr {M : X.Modules}
    {p q : Σ f : Z ⟶ X, (M ⟶ (Scheme.Modules.pushforward f).obj (structureModule Z))}
    (eq : p = q) (U : X.Opens) (V : Z.Opens)
    (h : V ≤ p.1 ⁻¹ᵁ U) (l : V ≤ q.1 ⁻¹ᵁ U) (x : Γ(M,U)) :
    readPoint p U V h x = readPoint q U V l x := by
  subst q
  rfl

abbrev coord (D : Situation.{u}) (U : D.X.Opens) (x : Γ(D.L,U)) :
    Γ(D.totalSpace,D.totalSpaceToBase ⁻¹ᵁ U) :=
  D.tautologicalMap.val.app (op U) x

theorem transpose_app (D : Situation.{u}) {T : Scheme.{u}} (g : T ⟶ D.X)
    (a : Z ⟶ T) (m : (D.baseChange g).L ⟶ (Scheme.Modules.pushforward a).obj (structureModule Z))
    (U : D.X.Opens) (x : Γ(D.L,U)) :
    ((D.transposeEquiv g a m).val.app (op U) x : Γ(Z,a ⁻¹ᵁ g ⁻¹ᵁ U)) =
      m.val.app (op (g ⁻¹ᵁ U)) (doubleSolidPulledFrame g D.L U x) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  have eq := adj.homEquiv_unit D.L _ m
  exact congrArg (fun b : D.L ⟶ (Scheme.Modules.pushforward g).obj
      ((Scheme.Modules.pushforward a).obj (structureModule Z)) =>
    (b.val.app (op U) x : Γ(Z,a ⁻¹ᵁ g ⁻¹ᵁ U))) eq

/-- The degree-one function for a pulled-back section is the pullback
of the old degree-one function along the cartesian map of total spaces. -/
theorem coord_baseChange (D : Situation.{u}) {T : Scheme.{u}} (g : T ⟶ D.X)
    (U : D.X.Opens) (x : Γ(D.L,U))
    (incl : (D.baseChange g).totalSpaceToBase ⁻¹ᵁ g ⁻¹ᵁ U ≤
      D.baseChangeToTotalSpace g ⁻¹ᵁ D.totalSpaceToBase ⁻¹ᵁ U) :
    (D.baseChangeToTotalSpace g).appLE (D.totalSpaceToBase ⁻¹ᵁ U)
        ((D.baseChange g).totalSpaceToBase ⁻¹ᵁ g ⁻¹ᵁ U) incl (coord D U x) =
      coord (D.baseChange g) (g ⁻¹ᵁ U) (doubleSolidPulledFrame g D.L U x) := by
  let E := D.baseChange g
  let V := E.totalSpaceToBase ⁻¹ᵁ g ⁻¹ᵁ U
  have same := (D.totalSpaceHomEquiv_eq (D.baseChangeToTotalSpace g)).symm.trans
    (D.totalSpaceHomEquiv_baseChangeToTotalSpace g)
  have a := readPoint_congr same U V incl le_rfl x
  let m := D.transposeEquiv g E.totalSpaceToBase E.tautologicalMap
  have rest : E.totalSpace.presheaf.map (homOfLE (le_refl V)).op
      (m.val.app (op U) x) = (m.val.app (op U) x : Γ(E.totalSpace,V)) := by
    rw [show (homOfLE (le_refl V)).op = 𝟙 _ from Subsingleton.elim _ _]
    exact ConcreteCategory.congr_hom (E.totalSpace.presheaf.map_id (op V)) _
  exact a.trans (rest.trans (transpose_app D g E.totalSpaceToBase E.tautologicalMap U x))

end Coordinate

variable (g : Y ⟶ X) (N : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]

abbrev piece (n : ℤ) := (cyclicCoverSituation N).symmetricAlgebra.piece n
abbrev Pair := piece N 2 ⟶ structureModule X
abbrev RelativePair := piece N 2 ⟶ (Scheme.Modules.pushforward g).obj (structureModule Y)

def pieceIso (n : ℤ) : line g (piece N n) ≅ piece (line g N) n :=
  Stacks.RingedSpace.pullbackSymmetricPieceIso g.toLRSHom.toShHom
    (cyclicCoverSituation N).isSymmetricAlgebra_symmetricAlgebra
    (cyclicCoverSituation (line g N)).isSymmetricAlgebra_symmetricAlgebra n

def onBase (m : RelativePair g N) : Pair (line g N) :=
  (pieceIso g N 2).inv ≫ ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm m

def lifted (n : ℤ) (U : X.Opens) (s : Γ(piece N n,U)) :
    Γ(piece (line g N) n,g ⁻¹ᵁ U) :=
  (pieceIso g N n).hom.val.app (op (g ⁻¹ᵁ U)) (doubleSolidPulledFrame g (piece N n) U s)

theorem onBase_app (m : RelativePair g N) (U : X.Opens) (x : Γ(piece N 2,U)) :
    ((onBase g N m).val.app (op (g ⁻¹ᵁ U)) (lifted g N 2 U x) : Γ(Y,g ⁻¹ᵁ U)) =
      m.val.app (op U) x := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let t := (adj.homEquiv _ _).symm m
  let z := doubleSolidPulledFrame g (piece N 2) U x
  have e : (pieceIso g N 2).inv.val.app (op (g ⁻¹ᵁ U)) (lifted g N 2 U x) = z :=
    congrArg (fun f : line g (piece N 2) ⟶ line g (piece N 2) =>
      f.val.app (op (g ⁻¹ᵁ U)) z) (pieceIso g N 2).hom_inv_id
  have h : adj.unit.app (piece N 2) ≫ (Scheme.Modules.pushforward g).map t = m :=
    (adj.homEquiv_unit _ _ t).symm.trans ((adj.homEquiv _ _).apply_symm_apply m)
  exact (congrArg (t.val.app (op (g ⁻¹ᵁ U))) e).trans
    (congrArg (fun f : RelativePair g N => f.val.app (op U) x) h)

abbrev gen (U : X.Opens) (x : Γ(N,U)) : Γ(piece N 1,U) :=
  (cyclicCoverSituation N).symmetricAlgebraGen.val.app (op U) x

abbrev square (U : X.Opens) (x : Γ(N,U)) : Γ(piece N 2,U) :=
  ((cyclicCoverSituation N).symmetricAlgebra.mul 1 1).app (op U) (gen N U x) (gen N U x)

theorem lifted_gen (U : X.Opens) (x : Γ(N,U)) :
    lifted g N 1 U (gen N U x) =
      gen (line g N) (g ⁻¹ᵁ U) (doubleSolidPulledFrame g N U x) := by
  let D := cyclicCoverSituation N
  let E := cyclicCoverSituation (line g N)
  let V := g ⁻¹ᵁ U
  have e : (Scheme.Modules.pullback g).map D.symmetricAlgebraGen ≫
      (pieceIso g N 1).hom = E.symmetricAlgebraGen :=
    Stacks.RingedSpace.pullbackSymmetricPieceIso_generator g.toLRSHom.toShHom
      D.isSymmetricAlgebra_symmetricAlgebra E.isSymmetricAlgebra_symmetricAlgebra
  have nat := Scheme.Modules.unit_app_val_app_naturality g D.symmetricAlgebraGen U x
  exact (congrArg ((pieceIso g N 1).hom.val.app (op V)) nat.symm).trans
    (congrArg (fun f : line g N ⟶ piece (line g N) 1 =>
      f.val.app (op V) (doubleSolidPulledFrame g N U x)) e)

theorem lifted_square (U : X.Opens) (x : Γ(N,U)) :
    lifted g N 2 U (square N U x) =
      square (line g N) (g ⁻¹ᵁ U) (doubleSolidPulledFrame g N U x) := by
  let D := cyclicCoverSituation N
  let E := cyclicCoverSituation (line g N)
  let V := g ⁻¹ᵁ U
  let f := g.toLRSHom.toShHom
  let z := gen N U x
  let b := pullbackUnit f (piece N 1) (op U) z
  have mul := Stacks.RingedSpace.pullbackSymmetricPieceIso_mul f
    D.isSymmetricAlgebra_symmetricAlgebra E.isSymmetricAlgebra_symmetricAlgebra 1 1 (op V) b b
  have eq := Stacks.RingedSpace.pullbackGradedAlgebra_mul_pullbackUnit f
    D.symmetricAlgebra 1 1 U z z
  refine (congrArg ((pieceIso g N 2).hom.val.app (op V)) eq.symm).trans
    (mul.trans ?_)
  exact congrArg₂ (fun a b => (E.symmetricAlgebra.mul 1 1).app (op V) a b)
    (lifted_gen g N U x) (lifted_gen g N U x)

theorem square_function (U : X.Opens) (x : Γ(N,U)) :
    symSpecFunction N 2 U (square N U x) =
      coord (cyclicCoverSituation N) U x * coord (cyclicCoverSituation N) U x :=
  ((cyclicCoverSituation N).totalFunction_mul 1 1 U (gen N U x) (gen N U x)).symm

theorem exists_frame (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ b : Γ(N,U.1), Function.Bijective (fun a : Γ(X,U.1) => a • b) := by
  obtain ⟨U,hx,_,⟨e⟩⟩ := AlgebraicGeometry.exists_affineOpens_linearEquiv_le X N x ⊤ trivial
  refine ⟨U,hx,e.symm 1,?_⟩
  have h : (fun a : Γ(X,U.1) => a • e.symm 1) = e.symm := by
    funext a
    rw [← e.symm.map_smul,smul_eq_mul,mul_one]
  rw [h]
  exact e.symm.bijective

abbrev upstairs (U : X.affineOpens) : (symSpec N).affineOpens := by
  letI : IsAffineHom (symSpecToBase N) := Stacks.RelativeSpec.isAffineHom_toBase _
  exact ⟨symSpecToBase N ⁻¹ᵁ U.1,U.2.preimage (symSpecToBase N)⟩

/-- One frame gives the entire scheme-theoretic ideal over the affine chart. -/
theorem ideal_chart (m : Pair N) (U : X.affineOpens) (b : Γ(N,U.1))
    (hb : Function.Bijective (fun a : Γ(X,U.1) => a • b)) :
    (cyclicCoverIdeal N 2 m).ideal (upstairs N U) =
      Ideal.span {cyclicCoverGenerator N 2 m U.1 (square N U.1 b)} := by
  have h := MMP.Mori.ideal_cyclicCoverIdeal N 2 m U (upstairs N U) le_rfl
  let V := symSpecToBase N ⁻¹ᵁ U.1
  have r : ∀ z : Γ(symSpec N,V), (symSpec N).presheaf.map (homOfLE (le_refl V)).op z = z := by
    intro z
    rw [show (homOfLE (le_refl V)).op = 𝟙 _ from Subsingleton.elim _ _]
    exact ConcreteCategory.congr_hom ((symSpec N).presheaf.map_id (op V)) z
  rw [h]
  refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · rintro _ ⟨z,rfl⟩
    let _ : N.IsQuasicoherent := Stacks.Divisors.isQuasicoherent_of_isInvertible N
    have sq := doubleSolid_symmetricSquare_frame N U (gen N U.1 b) (by
      unfold gen
      rw [(cyclicCoverSituation N).symmetricAlgebraGen_eq]
      exact doubleSolid_frame_iso (cyclicCoverSituation N).symmetricAlgebraGenIso U.1 b hb)
    obtain ⟨a,rfl⟩ := sq.2 z
    have e := (r _).trans (MMP.Mori.cyclicCoverGenerator_smul N 2 m U.1 a (square N U.1 b))
    let t : Γ(symSpec N,V) := cyclicCoverGenerator N 2 m U.1 (square N U.1 b)
    have mem : t ∈ Ideal.span {t} := Ideal.subset_span (Set.mem_singleton t)
    exact (congrArg (fun w : Γ(symSpec N,V) => w ∈ Ideal.span {t}) e).mpr
      (Ideal.mul_mem_left _ _ mem)
  · exact Ideal.subset_span ⟨square N U.1 b,r _⟩

end
end FanoThreefolds.PanelF.ConnectedFamilies.Covers
