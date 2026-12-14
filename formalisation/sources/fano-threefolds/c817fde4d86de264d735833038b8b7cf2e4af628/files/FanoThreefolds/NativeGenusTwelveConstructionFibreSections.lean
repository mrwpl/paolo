import FanoThreefolds.APIDeformationRelationTarget
import FanoThreefolds.ClaudeDeformationInvariantsUnit36
import FanoThreefolds.ClaudeDeformationInvariantsUnit37
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatRankOpenUniversal
import StacksFrontier.AlgebraicGeometry.Perfect.InvertibleFibreEulerConstant
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.SupportedDevissage

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open FanoThreefolds.PanelF.API20261208 FanoThreefolds.PanelF.Claude20261208
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Family
noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Y S : Scheme.{u}} [IrreducibleSpace S] {f : Y ⟶ S}
    [SmoothOfRelativeDimension 3 f] [IsProper f] [GeometricallyConnected f]

/-- The sheaf is trivial at one Fano fibre. If its section space vanished
somewhere, that open locus would meet all three higher vanishing loci.
On the residue-field fibre there the Euler sum would be zero instead of one. -/
theorem positive_fibreBetti {p : Spec (.of k) ⟶ S} {A : SchemeOverField k} {a : A.obj ⟶ Y}
    (sq : IsPullback a A.map f p) (fano : FanoMember A)
    (L : Y.Modules) (inv : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    (triv : (Scheme.Modules.pullback a).obj L ≅ SheafOfModules.unit A.obj.ringCatSheaf)
    (x : S) : 0 < FibreBetti.fibreBetti f L 0 x := by
  letI := SmoothOfRelativeDimension.smooth 3 f
  let ff := isFlatFamily_of_isInvertible₃₆ f (finitePresentation_of_isProper₃₆ f) L inv
  let y := IsLocalRing.closedPoint k
  have van (i : ℕ) (hi : 0 < i) : Module.finrank k
      (cohomologyOverField k A.map ((Scheme.Modules.pullback a).obj L) i) = 0 :=
    (finrank_cohomologyOverField_congr₃₇ A.map triv i).trans (fano_hq_unit₃₇ fano i hi)
  have hv (i : ℕ) (hi : 0 < i) : FibreBetti.fibreBetti f L i (p y) = 0 :=
    (fibreBetti_fieldPoint₃₆ ff p A.map a sq i y).trans (van i hi)
  apply Nat.pos_of_ne_zero
  intro bad
  obtain ⟨U,oU,hU,u⟩ := exists_open_fibreBetti_eq_zero₃₆ ff 0 x bad
  obtain ⟨V,oV,hV,v⟩ := exists_open_fibreBetti_eq_zero₃₆ ff 1 _ (hv 1 (by decide))
  obtain ⟨W,oW,hW,w⟩ := exists_open_fibreBetti_eq_zero₃₆ ff 2 _ (hv 2 (by decide))
  obtain ⟨D,oD,hD,d⟩ := exists_open_fibreBetti_eq_zero₃₆ ff 3 _ (hv 3 (by decide))
  obtain ⟨z,hu,⟨hv',hw⟩,hd⟩ := nonempty_preirreducible_inter oU ((oV.inter oW).inter oD)
    ⟨x,hU⟩ ⟨p y,⟨hV,hW⟩,hD⟩
  let K := S.residueField z
  let t := S.fromSpecResidueField z
  let g := pullback.snd f t
  let b := pullback.fst f t
  let F := (Scheme.Modules.pullback b).obj L
  have cart : IsPullback b g f t := IsPullback.of_hasPullback _ _
  have val (i : ℕ) :
      FibreBetti.fibreBetti f L i z = Module.finrank K (cohomologyOverField K g F i) := by
    have eq := fibreBetti_fieldPoint₃₆ ff t g b cart i (IsLocalRing.closedPoint K)
    have pt : t (IsLocalRing.closedPoint K) = z := S.fromSpecResidueField_apply z _
    exact (congrArg (FibreBetti.fibreBetti f L i) pt).symm.trans eq
  have conn : ConnectedSpace (pullback f t : Scheme.{u}) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f) t b g cart
  have rel : SmoothOfRelativeDimension 3 g :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 3).of_isPullback cart inferInstance
  letI : IsProper g := inferInstanceAs (IsProper (pullback.snd f t))
  have dim := @topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field
    (S.residueField z) _ (pullback f t) conn.toNonempty 3 g rel
  have vz (i : ℕ) (hi : 0 < i) : Module.finrank K (cohomologyOverField K g F i) = 0 := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ 3 < i by omega) with rfl | rfl | rfl | gt
    · exact (val 1).symm.trans (v z hv')
    · exact (val 2).symm.trans (w z hw)
    · exact (val 3).symm.trans (d z hd)
    · have zero := TopDegreeFiniteness.isZero_cohomologyOverField_of_finiteType_of_topologicalKrullDim_le
        K g F (d := 3) dim.le gt
      letI := (ModuleCat.isZero_iff_subsingleton).1 zero
      exact Module.finrank_zero_of_subsingleton
  have a0 := (finrank_cohomologyOverField_congr₃₇ A.map triv 0).trans (fano_h0_unit₃₇ fano)
  have z0 := (val 0).symm.trans (u z hu)
  obtain ⟨fp,flat⟩ := isFinitePresentation_and_isFlatOver_of_isInvertible f L inv
  letI : PreconnectedSpace S := (IrreducibleSpace.connectedSpace S).toPreconnectedSpace
  have chi := eulerSum_eq_of_isPullback_of_isFlatOver f L fp flat p t a A.map sq b g cart
  change eulerSum k A.map ((Scheme.Modules.pullback a).obj L) = eulerSum K g F at chi
  rw [eulerSum_eq_finrank_zero₃₇ _ _ van,eulerSum_eq_finrank_zero₃₇ _ _ vz,a0,z0] at chi
  norm_num at chi

end
end FanoThreefolds.PanelE.GenusTwelve.Family
