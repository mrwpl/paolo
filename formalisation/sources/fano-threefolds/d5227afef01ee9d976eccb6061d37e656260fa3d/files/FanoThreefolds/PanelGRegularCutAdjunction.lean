import FanoThreefolds.PanelGRegularCutTarget
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.RankZero
import FanoThreefolds.PanelGRegularCutEquations
import StacksFrontier.AlgebraicGeometry.Conormal.SquareFlatIso
import Mathlib.Algebra.BigOperators.Fin

section
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
universe u
namespace FanoThreefolds.PanelG.RegularCut

@[instance_reducible] private noncomputable local instance tensorForSequence (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2

/-- Top exterior powers in an exact sequence. Rank zero of the quotient is allowed. -/
noncomputable def determinantOfExact {X : Scheme.{u}} (T : ShortComplex X.Modules)
    (short : T.ShortExact) (c e : ℕ)
    (left : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} T.X₁ c)
    (right : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} T.X₃ e) :
    Scheme.Modules.exteriorPower T.X₂ ((c+e : ℕ) : ℤ) ≅
      Scheme.Modules.exteriorPower T.X₁ (c : ℤ) ⊗ Scheme.Modules.exteriorPower T.X₃ (e : ℤ) := by
  cases e with
  | zero =>
    letI zeroRank : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} T.X₃ 0 := right
    letI : IsIso T.f := short.isIso_f_iff.2 (Stacks.Chow.isZero_of_isFiniteLocallyFreeOfRank_zero T.X₃)
    let z : Scheme.Modules.exteriorPower T.X₃ 0 ≅ 𝟙_ X.Modules :=
      (_root_.SheafOfModules.algebras _ T.X₃).exteriorPieceZeroIsoUnit
    exact (Scheme.Modules.exteriorPowerFunctor X (c : ℤ)).mapIso (asIso T.f).symm ≪≫
      (ρ_ _).symm ≪≫ whiskerLeftIso _ z.symm
  | succ n =>
    exact (Scheme.Modules.exteriorPowerTensorExteriorPowerIso T.f T.g T.zero short c n
      (hE' := left) (hE'' := right)).symm

theorem conormalAdjunction_proved : ConormalAdjunctionStatement.{u} := by
  intro S Y X j _ p c e _ _
  letI : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth e (j ≫ p)
  let T : ShortComplex X.Modules := Stacks.ConormalSequenceRight.conormalShortComplex j p
  let cmp : T.X₁ ≅ Stacks.Conormal.conormalSheaf j :=
    Stacks.ConormalSequenceUnramifiedPair.conormalSheafComparisonIso j
  have rankC : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (R := X.ringCatSheaf) (Stacks.Conormal.conormalSheaf j : X.Modules) c := by
    simpa only [Nat.add_sub_cancel] using
      Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension j p (c+e) e
  let left := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u} cmp.symm (h := rankC)
  let right := Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials (j ≫ p) e
  have short := Stacks.ConormalSequenceRight.conormalShortComplex_shortExact j p inferInstance
  exact ⟨Scheme.Modules.exteriorPowerPullbackIso j (Scheme.Hom.relativeDifferentials p) ((c+e : ℕ) : ℤ) ≪≫
    determinantOfExact T short c e left right ≪≫
    whiskerRightIso ((Scheme.Modules.exteriorPowerFunctor X (c : ℤ)).mapIso cmp) _⟩

theorem cartierConormal_proved : CartierConormalStatement.{u} := by
  intro Y L M _ _ t reg e D
  exact ⟨(Stacks.ConormalSequenceUnramifiedPair.conormalSheafComparisonIso D.subschemeι).symm ≪≫
    conormalSheafZeroSchemeIso Y L t M e reg⟩

theorem cartierIntersection_proved : CartierIntersectionStatement.{u} := by
  intro k _ Y Z p _ j _ n hd L _ B t reg D
  letI : Stacks.Ample.IsInvertibleModule Z B := isInvertible_pullbackObj j (L 0)
  letI eff : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Z B t).2 reg
  let hD := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p j n hd D
  exact ⟨hD,intersectionNumber_eq_of_isEffectiveCartierDivisor k p j n hd L D hD
    (invertibleSheafIsoZeroSchemeOfIsRegularSection B t reg)⟩

end FanoThreefolds.PanelG.RegularCut
end

section
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u

namespace FanoThreefolds.PanelG.RegularCut
attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible

@[instance_reducible] private noncomputable local instance cutWedgeTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2

variable {k : Type u} [Field k] {N : ℕ}

def totalDegree (ls : List (Form k N)) : ℤ := (ls.map fun a => (a.1 : ℤ)).sum

theorem totalDegree_snoc (ls : List (Form k N)) (f : Form k N) :
    totalDegree (ls ++ [f]) = totalDegree ls + f.1 := by simp [totalDegree]

noncomputable def cutTwistProduct {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))
    (a b c : ℤ) (rel : a+b=c) : cutTwist j a ⊗ cutTwist j b ≅ cutTwist j c :=
  (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso j _ _).symm ≪≫
    (Scheme.Modules.pullback j).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso (polyGrading k N)
        (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k N) a b ≪≫
        eqToIso (congrArg (twistingSheaf (polyGrading k N)) rel))

noncomputable def cutTwistUnit {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) :
    cutTwist j 0 ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pullback j).mapIso (Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k N)) ≪≫
    pullbackObjUnitIsoUnit j

private noncomputable def sourceIsoConormal {X Y P : Scheme.{u}}
    (b : Y ⟶ P) [IsImmersion b] (j : X ⟶ P) [IsImmersion j] (e : Y ≅ X) (tr : e.hom ≫ j = b) :
    (Scheme.Modules.pullback e.hom).obj (Stacks.Conormal.conormalSheaf j) ≅ Stacks.Conormal.conormalSheaf b := by
  have opposite : IsPullback e.hom b j (𝟙 P) := IsPullback.of_horiz_isIso ⟨by simpa using tr⟩
  let sq : IsPullback b e.hom (𝟙 P) j := opposite.flip
  let f := Stacks.Immersion.immersionConormalSheafMap b j e.hom (𝟙 P) (Stacks.Immersion.toShHom_square sq.w)
  have hf : IsIso f := Stacks.Immersion.isIso_immersionConormalSheafMap_of_flat b j e.hom (𝟙 P) sq
  exact @asIso _ _ _ _ f hf

/-- The conormal of the composite cut is locally free of the number of steps.
Its determinant remembers every original degree, including through singular prefixes. -/
theorem CutTower.conormalData {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    {ls : List (Form k N)} (t : CutTower k N j ls) :
    ∀ [h : IsClosedImmersion j],
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (R := X.ringCatSheaf)
        (Stacks.Conormal.conormalSheaf j : X.Modules) ls.length ∧
      Nonempty (Scheme.Modules.exteriorPower (Stacks.Conormal.conormalSheaf j) (ls.length : ℤ) ≅
        cutTwist j (- totalDegree ls)) := by
  induction t with
  | nil =>
    intro hc
    let P := AlgebraicGeometry.Proj (polyGrading k N)
    let p := projToSpecCoeff k N
    letI : SmoothOfRelativeDimension N p := Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k N
    letI : SmoothOfRelativeDimension N (𝟙 P ≫ p) := by rw [Category.id_comp]; infer_instance
    have rank := Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension (𝟙 P) p N N
    let C : P.Modules := Stacks.Conormal.conormalSheaf (𝟙 P)
    let z : Scheme.Modules.exteriorPower C 0 ≅ 𝟙_ P.Modules :=
      (_root_.SheafOfModules.algebras _ C).exteriorPieceZeroIsoUnit
    exact ⟨by simpa only [Nat.sub_self,List.length_nil] using rank,⟨z ≪≫ (cutTwistUnit (𝟙 P)).symm⟩⟩
  | @snoc X j ls prev f reg ih =>
    intro hc
    letI : IsClosedImmersion j := prev.closedImmersion
    obtain ⟨oldRank,⟨oldDet⟩⟩ := @ih ‹IsClosedImmersion j›
    letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (R := X.ringCatSheaf) (Stacks.Conormal.conormalSheaf j : X.Modules) ls.length := oldRank
    let D := cutIdeal j f
    let a := D.subschemeι
    let q := a ≫ j
    let S : ShortComplex D.subscheme.Modules := Stacks.Immersion.conormalSequenceShortComplex a j
    have cart : Stacks.Divisors.IsEffectiveCartierDivisor D :=
      (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X _ (cutSection j f)).2 reg
    have regular := Stacks.AlgebraicGeometry.isRegularImmersion_subschemeι_of_isEffectiveCartierDivisor D cart
    have short := Stacks.AlgebraicGeometry.RegularIdealSheaf.conormalSequence_shortExact a j
      (Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_of_isKoszulRegularImmersion a
        (Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_isRegularImmersion a regular))
    let m : ℤ := f.1
    let inv : cutTwist j (-m) ⊗ cutTwist j m ≅ 𝟙_ X.Modules :=
      cutTwistProduct j (-m) m 0 (by omega) ≪≫ cutTwistUnit j
    let r : S.X₃ ≅ cutTwist q (-m) :=
      (cartierConormal_proved X _ _ (cutSection j f) reg inv).some ≪≫
        (Scheme.Modules.pullbackComp a j).app (twistingSheaf (polyGrading k N) (-m))
    let left : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} S.X₁ ls.length :=
      AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback a (Stacks.Conormal.conormalSheaf j : X.Modules) ls.length
    let right : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} S.X₃ 1 :=
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u} r.symm
        (h := AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible D.subscheme (cutTwist q (-m)))
    have rank := Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact S short ls.length 1 left right
    let l : Scheme.Modules.exteriorPower S.X₁ (ls.length : ℤ) ≅ cutTwist q (- totalDegree ls) :=
      (Scheme.Modules.exteriorPowerPullbackIso a (Stacks.Conormal.conormalSheaf j) (ls.length : ℤ)).symm ≪≫
        (Scheme.Modules.pullback a).mapIso oldDet ≪≫
        (Scheme.Modules.pullbackComp a j).app (twistingSheaf (polyGrading k N) (- totalDegree ls))
    let det := determinantOfExact S short ls.length 1 left right
    let e := det ≪≫ whiskerRightIso l _ ≪≫
      whiskerLeftIso _ (Scheme.Modules.exteriorPowerOneIsoSelf S.X₃ ≪≫ r) ≪≫
      cutTwistProduct q (-totalDegree ls) (-m) (-totalDegree (ls ++ [f]))
        (by rw [totalDegree_snoc]; dsimp [m]; omega)
    rw [List.length_append,List.length_singleton]
    exact ⟨rank,⟨e⟩⟩
  | @overIso X Y j b ls prev e tr ih =>
    intro hc
    letI : IsClosedImmersion j := prev.closedImmersion
    obtain ⟨oldRank,⟨oldDet⟩⟩ := @ih ‹IsClosedImmersion j›
    letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (R := X.ringCatSheaf) (Stacks.Conormal.conormalSheaf j : X.Modules) ls.length := oldRank
    let w := sourceIsoConormal b j e tr
    let rank := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u} w
      (h := AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback e.hom (Stacks.Conormal.conormalSheaf j : X.Modules) ls.length)
    let v := Scheme.Modules.exteriorPowerFunctor Y (ls.length : ℤ)
    refine ⟨rank,⟨v.mapIso w.symm ≪≫ (Scheme.Modules.exteriorPowerPullbackIso e.hom _ (ls.length : ℤ)).symm ≪≫
      (Scheme.Modules.pullback e.hom).mapIso oldDet ≪≫ (Scheme.Modules.pullbackComp e.hom j).app _ ≪≫ ?_⟩⟩
    exact eqToIso (congrArg (fun i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N) => cutTwist i (-totalDegree ls)) tr)

end FanoThreefolds.PanelG.RegularCut
end

section
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open scoped BigOperators
universe u

namespace FanoThreefolds.PanelG.RegularCut
attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible
@[instance_reducible] private noncomputable local instance cutCanonicalTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2

variable {k : Type u} [Field k] {N c : ℕ}

abbrev formList (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i)) : List (Form k N) :=
  List.ofFn (fun i => ⟨d i,F i⟩)

theorem totalDegree_formList (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i)) :
    totalDegree (formList d F) = ∑ i, (d i : ℤ) := by
  exact (congrArg List.sum (List.map_ofFn (f := fun i => (⟨d i,F i⟩ : Form k N))
    (g := fun a => (a.1 : ℤ)))).trans (Fin.sum_ofFn (fun i => (d i : ℤ)))

/-- The actual supplied closed immersion is a tower of regular Cartier cuts by the
original equations, up to isomorphisms over the original projective space. -/
theorem projectiveCutTower (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i))
    {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j]
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      (List.ofFn fun i => (F i).val)) (ker : j.ker = ⨆ i, equationIdeal (F i)) :
    CutTower k N j (formList d F) := by
  let ls := formList d F
  have regs : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      (ls.map fun a => (a.2 : MvPolynomial (Fin (N+1)) k)) := by
    simpa only [ls,formList,List.map_ofFn,Function.comp_def] using reg
  have base := cutTower_of_prefix_regular (k := k) (N := N)
    regular_cutSection_of_regular_append ls regs
  apply cutTower_of_same_kernel _ _ base
  exact (Scheme.IdealSheafData.ker_subschemeι _).trans ((formsIdeal_ofFn d F).trans ker.symm)

/-- Adjunction on the smooth final source of an ordered tower; no intermediate
cut is required to be smooth, reduced, or integral. -/
theorem canonicalOfTower {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    [IsClosedImmersion j] {ls : List (Form k N)} (t : CutTower k N j ls)
    (e : ℕ) [SmoothOfRelativeDimension e (j ≫ projToSpecCoeff k N)] (dim : ls.length + e = N) :
    Nonempty (relativeTop (j ≫ projToSpecCoeff k N) e ≅ cutTwist j (totalDegree ls - ((N : ℤ)+1))) := by
  let P := AlgebraicGeometry.Proj (polyGrading k N)
  let p := projToSpecCoeff k N
  let w := relativeTop (j ≫ p) e
  let b := totalDegree ls
  let m := -((N : ℤ)+1)
  letI : SmoothOfRelativeDimension (ls.length + e) p :=
    dim.symm ▸ Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k N
  obtain ⟨_,⟨cd⟩⟩ := t.conormalData
  let ambient : relativeTop p (ls.length + e) ≅ AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k N) m :=
    eqToIso (congrArg (relativeTop p) dim) ≪≫
      Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k N
  let adj : cutTwist j m ≅ cutTwist j (-b) ⊗ w :=
    ((Scheme.Modules.pullback j).mapIso ambient).symm ≪≫
      (conormalAdjunction_proved (Spec (.of k)) P X j p ls.length e).some ≪≫ whiskerRightIso cd w
  let inv : cutTwist j b ⊗ cutTwist j (-b) ≅ 𝟙_ X.Modules :=
    cutTwistProduct j b (-b) 0 (by omega) ≪≫ cutTwistUnit j
  exact ⟨(λ_ w).symm ≪≫ whiskerRightIso inv.symm w ≪≫ (α_ (cutTwist j b) (cutTwist j (-b)) w) ≪≫
    whiskerLeftIso (cutTwist j b) adj.symm ≪≫ cutTwistProduct j b m (b-((N:ℤ)+1)) (by dsimp [m]; omega)⟩

theorem projectiveCompleteIntersectionCanonical (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i))
    {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j]
    (e : ℕ) [SmoothOfRelativeDimension e (j ≫ projToSpecCoeff k N)] (dim : c + e = N)
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k) (List.ofFn fun i => (F i).val))
    (ker : j.ker = ⨆ i, equationIdeal (F i)) :
    Nonempty (relativeTop (j ≫ projToSpecCoeff k N) e ≅ cutTwist j ((∑ i, (d i : ℤ)) - ((N:ℤ)+1))) := by
  have cut := projectiveCutTower d F j reg ker
  have idim : (formList d F).length + e = N := by simpa only [formList,List.length_ofFn] using dim
  simpa only [totalDegree_formList] using canonicalOfTower cut e idim

end FanoThreefolds.PanelG.RegularCut
end
