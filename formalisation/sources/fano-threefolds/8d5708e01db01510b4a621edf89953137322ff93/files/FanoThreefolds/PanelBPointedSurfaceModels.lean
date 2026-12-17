import DelPezzo.CubicLinesPicard
import DelPezzo.QuadricToPlane
import FanoThreefolds.PanelBPrimitiveSurfaceDegree
import DelPezzo.CubicLinesPicardClasses
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.Modules.ExteriorPowerDeterminant
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
import FanoThreefolds.PanelBPointedPicardRoots
import FanoThreefolds.PanelBUnmarkedExceptional
import FanoThreefolds.PanelBPencilPicard
import FanoThreefolds.PanelBGenericSurfaceGeometry

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard
open DelPezzo

universe u
namespace FanoThreefolds.PanelB.DegreeBound

private theorem injective_on_integer_coordinates {n : ℕ} {m : ℤ} (hm : m ≠ 0) :
    Function.Injective (fun z : ℤ × (Fin n → ℤ) => m • z) := by
  intro x y h
  apply Prod.ext
  · exact mul_left_cancel₀ hm (by simpa [zsmul_eq_mul] using congrArg Prod.fst h)
  · funext i
    exact mul_left_cancel₀ hm (by
      simpa [zsmul_eq_mul] using congrArg (fun v : ℤ × (Fin n → ℤ) => v.2 i) h)

private theorem injective_zsmul_of_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (inj : Function.Injective f) (m : ℤ)
    (cancel : Function.Injective (fun b : B => m • b)) :
    Function.Injective (fun a : A => m • a) := by
  intro x y h
  apply inj
  apply cancel
  exact (f.map_zsmul m x).symm.trans ((congrArg f h).trans (f.map_zsmul m y))

private theorem picard_zsmul_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (m : ℤ)
    (cancel : Function.Injective (fun y : ofScheme Y => m • y)) :
    Function.Injective (fun x : ofScheme X => m • x) := by
  apply injective_zsmul_of_hom (schemePullbackClassHom e.inv) _ m cancel
  have left : Function.LeftInverse (schemePullbackClass e.hom) (schemePullbackClass e.inv) := by
    intro x
    rw [schemePullbackClass_comp, e.hom_inv_id, schemePullbackClass_id]
  exact left.injective

/-- The Picard group of the actual split quadric has unique roots. Its point blowup
has plane blowup coordinates, and the point decomposition embeds the original group. -/
theorem splitQuadric_picard_zsmul_injective {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (model : IsSplitQuadricOver s)
    (m : ℤ) (hm : m ≠ 0) : Function.Injective (fun x : ofScheme X => m • x) := by
  classical
  obtain ⟨e, _⟩ := model
  apply picard_zsmul_of_iso e m
  let l := projToSpecCoeff k 1
  let Q := pullback l l
  let q := pullback.fst l l ≫ l
  let p := QuadricProduct.markedPoint k
  have hp := QuadricProduct.markedPoint_closed k
  obtain ⟨_, _, _, a, b, ha, hb, _, _, _, plane, _⟩ :=
    quadricToPlaneAt_markedPoint k
  let T : Finset (AlgebraicGeometry.Proj (polyGrading k 2)) := {a,b}
  have hpT : ∀ v ∈ T, IsClosed ({v} : Set _) := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ha
    · rcases Finset.mem_singleton.mp hv with rfl
      exact hb
  have hc := OrdinaryCentres.closed_finset T hpT
  have same : quadricPairIdeal a b ha hb = OrdinaryCentres.finiteIdeal T hc := by
    apply congrArg Scheme.IdealSheafData.vanishingIdeal
    apply SetLike.coe_injective
    simp [T, Set.singleton_union, Set.pair_comm]
  obtain ⟨coord, _, _⟩ := CubicPicard.coordinates_plane_finite (k := k) T hc hpT
  have planeFree : Function.Injective (fun z : ofScheme (blowUp (quadricPairIdeal a b ha hb)) => m • z) := by
    rw [same]
    exact injective_zsmul_of_hom coord.symm.toAddMonoidHom coord.symm.injective m
      (injective_on_integer_coordinates hm)
  have upstairs := picard_zsmul_of_iso plane m planeFree
  obtain ⟨decomp, _, _⟩ :=
    CubicPicard.point_decomposition q (projectiveLineProduct_surface k) p hp
  intro x y h
  have eqn : m • decomp (x, 0) = m • decomp (y, 0) := by
    rw [← map_zsmul, ← map_zsmul]
    exact congrArg decomp (Prod.ext h (by simp))
  exact congrArg Prod.fst (decomp.injective (upstairs eqn))

end FanoThreefolds.PanelB.DegreeBound
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Picard (ofScheme schemePullbackClassHom)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

set_option maxHeartbeats 1000000

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.PanelB.recognitionFixedMonoidal MvPolynomial.gradedAlgebra

private theorem surfaceOrdinaryCanonical {k : Type u} [Field k] {Q : Scheme.{u}}
    (r : Q ⟶ Spec (.of k)) (hs : DelPezzo.IsSmoothProjectiveIntegralSurface r) :
    Stacks.SheafOfModules.IsInvertible Q.presheaf Q.ringCatIsSheaf
      (DelPezzo.canonicalBundle r) := by
  letI : IsProjectiveVariety k r := hs.1
  letI : MMP.Mori.IsVariety k r := hs.1.toIsVariety
  letI : Smooth r := hs.2.1
  letI : IsLocallyNoetherian Q := LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal Q := isNormal_of_isRegular Q (isRegular_of_smooth_over_field r)
  letI : CompactSpace Q := QuasiCompact.compactSpace_of_compactSpace r
  exact DelPezzo.canonicalBundle_invertible r ((MMP.Mori.isSmoothScheme_iff r).2 hs.2.1) hs.2.2

private noncomputable def sameSquareDifferentials {S P Q : Scheme.{u}} (l : P ⟶ S)
    (p q : Q ⟶ P) (pb : IsPullback p q l l) :
    ((Scheme.Modules.pullback p).obj (Scheme.Hom.relativeDifferentials l) ⊞
     (Scheme.Modules.pullback q).obj (Scheme.Hom.relativeDifferentials l)) ≅
       Scheme.Hom.relativeDifferentials (p ≫ l) :=
  letI := Scheme.Hom.isIso_biprodDesc_relativeDifferentialsMap p q l l pb
  asIso (biprod.desc
    (Scheme.Hom.relativeDifferentialsMap p l (p ≫ l) (𝟙 S) (Category.comp_id (p ≫ l)).symm)
    (Scheme.Hom.relativeDifferentialsMap q l (p ≫ l) (𝟙 S)
      (pb.w.symm.trans (Category.comp_id (p ≫ l)).symm)))

private noncomputable def rankOneBiprodDet {Q : Scheme.{u}} (A B : Q.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} A 1]
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} B 1] :
    A ⊗ B ≅ Scheme.Modules.exteriorPower (A ⊞ B) (2 : ℤ) :=
  whiskerRightIso (Scheme.Modules.exteriorPowerOneIsoSelf A).symm B ≪≫
  whiskerLeftIso _ (Scheme.Modules.exteriorPowerOneIsoSelf B).symm ≪≫
  Scheme.Modules.exteriorPowerTensorExteriorPowerIso
    (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B) biprod.inl_snd
    (ShortComplex.Splitting.ofHasBinaryBiproduct A B).shortExact 1 0

private theorem halfCanonical_of_square {k : Type u} [Field k] {P Q : Scheme.{u}}
    (l : P ⟶ Spec (.of k)) (p q : Q ⟶ P) (pb : IsPullback p q l l)
    (hs : DelPezzo.IsSmoothProjectiveIntegralSurface (p ≫ l))
    (wi : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf (Scheme.Hom.relativeDifferentials l))
    (z : ofScheme P) (hz : P.picardClass (Scheme.Hom.relativeDifferentials l) wi = (2 : ℤ) • z) :
    ∃ b : ofScheme Q, (2 : ℤ) • b = DelPezzo.CubicPicard.canonical (p ≫ l) hs := by
  let W := Scheme.Hom.relativeDifferentials l
  let A := (Scheme.Modules.pullback p).obj W
  let B := (Scheme.Modules.pullback q).obj W
  let r := p ≫ l
  letI wa : Stacks.Ample.IsInvertibleModule P W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry P.presheaf P.ringCatIsSheaf W).1 wi
  letI ai : Stacks.Ample.IsInvertibleModule Q A := isInvertible_pullbackObj p W
  letI bi : Stacks.Ample.IsInvertibleModule Q B := isInvertible_pullbackObj q W
  let aI := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry Q.presheaf Q.ringCatIsSheaf A).2 ai
  let bI := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry Q.presheaf Q.ringCatIsSheaf B).2 bi
  letI ar : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} A 1 :=
    AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible Q A
  letI br : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} B 1 :=
    AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible Q B
  let det : Stacks.SheafOfModules.schemeTensor Q A B ≅ DelPezzo.canonicalBundle r :=
    rankOneBiprodDet A B ≪≫ (Scheme.Modules.exteriorPowerFunctor Q 2).mapIso (sameSquareDifferentials l p q pb)
  let fp := schemePullbackClassHom p
  let fq := schemePullbackClassHom q
  have cA : fp (P.picardClass W wi) = Q.picardClass A aI :=
    DelPezzo.CubicPicard.pullbackClass_of_iso p W A wi aI (Iso.refl A)
  have cB : fq (P.picardClass W wi) = Q.picardClass B bI :=
    DelPezzo.CubicPicard.pullbackClass_of_iso q W B wi bI (Iso.refl B)
  let ti := Stacks.SheafOfModules.isInvertible_schemeTensor Q A B aI bI
  let ci := surfaceOrdinaryCanonical r hs
  have cdet : Q.picardClass A aI + Q.picardClass B bI = Q.picardClass (DelPezzo.canonicalBundle r) ci :=
    (Stacks.SheafOfModules.picardClass_schemeTensor Q A B aI bI).symm.trans
      ((Q.picardClass_eq_iff (Stacks.SheafOfModules.schemeTensor Q A B)
        (DelPezzo.canonicalBundle r) ti ci).2 ⟨det⟩)
  refine ⟨fp z + fq z,?_⟩
  calc
    (2 : ℤ) • (fp z + fq z) = (2 : ℤ) • fp z + (2 : ℤ) • fq z := smul_add _ _ _
    _ = fp ((2 : ℤ) • z) + fq ((2 : ℤ) • z) :=
      congrArg₂ (· + ·) (map_zsmul fp 2 z).symm (map_zsmul fq 2 z).symm
    _ = fp (P.picardClass W wi) + fq (P.picardClass W wi) := congrArg (fun a => fp a + fq a) hz.symm
    _ = Q.picardClass A aI + Q.picardClass B bI := congrArg₂ (· + ·) cA cB
    _ = Q.picardClass (DelPezzo.canonicalBundle r) ci := cdet
    _ = DelPezzo.CubicPicard.canonical r hs := rfl

private theorem projectiveLineDifferentialHalf (k : Type u) [Field k] :
    let P := AlgebraicGeometry.Proj (polyGrading k 1)
    let W := Scheme.Hom.relativeDifferentials (projToSpecCoeff k 1)
    ∃ (wi : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf W) (z : ofScheme P),
      P.picardClass W wi = (2 : ℤ) • z := by
  intro P W
  let T := twistingSheaf (polyGrading k 1) (-2)
  letI ti : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf T :=
    Stacks.PicardUFD.isInvertible_twistingSheaf k 1 (-2)
  let e : W ≅ T := (Scheme.Modules.exteriorPowerOneIsoSelf W).symm ≪≫
    Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k 1
  let wi := Stacks.SheafOfModules.isInvertible_of_iso P.presheaf P.ringCatIsSheaf e.symm
  let γ := Stacks.PicardUFD.twistPicardHom k 1
  refine ⟨wi,γ (-1), ((P.picardClass_eq_iff W T wi ti).2 ⟨e⟩).trans ?_⟩
  change γ (-2) = (2 : ℤ) • γ (-1)
  calc
    γ (-2) = γ ((2 : ℤ) • (-1 : ℤ)) := congrArg γ (by decide)
    _ = (2 : ℤ) • γ (-1) := map_zsmul γ 2 (-1)

/-- On the product of two *actual* polynomial projective lines the canonical
Picard class is twice an integral class, by the fibre-product differentials. -/
theorem splitQuadric_canonical_has_half (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    let l := projToSpecCoeff k 1
    let Q := pullback l l
    let r := pullback.fst l l ≫ l
    ∃ b : ofScheme Q, (2:ℤ) • b = DelPezzo.CubicPicard.canonical r (DelPezzo.projectiveLineProduct_surface k) := by
  let l := projToSpecCoeff k 1
  obtain ⟨wi,z,hz⟩ := projectiveLineDifferentialHalf k
  exact halfCanonical_of_square l (pullback.fst l l) (pullback.snd l l)
    (IsPullback.of_hasPullback l l) (DelPezzo.projectiveLineProduct_surface k) wi z hz

/-- The half of the canonical class transports over the original field
through any actual identification with the split quadric. -/
theorem has_half_canonical_of_split {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (hs : DelPezzo.IsSmoothProjectiveIntegralSurface s)
    (model : DelPezzo.IsSplitQuadricOver s) :
    ∃ b : ofScheme S, (2:ℤ) • b = DelPezzo.CubicPicard.canonical s hs := by
  obtain ⟨e,eqn⟩ := model
  let l := projToSpecCoeff k 1
  let r := pullback.fst l l ≫ l
  let hQ := DelPezzo.projectiveLineProduct_surface k
  obtain ⟨b,h⟩ := splitQuadric_canonical_has_half k
  let t := schemePullbackClassHom e.hom
  let wQ := surfaceOrdinaryCanonical r hQ
  let wS := surfaceOrdinaryCanonical s hs
  have comp : t ((pullback l l : Scheme.{u}).picardClass (DelPezzo.canonicalBundle r) wQ) =
      S.picardClass (DelPezzo.canonicalBundle s) wS :=
    DelPezzo.CubicPicard.pullbackClass_of_iso e.hom (DelPezzo.canonicalBundle r)
      (DelPezzo.canonicalBundle s) wQ wS (DelPezzo.canonicalBundle_isoPullback s r e eqn)
  refine ⟨t b,(map_zsmul t (2 : ℤ) b).symm.trans ((congrArg t h).trans ?_)⟩
  exact comp

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DelPezzo Stacks.Picard

universe u
namespace FanoThreefolds.PanelB.DegreeBound

/-- The degree used in the surface classification is the square of its intrinsic
canonical Picard class in the bilinear form. -/
theorem canonical_picard_form_of_square {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface s)
    {d : ℤ} (degree : CanonicalSquareIs s d) :
    CubicPicard.form s surf (CubicPicard.canonical s surf) (CubicPicard.canonical s surf) = d := by
  obtain ⟨prop, dim, line, h⟩ := degree
  letI := prop
  letI := line
  exact (surfacePicardForm_picardClass s dim (DelPezzo.canonicalBundle s)
    (DelPezzo.canonicalBundle s)).trans ((mori_selfIntersection_eq_surfacePair s dim _).symm.trans h)

private theorem zsmul_injective_of_detecting_degree {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (b : B →+ B →+ ℤ) (a : A) (pos : 0 < b (f a) (f a)) :
    Function.Injective (zmultiplesHom A a) := by
  intro m n h
  change m • a = n • a at h
  have e := congrArg ((b (f a)).comp f) h
  simp only [map_zsmul, AddMonoidHom.comp_apply, zsmul_eq_mul] at e
  exact mul_right_cancel₀ (ne_of_gt pos) e

/-- On the pointed generic pencil surface, the restriction of the ample generator
cannot generate its Picard group in geometric degree seven, eight or nine. The
point descends the unique geometric root in the plane and split-quadric cases. -/
theorem no_pointed_cyclic_model_in_degrees_seven_eight_nine
    (K L : Type u) [Field K] [PerfectField K] [Field L] [IsAlgClosed L] [CharZero L]
    [Algebra K L] [IsGalois K L] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K))
    [IsProper p] [GeometricallyIntegral p] (y : Spec (.of K) ⟶ Y) (py : y ≫ p = 𝟙 _)
    (surf : IsSmoothProjectiveIntegralSurface (pullback.snd p (specMapAlgebraMap K L)))
    (ample : IntrinsicAnticanonicalAmple (pullback.snd p (specMapAlgebraMap K L)))
    {d : ℤ} (degree : CanonicalSquareIs (pullback.snd p (specMapAlgebraMap K L)) d)
    (high : d = 7 ∨ d = 8 ∨ d = 9) (a : ofScheme Y)
    (pol : schemePullbackClassHom (pullback.fst p (specMapAlgebraMap K L)) a =
      -CubicPicard.canonical (pullback.snd p (specMapAlgebraMap K L)) surf)
    (gen : Function.Surjective (zmultiplesHom (ofScheme Y) a)) : False := by
  classical
  let r := pullback.snd p (specMapAlgebraMap K L)
  letI : IsProjectiveVariety L r := surf.1
  letI : MMP.Mori.IsVariety L r := surf.1.toIsVariety
  letI : Smooth r := surf.2.1
  letI : IsProper r := isProper_of_isProjectiveMorphism r surf.1.isProjective
  letI : IsLocallyNoetherian (pullback p (specMapAlgebraMap K L)) := LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal (pullback p (specMapAlgebraMap K L)) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field r)
  letI : CompactSpace (pullback p (specMapAlgebraMap K L) : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace r
  let f := schemePullbackClassHom (pullback.fst p (specMapAlgebraMap K L))
  let w := CubicPicard.canonical r surf
  let b := CubicPicard.form r surf
  have fa : f a = -w := pol
  have bb : b (f a) (f a) = d := by
    have same : b (-w) (-w) = b w w :=
      (congrArg (fun l : ofScheme (pullback p (specMapAlgebraMap K L)) →+ ℤ => l (-w)) (map_neg b w)).trans
        ((congrArg (fun z : ℤ => -z) (map_neg (b w) w)).trans (neg_neg _))
    exact (congrArg (fun z => b z z) fa).trans (same.trans (canonical_picard_form_of_square r surf degree))
  have pos : 0 < d := by rcases high with h | h | h <;> omega
  have iso : Function.Bijective (zmultiplesHom (ofScheme Y) a) :=
    ⟨zsmul_injective_of_detecting_degree f b a (by rwa [bb]), gen⟩
  rcases high with seven | eight | nine
  · exact HighDegree.unmarked_degree_seven_or_F1_has_noncyclic_picard K L p surf ample
      (Or.inl (seven ▸ degree)) a pol ⟨a,gen⟩
  · by_cases quad : IsSplitQuadricOver r
    · obtain ⟨z, hz⟩ := has_half_canonical_of_split r surf quad
      have eq : (2 : ℤ) • (-z) = f a := by rw [smul_neg, hz, fa]
      exact no_unique_geometric_root_of_picard_generator p y py a iso 2 (by decide) (-z)
        eq (fun t ht => splitQuadric_picard_zsmul_injective r quad 2 (by decide)
          (ht.trans eq.symm))
    · exact HighDegree.unmarked_degree_seven_or_F1_has_noncyclic_picard K L p surf ample
        (Or.inr ⟨eight ▸ degree, quad⟩) a pol ⟨a,gen⟩
  · have noQuad (quad : IsSplitQuadricOver r) : False := by
      have tr := canonicalSquareIs_unique r degree (classification_of_split_quadric r surf quad).2
      omega
    have nineSquare : CanonicalSquareIs r 9 := nine ▸ degree
    obtain ⟨e, _, can⟩ := surface_coordinates_of_degree r surf ample 0
      (by simpa only [Nat.cast_zero, sub_zero] using nineSquare) noQuad
    let z := e (1, 0)
    have eq : (3 : ℤ) • z = f a := by
      change (3 : ℤ) • e (1, 0) = f a
      rw [fa, show w = e (-3,fun _ => -1) from can.symm, ← map_zsmul, ← map_neg]
      exact congrArg e (Prod.ext (by decide) (Subsingleton.elim _ _))
    have cancel : Function.Injective (fun x : ofScheme (pullback p (specMapAlgebraMap K L)) => (3 : ℤ) • x) := by
      intro x t h
      apply e.symm.injective
      have et := congrArg e.symm h
      rw [map_zsmul, map_zsmul] at et
      apply Prod.ext _ (Subsingleton.elim _ _)
      apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
      have first : (3 : ℤ) • (e.symm x).1 = (3 : ℤ) • (e.symm t).1 :=
        congrArg Prod.fst et
      simpa only [Int.zsmul_eq_mul] using first
    exact no_unique_geometric_root_of_picard_generator p y py a iso 3 (by decide) z
      eq (fun t ht => cancel (ht.trans eq.symm))

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.Picard

universe u
namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.PanelB.recognitionFixedMonoidal

/-- A pencil of actual sections with one integral base curve excludes the three
highest surface degrees on the original primitively polarized threefold. -/
theorem primitive_degree_le_six {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k f] [Smooth f]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (amp : Scheme.Modules.IsAmple X H) (root : Nonempty (sheafDual (canonicalBundle f) ≅ H ⊗ H))
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H invH))) :
    selfIntersectionNumber k f (𝟙 X) 3 hd.le H ≤ 6 := by
  classical
  let d := selfIntersectionNumber k f (𝟙 X) 3 hd.le H
  have ceiling : d ≤ 9 := primitive_degree_le_nine f hd H amp root gen
  by_contra! high
  change 6 < d at high
  have possibilities : d = 7 ∨ d = 8 ∨ d = 9 := by omega
  letI : IsIntegral X := hX.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace X := (quasiCompact_iff_compactSpace f).1 inferInstance
  letI : IsNoetherian X := ⟨⟩
  obtain ⟨s,t,ns,nt,smoothD,integralD,dimD,_,_,_,_,integralBase,dimBase,_,_,σ,hσ⟩ :=
    primitive_smooth_reference_pencil_base f hd H amp root gen (by change 3 ≤ d; omega)
  letI : Smooth ((zeroScheme X H s).subschemeι ≫ f) := smoothD
  letI : IsIntegral (zeroScheme X H s).subscheme := integralD
  let C := zeroScheme X H s ⊔ zeroScheme X H t
  letI : IsIntegral C.subscheme := integralBase
  let P := AffineSpace (ULift.{u} Unit) (Spec (.of k))
  let K := P.functionField
  let L := AlgebraicClosure K
  let η := P.fromSpecStalk (genericPoint P)
  let z := (DelPezzo.affinePencilIncidence H s t).subschemeι ≫ AffineSpace.map (ULift.{u} Unit) f
  let Y := pullback z η
  let g := pullback.fst z η
  let q := pullback.snd z η
  let member := IsPullback.of_hasPullback z η
  obtain ⟨properY,smY,geomY,intY,dimY⟩ := markedPencil_generic_smooth_surface f H s t ns dimD g q member
  letI : IsProper q := properY
  letI : Smooth q := smY
  letI : GeometricallyIntegral q := geomY
  letI : IsIntegral Y := intY
  let a := schemePullbackClassHom (markedPencilToOriginal H s t g) (X.picardClass H invH)
  have cyclic : Function.Surjective (zmultiplesHom Y.picardGroup a) :=
    integral_base_pencil_picard f H s t nt amp gen.surjective C rfl dimBase g q member dimY
  obtain ⟨y,py⟩ := pencil_point_from_base f H s t C le_rfl σ hσ η g q member
  letI : Algebra k K := (Spec.preimage (η ≫ (P ↘ Spec (.of k)))).hom.toAlgebra
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : Normal K L := {
    toIsAlgebraic := AlgebraicClosure.isAlgebraic K
    splits' := fun x => (AlgebraicClosure.isAlgClosed K).splits
      ((minpoly K x).map (algebraMap K L)) }
  letI : IsGalois K L := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨surf,anti,deg,pol⟩ := markedPencil_geometric_generic_invariants f hd H amp root s t ns dimD L
  exact no_pointed_cyclic_model_in_degrees_seven_eight_nine K L q y py surf anti deg possibilities a pol cyclic

end FanoThreefolds.PanelB.DegreeBound
end

