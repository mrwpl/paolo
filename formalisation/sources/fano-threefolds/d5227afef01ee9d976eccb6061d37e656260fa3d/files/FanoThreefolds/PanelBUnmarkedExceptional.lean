import FanoThreefolds.PanelBRestartBoundLineDescent
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Open.OverField
import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
import Mathlib.Tactic.Ring
import DelPezzo.MinimalDelPezzoPicardPair
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.BaseFieldInvariance
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.SurfaceEulerCharacteristic
import DelPezzo.CubicLinesPicard
import FanoThreefolds.PanelBRestartBoundHexagon
import DelPezzo.CubicLinesPicardClasses
import DelPezzo.ExceptionalClass
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPrimeDivisor
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.AlgebraicClosureFibreOrbit

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Divisors

universe u

namespace FanoThreefolds.PanelB.DegreeBound

/-- The image of a cyclic group in an integral intersection lattice cannot
contain vectors of both positive and negative square. The squares here are
both computed in the target, including when the target is a geometric fibre. -/
theorem square_nonnegative_of_cyclic_image {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (b : B →+ B →+ ℤ) (g : A)
    (cyclic : Function.Surjective (zmultiplesHom A g)) (h x : A)
    (positive : 0 < b (f h) (f h)) : 0 ≤ b (f x) (f x) := by
  obtain ⟨n,hn⟩ := cyclic h
  obtain ⟨m,hm⟩ := cyclic x
  change n • g = h at hn
  change m • g = x at hm
  have scale (a : ℤ) : b (f (a • g)) (f (a • g)) = a^2 * b (f g) (f g) := by
    calc
      _ = b (a • f g) (a • f g) := by rw [map_zsmul f]
      _ = (a • b (f g)) (a • f g) := by rw [map_zsmul b]
      _ = a • (b (f g) (a • f g)) := rfl
      _ = a • (a • b (f g) (f g)) := congrArg (fun z : ℤ => a • z) (map_zsmul (b (f g)) a (f g))
      _ = _ := by rw [Int.zsmul_eq_mul,Int.zsmul_eq_mul,pow_two,mul_assoc]
  rw [← hn, scale] at positive
  rw [← hm, scale]
  have sign : 0 ≤ b (f g) (f g) := by
    by_contra! neg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg n) neg.le)) positive
  exact mul_nonneg (sq_nonneg m) sign

/-- A Galois-invariant reduced Cartier divisor over a perfect field descends
as a Cartier divisor, with its actual geometric Picard class. No rational
point on the original scheme is needed. -/
theorem invariant_cartier_class_in_image
    (k K : Type u) [Field k] [PerfectField k] [Field K] [Algebra k K] [IsGalois k K]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (J : (pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))).IdealSheafData)
    [IsReduced J.subscheme] [IsEffectiveCartierDivisor J]
    (stable : ∀ σ : K ≃ₐ[k] K, (galoisBaseChangeMap k K X s σ) ⁻¹' (J.support : Set _) =
      (J.support : Set _)) :
    ∃ x : Stacks.Picard.ofScheme X, Stacks.Picard.schemePullbackClassHom
      (pullback.fst s (Spec.map (CommRingCat.ofHom (algebraMap k K)))) x = picardClass J := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let q := pullback.fst s g
  letI : UniversallyOpen g := universallyOpen_of_field k g
  letI : Flat g := by dsimp [g]; infer_instance
  letI : Surjective g := by dsimp [g]; infer_instance
  letI : UniversallyOpen q := by dsimp [q]; infer_instance
  letI : Flat q := by dsimp [q]; infer_instance
  letI : Surjective q := by dsimp [q]; infer_instance
  obtain ⟨I, _, eqJ⟩ := invariant_reduced_ideal_descends k K s J stable
  have eqI : I.comap q = J := eqJ
  letI hIq : IsEffectiveCartierDivisor (I.comap q) := eqI.symm ▸ ‹IsEffectiveCartierDivisor J›
  letI : IsEffectiveCartierDivisor I :=
    isEffectiveCartierDivisor_of_flat_universallyOpen_pointwise I fun y =>
      ⟨_,q,inferInstance,inferInstance,q.surjective y,hIq⟩
  exact ⟨picardClass I, (schemePullbackClass_picardClass q I).trans (picardClass_congr eqI)⟩

/-- The unmarked obstruction on the actual geometric base change. An invariant
exceptional divisor of negative square rules out cyclic Picard group downstairs
as soon as a single downstairs polarization has positive geometric square. -/
theorem unmarked_exceptional_obstructs_cyclic_picard
    (k K : Type u) [Field k] [PerfectField k] [Field K] [Algebra k K] [IsGalois k K]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (J : (pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))).IdealSheafData)
    [IsReduced J.subscheme] [IsEffectiveCartierDivisor J]
    (stable : ∀ σ : K ≃ₐ[k] K, (galoisBaseChangeMap k K X s σ) ⁻¹' (J.support : Set _) =
      (J.support : Set _))
    (b : Stacks.Picard.ofScheme (pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))) →+
      Stacks.Picard.ofScheme (pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))) →+ ℤ)
    (H : Stacks.Picard.ofScheme X)
    (positive :
      let f := Stacks.Picard.schemePullbackClassHom
        (pullback.fst s (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      0 < b (f H) (f H))
    (negative : b (picardClass J) (picardClass J) < 0) :
    ¬ ∃ g : Stacks.Picard.ofScheme X, Function.Surjective (zmultiplesHom _ g) := by
  rintro ⟨g,cyclic⟩
  let f := Stacks.Picard.schemePullbackClassHom
    (pullback.fst s (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  obtain ⟨x,hx⟩ := invariant_cartier_class_in_image k K s J stable
  have nonneg := square_nonnegative_of_cyclic_image f b g cyclic H x positive
  exact (not_lt_of_ge (show 0 ≤ b (picardClass J) (picardClass J) by
    change f x = picardClass J at hx
    rwa [hx] at nonneg)) negative

end FanoThreefolds.PanelB.DegreeBound
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DelPezzo

universe u

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

/-- Reinterpreting the structure morphism through a field isomorphism leaves
the Euler characteristic of the *same* coherent sheaf unchanged. -/
theorem euler_over_isomorphic_fields (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsIso (specMapAlgebraMap k K)] {S : Scheme.{u}} (s : S ⟶ Spec (.of K)) [IsProper s]
    (F : S.Modules) [F.IsCoherent] :
    eulerCharacteristic k (s ≫ specMapAlgebraMap k K) F = eulerCharacteristic K s F := by
  let g := specMapAlgebraMap k K
  have pb : IsPullback (𝟙 S) s (s ≫ g) g := IsPullback.of_horiz_isIso ⟨by simp⟩
  letI := isCoherent_pullback_of_isPullback_specMapAlgebraMap k K (𝟙 S) s (s ≫ g) pb F
  exact (eulerCharacteristic_baseChange_field k K (𝟙 S) s (s ≫ g) pb F).trans
    (eulerCharacteristic_eq_of_iso K s ((Scheme.Modules.pullbackId S).app F))

/-- Thus the conventional integral surface intersection form on Picard
classes is insensitive to reparametrization of the coefficient field. -/
theorem picardForm_over_isomorphic_fields (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsIso (specMapAlgebraMap k K)] {S : Scheme.{u}} (s : S ⟶ Spec (.of K)) [IsProper s]
    (hd : topologicalKrullDim S ≤ (2 : ℕ)) (x y : Stacks.Picard.ofScheme S) :
    surfacePicardForm (s ≫ specMapAlgebraMap k K) hd x y = surfacePicardForm s hd x y := by
  rw [surfacePicardForm_apply,surfacePicardForm_apply]
  let F (i : Fin 2) : S.Modules := ![picardRep x,picardRep y] i
  letI : ∀ i, SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 (F i) :=
    invertible_pair (picardRep x) (picardRep y)
  change intersectionNumber k (s ≫ specMapAlgebraMap k K) (𝟙 S) 2 hd F =
    intersectionNumber K s (𝟙 S) 2 hd F
  rw [intersectionNumber_two_eq_eulerCharacteristic,intersectionNumber_two_eq_eulerCharacteristic]
  letI : (SheafOfModules.unit S.ringCatSheaf : S.Modules).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit K s
  have hunit := euler_over_isomorphic_fields k K s (SheafOfModules.unit S.ringCatSheaf : S.Modules)
  simp only [euler_over_isomorphic_fields k K s] <;>
    exact congrArg (fun n : ℤ => _ + n) hunit

/-- Pullback of divisor classes by a semilinear surface isomorphism is an
actual integral isometry, over the original coefficient-field isomorphism. -/
theorem picardForm_semilinear_pullback (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsIso (specMapAlgebraMap k K)] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (r : Y ⟶ Spec (.of K)) [IsProper r]
    [IsIntegral X] [IsIntegral Y] (e : Y ≅ X)
    (triangle : e.hom ≫ s = r ≫ specMapAlgebraMap k K)
    (dimX : topologicalKrullDim X = 2) (dimY : topologicalKrullDim Y = 2)
    (x y : Stacks.Picard.ofScheme X) :
    surfacePicardForm r dimY.le (Stacks.Picard.schemePullbackClassHom e.hom x)
        (Stacks.Picard.schemePullbackClassHom e.hom y) = surfacePicardForm s dimX.le x y := by
  exact (picardForm_over_isomorphic_fields k K r dimY.le _ _).symm.trans
    (surfacePicardForm_pullback s (r ≫ specMapAlgebraMap k K) e.hom triangle dimX dimY
      (degreeOver_eq_one_of_birational _ (MMP.Mori.isBirationalMorphism_of_isIso _)) x y)

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open CategoryTheory AlgebraicGeometry DelPezzo
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

/-- For every non-quadric del Pezzo surface of known degree the surface-library
class calculation gives an integral orthogonal plane basis of the specified size. -/
theorem surface_coordinates_of_degree {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) (n : ℕ) (hd : CanonicalSquareIs s (9-(n:ℤ)))
    (hQ : ¬ IsSplitQuadricOver s) : CubicPicard.HasCoordinates s hS n := by
  classical
  letI : IsProjectiveVariety k s := hS.1
  letI : MMP.Mori.IsVariety k s := hS.1.toIsVariety
  letI : Smooth s := hS.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  obtain ⟨T,model⟩ := classification_plane_model_of_not_split s hS ha hQ
  have card : T.card = n := by
    have eq := canonicalSquareIs_unique s hd (classification_of_plane_model s hS T model).2
    omega
  obtain ⟨_,_,points,e,baseTriangle⟩ := model
  let closed := OrdinaryCentres.closed_finset T points
  let r := blowUpToBase (OrdinaryCentres.finiteIdeal T closed) ≫ projToSpecCoeff k 2
  let surf := OrdinaryCentres.finiteBlowup_isSurface _ (polynomialPlane_isSmoothProjectiveIntegralSurface k) T closed points
  exact card ▸ CubicPicard.coordinates_of_iso s r hS surf e baseTriangle
    (CubicPicard.coordinates_plane_finite k T closed points)

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry DelPezzo CategoryTheory

universe u

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

/-- A negative exceptional class meeting each of the other exceptional classes.
The predicate is intrinsic to the intersection form and canonical class. -/
def CentralExceptional {P : Type*} (b : P → P → ℤ) (K x : P) : Prop :=
  b x x = -1 ∧ b K x = -1 ∧
    ∀ y, b y y = -1 → b K y = -1 → x ≠ y → b x y = 1

private theorem central_from_plane_chart {P I : Type*}
    (b : P → P → ℤ) (K : P) (g : P → PlaneClass) (ginj : Function.Injective g)
    (pair : ∀ x y, b x y = pairing (g x) (g y))
    (can : ∀ x, b K x = -pairing anti (g x))
    (idx : I → Fin 6) (idxinj : Function.Injective idx) (c : I → P)
    (classes : ∀ i, g (c i) = exceptional (idx i))
    (complete : ∀ x i, g x = exceptional i → ∃ j, i = idx j)
    (unique : ∃! i, ∀ j, i ≠ j → pairing (exceptional (idx i)) (exceptional (idx j)) = 1) :
    ∃! x : P, CentralExceptional b K x := by
  have roots (x : P) : b x x = -1 ∧ b K x = -1 ↔ ∃ i, x = c i := by
    rw [pair x x,can x]
    constructor
    · rintro ⟨square,negative⟩
      obtain ⟨v,hv⟩ := (classification _).mp ⟨square,by omega⟩
      obtain ⟨i,rfl⟩ := complete x v hv
      exact ⟨i,ginj (hv.trans (classes i).symm)⟩
    · rintro ⟨i,rfl⟩
      rw [classes]
      obtain ⟨sq,deg⟩ := numerical_data (idx i)
      exact ⟨sq,by omega⟩
  have cinj : Function.Injective c := fun _ _ eqc => idxinj (distinct_classes
    ((classes _).symm.trans ((congrArg g eqc).trans (classes _))))
  have cb (i j : I) : b (c i) (c j) = pairing (exceptional (idx i)) (exceptional (idx j)) := by
    rw [pair (c i) (c j),classes i,classes j]
  have graph (i : I) : CentralExceptional b K (c i) ↔
      ∀ j, i ≠ j → pairing (exceptional (idx i)) (exceptional (idx j)) = 1 := by
    constructor
    · intro hx j hne
      obtain ⟨sq,deg⟩ := (roots (c j)).2 ⟨j,rfl⟩
      exact (cb i j).symm.trans (hx.2.2 _ sq deg fun hh => hne (cinj hh))
    · intro adj
      obtain ⟨sq,deg⟩ := (roots (c i)).2 ⟨i,rfl⟩
      refine ⟨sq,deg,?_⟩
      intro y sy ky ne
      obtain ⟨j,rfl⟩ := (roots y).1 ⟨sy,ky⟩
      exact (cb i j).trans (adj j fun hh => ne (congrArg c hh))
  obtain ⟨i,hi,only⟩ := unique
  refine ⟨c i,(graph i).2 hi,?_⟩
  intro x hx
  obtain ⟨j,rfl⟩ := (roots x).1 ⟨hx.1,hx.2.1⟩
  exact congrArg c (only j ((graph j).1 hx))

private def padOne (v : ℤ × (Fin 1 → ℤ)) : PlaneClass := ⟨v.1,v.2 0,0,0⟩
private def padTwo (v : ℤ × (Fin 2 → ℤ)) : PlaneClass := ⟨v.1,v.2 0,v.2 1,0⟩
private def firstOne (v : PlaneClass) : ℤ × (Fin 1 → ℤ) := (v.degree,fun _ => v.m₀)
private def firstTwo (v : PlaneClass) : ℤ × (Fin 2 → ℤ) := (v.degree,![v.m₀,v.m₁])

/-- The geometric one- and two-point plane models have a uniquely determined
central exceptional class. This uses the integral Picard basis and includes
all numerical exceptional classes of the surface. -/
theorem central_exceptional_of_one_or_two_coordinates
    {k : Type u} [Field k] {S : Scheme.{u}} (s : S ⟶ Spec (.of k))
    (hS : IsSmoothProjectiveIntegralSurface s) (n : ℕ) (small : n = 1 ∨ n = 2)
    (basis : CubicPicard.HasCoordinates s hS n) :
    ∃! x : Stacks.Picard.ofScheme S,
      CentralExceptional (fun x y => CubicPicard.form s hS x y) (CubicPicard.canonical s hS) x := by
  classical
  obtain ⟨e,form,canon⟩ := basis
  cases small with
  | inl hn =>
    subst n
    have unpad (v : ℤ × (Fin 1 → ℤ)) : firstOne (padOne v) = v := by
      apply Prod.ext
      · rfl
      · funext i
        fin_cases i <;> rfl
    refine central_from_plane_chart _ _ (fun x => padOne (e.symm x))
      ((show Function.LeftInverse firstOne padOne from unpad).injective.comp e.symm.injective)
      ?_ ?_ (fun _ : Fin 1 => (0 : Fin 6)) (fun i j _ => Subsingleton.elim i j)
      (fun _ => e (firstOne (exceptional 0))) ?_ ?_ ?_
    · intro x y
      obtain ⟨v,rfl⟩ := e.surjective x
      obtain ⟨w,rfl⟩ := e.surjective y
      rw [form]
      simp [padOne,pairing,Fin.sum_univ_succ]
    · intro x
      obtain ⟨v,rfl⟩ := e.surjective x
      rw [← canon,form]
      simp [padOne,pairing,anti,Fin.sum_univ_succ] <;> ring
    · intro i
      simp only [AddEquiv.symm_apply_apply] <;> rfl
    · intro x i eqc
      have right : (exceptional i).m₁ = 0 ∧ (exceptional i).m₂ = 0 := by
        rw [← eqc]
        exact ⟨rfl,rfl⟩
      have eqzero := degreeEight_unique.unique right (show (exceptional 0).m₁ = 0 ∧
        (exceptional 0).m₂ = 0 by decide)
      exact ⟨0,eqzero⟩
    · exact ⟨0,(fun j ne => (ne (Subsingleton.elim _ j)).elim),fun j _ => Subsingleton.elim j 0⟩
  | inr hn =>
    subst n
    have unpad (v : ℤ × (Fin 2 → ℤ)) : firstTwo (padTwo v) = v := by
      apply Prod.ext
      · rfl
      · funext i
        fin_cases i <;> rfl
    refine central_from_plane_chart _ _ (fun x => padTwo (e.symm x))
      ((show Function.LeftInverse firstTwo padTwo from unpad).injective.comp e.symm.injective)
      ?_ ?_ degreeSeven (show Function.Injective degreeSeven by decide)
      (fun i => e (firstTwo (exceptional (degreeSeven i)))) ?_ ?_ ?_
    · intro x y
      obtain ⟨v,rfl⟩ := e.surjective x
      obtain ⟨w,rfl⟩ := e.surjective y
      rw [form]
      simp [padTwo,pairing,Fin.sum_univ_succ] <;> ring
    · intro x
      obtain ⟨v,rfl⟩ := e.surjective x
      rw [← canon,form]
      simp [padTwo,pairing,anti,Fin.sum_univ_succ] <;> ring
    · intro i
      fin_cases i <;> simp only [AddEquiv.symm_apply_apply] <;> rfl
    · intro x i hi
      exact (degreeSeven_classes i).mp ((congrArg PlaneClass.m₂ hi).symm)
    · exact degreeSeven_unique_central

/-- A canonical-form isometry fixes the unique central exceptional class. -/
theorem central_exceptional_fixed {P : Type*} (b : P → P → ℤ) (K x : P)
    (e : P ≃ P) (isometry : ∀ v w, b (e v) (e w) = b v w) (canonical : e K = K)
    (only : ∃! v, CentralExceptional b K v) (hx : CentralExceptional b K x) : e x = x := by
  apply only.unique _ hx
  refine ⟨(isometry x x).trans hx.1,?_,?_⟩
  · exact ((congrArg (fun z => b z (e x)) canonical.symm).trans (isometry K x)).trans hx.2.1
  · intro y sy ky hne
    obtain ⟨v,rfl⟩ := e.surjective y
    have sq : b v v = -1 := (isometry v v).symm.trans sy
    have deg : b K v = -1 := (isometry K v).symm.trans ((congrArg (fun z => b z (e v)) canonical).trans ky)
    exact (isometry x v).trans (hx.2.2 v sq deg fun h => hne (congrArg e h))

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DelPezzo Stacks.Divisors

universe u

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

set_option maxHeartbeats 800000

/-- The genuine exceptional representative of a numerically exceptional
class. Every scheme automorphism fixing the class fixes its support; the
automorphism need not commute with the structure morphism over the field. -/
theorem exceptional_ideal_of_fixed_class {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) (x : Stacks.Picard.ofScheme S)
    (sq : CubicPicard.form s hS x x = -1)
    (degree : CubicPicard.form s hS (CubicPicard.canonical s hS) x = -1) :
    ∃ (J : S.IdealSheafData) (hJ : IsEffectiveCartierDivisor J),
      IsIntegral J.subscheme ∧ @picardClass S J hJ = x ∧
      ∀ (a : S ⟶ S) [IsIso a], Stacks.Picard.schemePullbackClassHom a x = x →
        a ⁻¹' (J.support : Set _) = (J.support : Set _) := by
  classical
  letI : IsProjectiveVariety k s := hS.1
  letI : MMP.Mori.IsVariety k s := hS.1.toIsVariety
  letI : Smooth s := hS.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  let sm := (MMP.Mori.isSmoothScheme_iff s).2 hS.2.1
  let c (P : MMP.Mori.PrimeDivisor S) := surfaceDivisorClass s sm (Finsupp.single P 1)
  have cart (P : MMP.Mori.PrimeDivisor S) : IsEffectiveCartierDivisor P.idealSheaf :=
    MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme sm P
  have comparison (P : MMP.Mori.PrimeDivisor S) : @picardClass S P.idealSheaf (cart P) = c P := by
    letI := cart P
    let hD := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm (Finsupp.single P 1)
    obtain ⟨e⟩ := MMP.Threefold.Resolution.nonempty_divisorialSheaf_single_iso_invertibleSheaf' P
      (cart P) hD
    exact (Scheme.picardClass_eq_iff S _ _ _ _).2 ⟨e.symm⟩
  have crit := exceptionalClassStatement_proved k S s hS
    ((surface_anticanonical_iff_intrinsic s hS).2 ha) x
  obtain ⟨P,hP,minus⟩ := crit.1.mpr ⟨sq,degree⟩
  let J := P.idealSheaf
  letI hJ : IsEffectiveCartierDivisor J := cart P
  letI : IsIntegral J.subscheme := P.integral
  have classJ : picardClass J = x := (comparison P).trans hP
  refine ⟨J,hJ,inferInstance,classJ,?_⟩
  intro a haIso fixed
  let I := J.comap a
  letI hI : IsEffectiveCartierDivisor I := isPullbackDefined_of_flat a J hJ
  let e : I.subscheme ≅ J.subscheme := J.comapIso a ≪≫ asIso (pullback.snd a J.subschemeι)
  letI : IsIntegral I.subscheme := IsIntegral.of_isIso e.inv
  let Q := PrimeDivisor.ofEffectiveCartier I hI
  have classI : picardClass I = x := (schemePullbackClass_picardClass a J).symm.trans
    ((congrArg (Stacks.Picard.schemePullbackClassHom a) classJ).trans fixed)
  have eq : Q = P := crit.2 P Q hP minus ((comparison Q).symm.trans classI)
  have eqI : J.comap a = J := congrArg AlgebraicGeometry.PrimeDivisor.idealSheaf eq
  calc
    a ⁻¹' (J.support : Set S) = ((J.comap a).support : Set S) := by
      rw [Scheme.IdealSheafData.support_comap] <;> rfl
    _ = _ := congrArg (fun T : S.IdealSheafData => (T.support : Set S)) eqI

private theorem picardPullbackEquiv {X : Scheme.{u}} (a : X ⟶ X) [IsIso a] :
    Function.Bijective (Stacks.Picard.schemePullbackClassHom a) := by
  have left (x : Stacks.Picard.ofScheme X) :
      Stacks.Picard.schemePullbackClass (inv a) (Stacks.Picard.schemePullbackClass a x) = x := by
    rw [Stacks.Picard.schemePullbackClass_comp,IsIso.inv_hom_id,Stacks.Picard.schemePullbackClass_id]
  have right (x : Stacks.Picard.ofScheme X) :
      Stacks.Picard.schemePullbackClass a (Stacks.Picard.schemePullbackClass (inv a) x) = x := by
    rw [Stacks.Picard.schemePullbackClass_comp,IsIso.hom_inv_id,Stacks.Picard.schemePullbackClass_id]
  exact ⟨Function.LeftInverse.injective left,Function.RightInverse.surjective right⟩

/-- A surface over a perfect field whose geometric base change has the
anticanonically polarized one- or two-point plane lattice cannot have cyclic
Picard group. The polarization is the pullback of an actual class on the
original surface. Both intersections in the obstruction are computed over K. -/
theorem unmarked_one_two_plane_obstruction (k K : Type u)
    [Field k] [PerfectField k] [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K] [IsGalois k K]
    {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
    (hS : IsSmoothProjectiveIntegralSurface (pullback.snd s (specMapAlgebraMap k K)))
    (ha : IntrinsicAnticanonicalAmple (pullback.snd s (specMapAlgebraMap k K)))
    (n : ℕ) (small : n = 1 ∨ n = 2)
    (basis : CubicPicard.HasCoordinates (pullback.snd s (specMapAlgebraMap k K)) hS n)
    (H : Stacks.Picard.ofScheme Y) (polarization :
      Stacks.Picard.schemePullbackClassHom (pullback.fst s (specMapAlgebraMap k K)) H =
        -(CubicPicard.canonical (pullback.snd s (specMapAlgebraMap k K)) hS)) :
    ¬ ∃ g : Stacks.Picard.ofScheme Y, Function.Surjective (zmultiplesHom _ g) := by
  classical
  let S := pullback s (specMapAlgebraMap k K)
  let r : S ⟶ Spec (.of K) := pullback.snd s (specMapAlgebraMap k K)
  let q : S ⟶ Y := pullback.fst s (specMapAlgebraMap k K)
  let b := CubicPicard.form r hS
  let ω := CubicPicard.canonical r hS
  letI : IsProjectiveVariety K r := hS.1
  letI : MMP.Mori.IsVariety K r := hS.1.toIsVariety
  letI : IsIntegral S := hS.1.toIsVariety.toIsIntegral
  have only := central_exceptional_of_one_or_two_coordinates r hS n small basis
  let x := only.exists.choose
  have hx := only.exists.choose_spec
  obtain ⟨J,hJ,intJ,classJ,geom⟩ := exceptional_ideal_of_fixed_class r hS ha x hx.1 hx.2.1
  letI := hJ
  letI := intJ
  have positive : 0 < b (Stacks.Picard.schemePullbackClassHom q H)
      (Stacks.Picard.schemePullbackClassHom q H) := by
    change Stacks.Picard.schemePullbackClassHom q H = -ω at polarization
    have same : b (-ω) (-ω) = b ω ω :=
      (congrArg (fun l : Stacks.Picard.ofScheme S →+ ℤ => l (-ω)) (map_neg b ω)).trans
        ((congrArg (fun v : ℤ => -v) (map_neg (b ω) ω)).trans (neg_neg _))
    rw [polarization,same]
    obtain ⟨e,pair,can⟩ := basis
    change 0 < CubicPicard.form r hS (CubicPicard.canonical r hS) (CubicPicard.canonical r hS)
    rw [← can,pair]
    rcases small with h | h <;> subst n <;> norm_num [Fin.sum_univ_succ]
  refine unmarked_exceptional_obstructs_cyclic_picard k K s J ?stable b H positive ?negative
  case negative =>
    calc
      b (picardClass J) (picardClass J) = b x x := congrArg (fun v => b v v) classJ
      _ = -1 := hx.1
      _ < 0 := by decide
  case stable =>
    intro σ
    let a := galoisBaseChangeMap k K Y s σ
    letI : IsIso a := isIso_galoisBaseChangeMap k K Y s σ
    let e := Equiv.ofBijective (Stacks.Picard.schemePullbackClassHom a) (picardPullbackEquiv a)
    have comp : a ≫ q = q := galoisBaseChangeMap_fst k K Y s σ
    have fixedH : Stacks.Picard.schemePullbackClassHom a
        (Stacks.Picard.schemePullbackClassHom q H) = Stacks.Picard.schemePullbackClassHom q H := by
      exact (Stacks.Picard.schemePullbackClass_comp a q H).trans (congrArg (fun f =>
        Stacks.Picard.schemePullbackClass f H) comp)
    have fixes : e ω = ω := by
      change Stacks.Picard.schemePullbackClassHom q H = -ω at polarization
      rw [polarization,map_neg] at fixedH
      exact neg_injective fixedH
    have isometry (v w : Stacks.Picard.ofScheme S) : b (e v) (e w) = b v w := by
      have ht := galoisBaseChangeMap_snd k K Y s σ
      letI : Algebra K K := σ.toRingEquiv.toRingHom.toAlgebra
      letI : IsIso (specMapAlgebraMap K K) := by
        change IsIso (Spec.map σ.toRingEquiv.toCommRingCatIso.hom)
        infer_instance
      exact picardForm_semilinear_pullback K K r r (asIso a) ht hS.2.2 hS.2.2 v w
    exact geom a (central_exceptional_fixed (fun v w => b v w) ω x e isometry fixes only hx)

/-- The two unmarked geometric cases, with the plane coordinates supplied by
the proved surface classification. Degree eight here denotes its nonquadric case. -/
theorem unmarked_degree_seven_or_F1_has_noncyclic_picard
    (k K : Type u) [Field k] [PerfectField k] [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra k K] [IsGalois k K] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
    (hS : IsSmoothProjectiveIntegralSurface (pullback.snd s (specMapAlgebraMap k K)))
    (ha : IntrinsicAnticanonicalAmple (pullback.snd s (specMapAlgebraMap k K)))
    (degree : CanonicalSquareIs (pullback.snd s (specMapAlgebraMap k K)) 7 ∨
      (CanonicalSquareIs (pullback.snd s (specMapAlgebraMap k K)) 8 ∧
       ¬ IsSplitQuadricOver (pullback.snd s (specMapAlgebraMap k K))))
    (H : Stacks.Picard.ofScheme Y) (polarization :
      Stacks.Picard.schemePullbackClassHom (pullback.fst s (specMapAlgebraMap k K)) H =
        -(CubicPicard.canonical (pullback.snd s (specMapAlgebraMap k K)) hS)) :
    ¬ ∃ g : Stacks.Picard.ofScheme Y, Function.Surjective (zmultiplesHom _ g) := by
  let r := pullback.snd s (specMapAlgebraMap k K)
  letI : IsProjectiveVariety K r := hS.1
  letI : MMP.Mori.IsVariety K r := hS.1.toIsVariety
  letI : Smooth r := hS.2.1
  letI : IsProper r := isProper_of_isProjectiveMorphism r hS.1.isProjective
  letI : QuasiCompact r := hS.1.toIsVariety.toQuasiCompact
  letI : IsLocallyNoetherian (pullback s (specMapAlgebraMap k K)) :=
    LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal (pullback s (specMapAlgebraMap k K)) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field r)
  letI : CompactSpace (pullback s (specMapAlgebraMap k K) : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace r
  rcases degree with seven | ⟨eight,nonquadric⟩
  · have nonquadric : ¬ IsSplitQuadricOver r := by
      intro quadric
      have eq := canonicalSquareIs_unique r seven (classification_of_split_quadric r hS quadric).2
      omega
    exact unmarked_one_two_plane_obstruction k K s hS ha 2 (Or.inr rfl)
      (surface_coordinates_of_degree r hS ha 2 seven nonquadric) H polarization
  · exact unmarked_one_two_plane_obstruction k K s hS ha 1 (Or.inl rfl)
      (surface_coordinates_of_degree r hS ha 1 eight nonquadric) H polarization

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

