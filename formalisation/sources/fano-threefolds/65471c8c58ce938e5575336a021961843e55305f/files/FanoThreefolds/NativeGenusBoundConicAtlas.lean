import FanoThreefolds.NativeGenusBoundGenericPoint
import FanoThreefolds.NativeGenusBoundRationalJacobian

/-! One rational Jacobian coefficient for all charts of the
anticanonical embedding, with a fixed trivialization at the first mark. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelE.GenusNine.Adjacent (pulledTwist twistBasis twist_transition ratioUnit ratioUnit_val)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (frameScale frameValue)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericConic
open GenericLine LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}
  (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (a : Fin (n+1))
  {K L : Type v} [Field K] [Field L] [Algebra k L]

/-- The common first frame does not depend on the choice of second chart. -/
private theorem anchored_frames (N : Y.Modules) (e : pulledTwist j 1 ≅ N) :
    let U := subschemeChart j a
    ∃ f : Γ(N,U), (Function.Bijective fun c : Γ(Y,U) => c • f) ∧ ∀ b : Fin (n+1),
      let V := subschemeChart j b
      let W := intersectChart j a b
      ∃ (g : Γ(N,V)) (h : Γ(N,W)),
        (Function.Bijective fun c : Γ(Y,V) => c • g) ∧
        (Function.Bijective fun c : Γ(Y,W) => c • h) ∧
        N.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op f = h ∧
        N.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op g =
          leftRes j a b (coordRatio j a b) • h := by
  intro U
  let T := pulledTwist j 1
  let f := frameValue T U (twistBasis j 1 a)
  refine ⟨e.hom.app U f,doubleSolid_frame_iso e U f (frameScale T U (twistBasis j 1 a)),?_⟩
  intro b V W
  let l : W ≤ U := inf_le_left
  let r : W ≤ V := inf_le_right
  let g := frameValue T V (twistBasis j 1 b)
  let h := T.presheaf.map (homOfLE l).op f
  let q := T.presheaf.map (homOfLE r).op g
  have eq : h = ((ratioUnit j a b)^ (1 : ℤ)).val • q := twist_transition j a b 1
  rw [zpow_one,ratioUnit_val] at eq
  have inverse : leftRes j a b (coordRatio j a b) * rightRes j a b (coordRatio j b a) = 1 :=
    (mul_comm _ _).trans ((ratio_transition j a b a).trans
      ((congrArg (leftRes j a b) (normalized_self j a)).trans (map_one _)))
  have other : q = leftRes j a b (coordRatio j a b) • h := by
    rw [eq,← mul_smul,inverse,one_smul]
  refine ⟨e.hom.app V g,e.hom.app W h,
    doubleSolid_frame_iso e V g (frameScale T V (twistBasis j 1 b)),
    doubleSolid_frame_iso e W h ((twistBasis j 1 a).property W l),
    (PresheafOfModules.naturality_apply e.hom.val (homOfLE l).op f).symm,?_⟩
  exact (PresheafOfModules.naturality_apply e.hom.val (homOfLE r).op g).symm.trans
    ((congrArg (e.hom.app W) other).trans (e.hom.app_smul _ h))

private theorem frame_scale {R M P : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (e : M ≃ₗ[R] Module.Dual R P)
    {m z : M} {c : R} (eq : m = c • z) (w : P) : c * e z w = e m w := by
  rw [eq,map_smul,LinearMap.smul_apply,smul_eq_mul]

variable [IsClosedImmersion j]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem anchored_coordinates
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (e : pulledTwist j 1 ≅ sheafDual (canonicalBundle s)) :
    let U := subschemeChart j a
    letI : Algebra k Γ(Y,U) := (openCoeffHom s U).hom.toAlgebra
    ∃ F : Module.Dual Γ(Y,U) (threeForms k Γ(Y,U)), Function.Bijective F ∧ ∀ b : Fin (n+1),
      let V := subschemeChart j b
      let W := intersectChart j a b
      letI : Algebra k Γ(Y,V) := (openCoeffHom s V).hom.toAlgebra
      letI : Algebra k Γ(Y,W) := (openCoeffHom s W).hom.toAlgebra
      ∃ (G : Module.Dual Γ(Y,V) (threeForms k Γ(Y,V)))
        (H : Module.Dual Γ(Y,W) (threeForms k Γ(Y,W))),
        Function.Bijective G ∧ Function.Bijective H ∧
        (∀ x : Fin 3 → Γ(Y,U),
          H (differentials k (leftRes j a b ∘ x)) = leftRes j a b (F (differentials k x))) ∧
        (∀ y : Fin 3 → Γ(Y,V), leftRes j a b (coordRatio j a b) *
          H (differentials k (rightRes j a b ∘ y)) = rightRes j a b (G (differentials k y))) := by
  intro U
  letI : Algebra k Γ(Y,U) := (openCoeffHom s U).hom.toAlgebra
  have hu : IsAffineOpen U := isAffineOpen_subschemeChart j a
  let N := sheafDual (canonicalBundle s)
  obtain ⟨f,hf,rest⟩ := anchored_frames j a N e
  refine ⟨actualDualCoordinates s U hu f,volume_frame s dim U hu f hf,?_⟩
  intro b V W
  letI : Algebra k Γ(Y,V) := (openCoeffHom s V).hom.toAlgebra
  letI : Algebra k Γ(Y,W) := (openCoeffHom s W).hom.toAlgebra
  have hv : IsAffineOpen V := isAffineOpen_subschemeChart j b
  have hw : IsAffineOpen W := projective_overlap_affine j a b
  obtain ⟨g,h,hg,hh,l,r⟩ := rest b
  refine ⟨actualDualCoordinates s V hv g,actualDualCoordinates s W hw h,
    volume_frame s dim V hv g hg,volume_frame s dim W hw h hh,?_,?_⟩
  · intro x
    exact (congrArg (fun m : Γ(N,W) =>
      actualDualCoordinates s W hw m (differentials k (leftRes j a b ∘ x))) l.symm).trans
        (actualDualCoordinates_restrict_d s hu hw inf_le_left f x)
  · intro y
    exact (frame_scale (actualDualCoordinates s W hw) r
      (differentials k (rightRes j a b ∘ y))).trans
        (actualDualCoordinates_restrict_d s hv hw inf_le_right g y)

theorem chart_specialization [Algebra k K] [Algebra K L] [IsScalarTower k K L]
    (T : L) (tr : Transcendental K T) (t : K) :
    letI := chartAlgebra j a
    ∀ τ : chart j a →ₐ[k] L, (∀ i, ∃ c, Value T t (τ (coordRatio j a i)) c) →
      ∃ ψ : chart j a →ₐ[k] K, ∀ r, Value T t (τ r) (ψ r) := by
  letI := chartAlgebra j a
  intro τ coords
  have scalar (c : k) : Value T t (τ (algebraMap k (chart j a) c)) (algebraMap k K c) := by
    rw [τ.commutes,IsScalarTower.algebraMap_apply k K L]
    exact Value.const T t _
  have all (r : chart j a) : ∃ c, Value T t (τ r) c := by
    obtain ⟨f,rfl⟩ := normalized_surjective j a r
    induction f using MvPolynomial.induction_on with
    | C c => rw [normalized_C]; exact ⟨_,scalar c⟩
    | add p q hp hq =>
      obtain ⟨x,hx⟩ := hp
      obtain ⟨y,hy⟩ := hq
      rw [map_add,map_add]
      exact ⟨_,hx.add hy⟩
    | mul_X p i hp =>
      obtain ⟨x,hx⟩ := hp
      obtain ⟨y,hy⟩ := coords i
      rw [map_mul,map_mul,normalized_X]
      exact ⟨_,hx.mul hy⟩
  choose ψ val using all
  refine ⟨{ toFun := ψ
            map_one' := (val 1).unique (by rw [map_one]; exact Value.one _ _) tr
            map_zero' := (val 0).unique (by rw [map_zero]; exact Value.zero _ _) tr
            map_mul' := fun x y => (val (x*y)).unique (by rw [map_mul]; exact (val x).mul (val y)) tr
            map_add' := fun x y => (val (x+y)).unique (by rw [map_add]; exact (val x).add (val y)) tr
            commutes' := fun c => (val _).unique (scalar c) tr },val⟩

private theorem chart_change (b : Fin (n+1)) (X : Fin (n+1) → L) (ha : X a ≠ 0) (hb : X b ≠ 0) :
    letI := chartAlgebra j a
    letI := overlapAlgebra j a b
    ∀ τ : chart j a →ₐ[k] L, (∀ i, τ (coordRatio j a i) = X i / X a) →
      ∃ χ : overlap j a b →ₐ[k] L, (∀ r, χ (leftRes j a b r) = τ r) ∧
        ∀ i, χ (rightRes j a b (coordRatio j b i)) = X i / X b := by
  letI := chartAlgebra j a
  letI := overlapAlgebra j a b
  intro τ vals
  let l := leftRes j a b
  letI : Algebra (chart j a) (overlap j a b) := l.toAlgebra
  letI : IsLocalization.Away (coordRatio j a b) (overlap j a b) := (overlap_localizations j a b).1
  have unit : IsUnit (τ.toRingHom (coordRatio j a b)) :=
    isUnit_iff_ne_zero.mpr (show τ (coordRatio j a b) ≠ 0 by rw [vals]; exact div_ne_zero hb ha)
  let ν : overlap j a b →+* L := IsLocalization.Away.lift (coordRatio j a b) (g := τ.toRingHom) unit
  have lc : ν.comp l = τ.toRingHom := IsLocalization.Away.lift_comp (coordRatio j a b) unit
  have eq (r) : ν (leftRes j a b r) = τ r := RingHom.congr_fun lc r
  let χ : overlap j a b →ₐ[k] L := {
    ν with
    commutes' := fun c => (congrArg ν ((leftAlgebraMap j a b).commutes c)).symm.trans
      ((eq _).trans (τ.commutes c)) }
  refine ⟨χ,eq,fun i => ?_⟩
  have h := congrArg ν (ratio_transition j a b i)
  rw [map_mul,eq,eq,vals,vals] at h
  apply mul_right_cancel₀ (div_ne_zero hb ha)
  change ν (rightRes j a b (coordRatio j b i)) * (X b / X a) = _
  rw [h]
  field_simp

private theorem transfer {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra k A] [Algebra k B] [Algebra k R]
    (τ : A →ₐ[k] L) (χ : R →ₐ[k] L) (l : A →ₐ[k] R) (r : B →ₐ[k] R)
    (first : ∀ x, χ (l x) = τ x) (t : A)
    (δ : Fin 3 → Derivation k L L)
    (F : Module.Dual A (threeForms k A)) (G : Module.Dual B (threeForms k B))
    (H : Module.Dual R (threeForms k R)) (hf : Function.Bijective F)
    (hg : Function.Bijective G) (hh : Function.Bijective H)
    (lc : ∀ x : Fin 3 → A, H (differentials k (l ∘ x)) = l (F (differentials k x)))
    (rc : ∀ y : Fin 3 → B, l t * H (differentials k (r ∘ y)) = r (G (differentials k y)))
    (p : L) (hp : Coefficient δ τ F p) :
    ∃ v, Coefficient δ (χ.comp r) G v ∧ p = τ t * v := by
  obtain ⟨u,hu⟩ := jacobian_multiple χ δ H hh
  obtain ⟨v,hv⟩ := jacobian_multiple (χ.comp r) δ G hg
  have eq : p = u := by
    apply cancel_coefficients τ F hf.2
    intro x
    have comp : τ ∘ x = χ ∘ (l ∘ x) := funext fun i => (first _).symm
    rw [← hp x,comp,hu,lc,first]
  refine ⟨v,hv,?_⟩
  rw [eq]
  apply cancel_coefficients (χ.comp r) G hg.2
  intro y
  have cmp : χ (r (G (differentials k y))) = τ t * χ (H (differentials k (r ∘ y))) := by
    rw [← rc,map_mul,first]
  have jac : χ (H (differentials k (r ∘ y))) * u = χ (r (G (differentials k y))) * v :=
    (hu (r ∘ y)).symm.trans (hv y)
  change χ (r (G (differentials k y))) * u = χ (r (G (differentials k y))) * (τ t * v)
  calc
    _ = τ t * (χ (H (differentials k (r ∘ y))) * u) := by rw [cmp,mul_assoc]
    _ = _ := by rw [jac]; ring

/-- The product of a homogeneous coordinate and the scalar of the
local volume frame is the same rational function in every chart. -/
def HasCoefficient (X : Fin (n+1) → L) (δ : Fin 3 → Derivation k L L) (P : L) : Prop :=
  ∀ b : Fin (n+1), X b ≠ 0 →
    letI := chartAlgebra j b
    ∃ (ψ : chart j b →ₐ[k] L) (G : Module.Dual (chart j b) (threeForms k (chart j b))) (v : L),
      (∀ i, ψ (coordRatio j b i) = X i / X b) ∧ Function.Bijective G ∧
      Coefficient δ ψ G v ∧ P = X b * v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 550000 in
theorem coefficient_atlas (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (comp : CompletePolarization s j)
    (X : Fin (n+1) → L) (ha : X a ≠ 0) (δ : Fin 3 → Derivation k L L) :
    letI := chartAlgebra j a
    ∀ τ : chart j a →ₐ[k] L, (∀ i, τ (coordRatio j a i) = X i / X a) →
      ∃ (F : Module.Dual (chart j a) (threeForms k (chart j a))) (p : L),
        Coefficient δ τ F p ∧ HasCoefficient j X δ (X a * p) := by
  have eq := comp.1
  subst s
  letI := chartAlgebra j a
  intro τ values
  obtain ⟨e⟩ := comp.2.1
  obtain ⟨F,hf,other⟩ := anchored_coordinates j a (j ≫ projToSpecCoeff k n) dim e
  obtain ⟨p,hp⟩ := jacobian_multiple τ δ F hf
  refine ⟨F,p,hp,?_⟩
  intro b hb
  letI := chartAlgebra j b
  letI := overlapAlgebra j a b
  obtain ⟨χ,first,last⟩ := chart_change j a b X ha hb τ values
  obtain ⟨G,H,hg,hh,l,r⟩ := other b
  obtain ⟨v,hv,rel⟩ := transfer τ χ (leftAlgebraMap j a b) (rightAlgebraMap j a b)
    first (coordRatio j a b) δ F G H hf hg hh l r p hp
  refine ⟨χ.comp (rightAlgebraMap j a b),G,v,last,hg,hv,?_⟩
  rw [rel,values]
  field_simp

end
end FanoThreefolds.PanelE.GenusBound.GenericConic
