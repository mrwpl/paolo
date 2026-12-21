import FanoThreefolds.NativeGenusBoundVariation
import FanoThreefolds.NativeGenusBoundNormalSection
import FanoThreefolds.NativeGenusBoundPolarSheaf
import FanoThreefolds.NativeGenusBoundTangentCentre

/-! Localizing an infinitesimal point at the generic point of an
integral curve. The two transverse motions are independent there
because their determinant specializes to one. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Algebra

variable {A B R K : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing K]

private def infTransport (g : B →+* K) : Inf B →+* Inf K where
  toFun x := (g x.fst,g x.snd)
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero g
    · exact map_zero g
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one g
    · exact map_zero g
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add g a.fst b.fst
    · exact map_add g a.snd b.snd
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul g a.fst b.fst
    · exact inf_mul_map g a b

private theorem extend_jet (M : Submonoid A) [Algebra A R] [IsLocalization M R]
    (φ : A →+* Inf B) (g : B →+* K) (π : R →+* K)
    (base : ∀ a, g (φ a).fst = π (algebraMap A R a)) :
    ∃ D : R →+ K,
      (∀ x y, π y = 0 → D (x*y) = π x * D y) ∧
      ∀ x, D (algebraMap A R x) = g (φ x).snd := by
  let θ := (infTransport g).comp φ
  have unit (t : M) : IsUnit (θ t) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (g (φ t).fst)
    rw [base]
    exact (IsLocalization.map_units R t).map π
  let ψ : R →+* Inf K := IsLocalization.lift unit
  have formula (x : A) : ψ (algebraMap A R x) = θ x := IsLocalization.lift_eq unit x
  let pr := (TrivSqZeroExt.fstHom K K K).toRingHom
  have red : pr.comp ψ = π := by
    apply IsLocalization.ringHom_ext M
    ext x
    change pr (ψ (algebraMap A R x)) = π (algebraMap A R x)
    rw [formula]
    exact base x
  have reduction (x) : (ψ x).fst = π x := RingHom.congr_fun red x
  let D : R →+ K :=
    { toFun := fun x => (ψ x).snd
      map_zero' := by rw [map_zero,TrivSqZeroExt.snd_zero]
      map_add' := fun x y => by rw [map_add,TrivSqZeroExt.snd_add] }
  refine ⟨D,?_,fun x => congrArg TrivSqZeroExt.snd (formula x)⟩
  intro x y hy
  change (ψ (x*y)).snd = π x * (ψ y).snd
  rw [map_mul,inf_mul,reduction,reduction,hy,zero_mul,add_zero]

private theorem independent_after_specialization {k : Type u} [Field k]
    (w : Fin 2 → Fin 2 → B) (σ : B →+* k) (g : B →+* K) (inj : Function.Injective g)
    (eq : ∀ i j, σ (w i j) = if j = i then 1 else 0) :
    g (w 0 0) * g (w 1 1) ≠ g (w 1 0) * g (w 0 1) := by
  intro h
  rw [← map_mul,← map_mul] at h
  have bad := congrArg σ (inj h)
  simp [map_mul,eq] at bad

end Algebra

section Scheme
variable {Y T : Scheme.{u}} [IsIntegral T] (f : T ⟶ Y)
    (U : Y.Opens) (h : f (genericPoint T) ∈ U)

/-- A genuine infinitesimal point on a single affine chart determines
a normal functional on the stalk, with explicit values on that chart. -/
theorem germ_motion (aff : IsAffineOpen U)
    (φ : Γ(Y,U) →+* Inf (Γ(T,f ⁻¹ᵁ U))) (base : ∀ a, (φ a).fst = f.app U a) :
    ∃ D : GenericNormal f, ∀ a,
      D.δ (Y.presheaf.germ U (f (genericPoint T)) h a) =
        T.presheaf.germ (f ⁻¹ᵁ U) (genericPoint T) h (φ a).snd := by
  let η := genericPoint T
  let u : U := ⟨f η,h⟩
  let R : Type u := Y.presheaf.stalk (f η)
  let m := (aff.primeIdealOf u).asIdeal
  letI : m.IsPrime := (aff.primeIdealOf u).isPrime
  letI := Y.presheaf.algebra_section_stalk u
  letI : IsLocalization.AtPrime R m := aff.isLocalization_stalk u
  let g : Γ(T,f ⁻¹ᵁ U) →+* T.functionField := (T.presheaf.germ (f ⁻¹ᵁ U) η h).hom
  let π : R →+* T.functionField := (f.stalkMap η).hom
  have square (a : Γ(Y,U)) : g (φ a).fst = π (algebraMap Γ(Y,U) R a) := by
    rw [base]
    exact (f.germ_stalkMap_apply U η h a).symm
  obtain ⟨δ,linear,eval⟩ := extend_jet m.primeCompl φ g π square
  exact ⟨⟨δ,linear⟩,eval⟩

open GenericNormal

theorem independent_at_mark {k : Type u} [Field k]
    (σ : Γ(T,f ⁻¹ᵁ U) →+* k) (w : Fin 2 → Γ(Y,U)) (van : ∀ i, f.app U (w i) = 0)
    (D : Fin 2 → GenericNormal f) (reg : ∀ i, (D i).Regular)
    (v : Fin 2 → Fin 2 → Γ(T,f ⁻¹ᵁ U))
    (vals : ∀ i j, (D i).δ (Y.presheaf.germ U (f (genericPoint T)) h (w j)) =
        T.presheaf.germ (f ⁻¹ᵁ U) (genericPoint T) h (v i j))
    (transverse : ∀ i j, σ (v i j) = if j = i then 1 else 0)
    [IsClosedImmersion f] :
    IndependentPair (bundle f) ((D 0).normalMap (reg 0)) ((D 1).normalMap (reg 1)) := by
  apply independent_of_equations (D 0) (D 1) (reg 0) (reg 1) U h (w 0) (w 1) (van 0) (van 1)
  dsimp only
  rw [vals,vals,vals,vals]
  exact independent_after_specialization v σ
    (T.presheaf.germ (f ⁻¹ᵁ U) (genericPoint T) h).hom
    (germ_injective_of_isIntegral T _ (show genericPoint T ∈ f ⁻¹ᵁ U from h)) transverse

end Scheme

section Transition

open MvPolynomial GenericLine
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelE.PointProjAtlas

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {k : Type u} [Field k] {Y T : Scheme.{u}} {n : ℕ}
  (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
  (a b : Fin (n+1))

private theorem overlap_linear (L : One k n) :
    leftRes j a b (normalized j a L.val) =
      leftRes j a b (coordRatio j a b) * rightRes j a b (normalized j b L.val) := by
  letI := chartAlgebra j a
  letI := chartAlgebra j b
  letI := overlapAlgebra j a b
  let l := leftAlgebraMap j a b
  let r := rightAlgebraMap j a b
  let c := l (coordRatio j a b)
  have eq : (fun i => l (coordRatio j a i)) = (fun i => c * r (coordRatio j b i)) := by
    funext i
    exact (ratio_transition j a b i).symm.trans (mul_comm _ _)
  change l (normalized j a L.val) = c * r (normalized j b L.val)
  rw [← evaluate_ratios,← evaluate_ratios,comp_aeval_apply,comp_aeval_apply,eq]
  exact (Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
    (algebraMap k (overlap j a b)) (fun i => r (coordRatio j b i)) c L.property).trans
      (congrArg (· * aeval (fun i => r (coordRatio j b i)) L.val) (pow_one c))

private theorem transition_unit (y : Y) (ha : y ∈ subschemeChart j a)
    (hb : y ∈ subschemeChart j b) :
    ∃ u : Y.presheaf.stalk y, IsUnit u ∧ ∀ L : One k n,
      Y.presheaf.germ (subschemeChart j a) y ha (normalized j a L.val) =
        u * Y.presheaf.germ (subschemeChart j b) y hb (normalized j b L.val) := by
  let h : y ∈ intersectChart j a b := ⟨ha,hb⟩
  let g := (Y.presheaf.germ (intersectChart j a b) y h).hom
  refine ⟨_,(ratio_isUnit j a b).map g,fun L => ?_⟩
  have left (v : chart j a) : g (leftRes j a b v) = Y.presheaf.germ (subschemeChart j a) y ha v :=
    Y.presheaf.germ_res_apply (homOfLE (inf_le_left :
      intersectChart j a b ≤ subschemeChart j a)) y h v
  have right (v : chart j b) : g (rightRes j a b v) = Y.presheaf.germ (subschemeChart j b) y hb v :=
    Y.presheaf.germ_res_apply (homOfLE (inf_le_right :
      intersectChart j a b ≤ subschemeChart j b)) y h v
  have eq := congrArg g (overlap_linear j a b L)
  rw [left,map_mul,right] at eq
  exact eq

variable [IsIntegral T] (f : T ⟶ Y) [IsClosedImmersion f] {m : ℕ}

theorem generator_zero (L : Fin m → One k n) (ker : f.ker = hyperplaneSystem j L) (i : Fin m) :
    f.app (subschemeChart j a) (normalized j a (L i).val) = 0 := by
  apply f.ideal_ker_le (affineChart j a)
  rw [ker,hyperplaneSystem_chart]
  exact Ideal.subset_span (Set.mem_range_self i)

/-- Equations and their infinitesimal variations are both linear, so
they transform by the same unit when the projective pivot changes. -/
theorem normal_regular (L V : Fin m → One k n) (ker : f.ker = hyperplaneSystem j L)
    (D : GenericNormal f) (h : f (genericPoint T) ∈ subschemeChart j a)
    (eq : ∀ i, D.δ (Y.presheaf.germ (subschemeChart j a) (f (genericPoint T)) h
        (normalized j a (L i).val)) =
      T.presheaf.germ (f ⁻¹ᵁ subschemeChart j a) (genericPoint T) h
        (f.app (subschemeChart j a) (normalized j a (V i).val))) : D.Regular := by
  intro x
  have cov : f x ∈ ⨆ t, subschemeChart j t := by rw [iSup_subschemeChart_eq_top]; trivial
  obtain ⟨t,ht⟩ := Opens.mem_iSup.mp cov
  let U := subschemeChart j t
  refine D.of_generators x (affineChart j t) ht (fun i => normalized j t (L i).val)
    (by rw [ker,hyperplaneSystem_chart]) (fun i => f.app U (normalized j t (V i).val)) ?_
  intro i hit
  let η := genericPoint T
  let π := (f.stalkMap η).hom
  let g := (Y.presheaf.germ U (f η) hit).hom
  obtain ⟨u,unit,e⟩ := transition_unit j a t (f η) h hit
  have zero : π (g (normalized j t (L i).val)) = 0 := by
    exact (f.germ_stalkMap_apply U η hit _).trans
      ((congrArg (T.presheaf.germ (f ⁻¹ᵁ U) η hit).hom (generator_zero j t f L ker i)).trans
        (map_zero _))
  have original := eq i
  rw [← Scheme.Hom.germ_stalkMap_apply,e (L i),e (V i)] at original
  change D.δ (u * g (normalized j t (L i).val)) = π (u * g (normalized j t (V i).val)) at original
  rw [D.linear _ _ zero,map_mul π] at original
  have val : D.δ (g (normalized j t (L i).val)) = π (g (normalized j t (V i).val)) :=
    (unit.map π).mul_left_cancel original
  exact val.trans (f.germ_stalkMap_apply U η hit _)

end Transition
end
end FanoThreefolds.PanelE.GenusBound.Conic
