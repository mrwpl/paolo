import FanoThreefolds.PanelEPointProjAtlasGlobalAlgebra
import FanoThreefolds.PanelEPointProjAtlasRestriction
import FanoThreefolds.PanelEPointCoverSections

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped TensorProduct
open Stacks.AlgebraicGeometry.AffineOpenDeRham
open FanoThreefolds.PanelE.PointCover (Sec)

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} {Y : Scheme.{v}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))

abbrev openRingChange (U : X.Opens) (V : Y.Opens) :=
  CoefficientChange.RingComparison (openCoeffHom s U).hom.toAlgebra (openCoeffHom t V).hom.toAlgebra

/-- The coordinate isomorphism on the actual field-vector space of sheaf sections. -/
def fieldDualChart (U : X.Opens) (hU : IsAffineOpen U) :
    letI := (openCoeffHom s U).hom.toAlgebra
    Sec s (sheafDual (canonicalBundle s)) U ≃ₗ[k] CoefficientChange.DualThree k Γ(X,U) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  let e := actualDualCoordinates s U hU
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro c x
  let v : Γ(sheafDual (canonicalBundle s),U) := x
  change e (algebraMap k Γ(X,U) c • v) = c • e v
  exact (e.map_smul (algebraMap k Γ(X,U) c) v).trans (algebraMap_smul Γ(X,U) c (e v))

private theorem fieldDualChart_apply (U : X.Opens) (hU : IsAffineOpen U)
    (x : Sec s (sheafDual (canonicalBundle s)) U) :
    letI := (openCoeffHom s U).hom.toAlgebra
    fieldDualChart s U hU x = actualDualCoordinates s U hU (show Γ(sheafDual (canonicalBundle s),U) from x) :=
  rfl

/-- Coefficient extension on an actual pair of affine opens. -/
def localChange {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (ft : (openCoeffHom s U).hom.FiniteType) (e : openRingChange s t U V) :
    K ⊗[k] Sec s (sheafDual (canonicalBundle s)) U ≃ₗ[K] Sec t (sheafDual (canonicalBundle t)) V := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := (openCoeffHom t V).hom.toAlgebra
  letI : Algebra.FiniteType k Γ(X,U) := ft
  exact ((fieldDualChart s U hU).baseChange k K _ _).trans
    ((CoefficientChange.onDualEquiv e).trans (fieldDualChart t V hV).symm)

theorem localChange_one {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (ft : (openCoeffHom s U).hom.FiniteType) (e : openRingChange s t U V)
    (x : Sec s (sheafDual (canonicalBundle s)) U) :
    letI := (openCoeffHom s U).hom.toAlgebra
    letI := (openCoeffHom t V).hom.toAlgebra
    fieldDualChart t V hV (localChange s t hU hV ft e (1 ⊗ₜ[k] x)) =
      CoefficientChange.onDual e (fieldDualChart s U hU x) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := (openCoeffHom t V).hom.toAlgebra
  letI : Algebra.FiniteType k Γ(X,U) := ft
  simp only [localChange,LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,
    LinearEquiv.apply_symm_apply]
  exact CoefficientChange.onDualEquiv_one e (fieldDualChart s U hU x)

set_option maxRecDepth 2048 in
theorem localChange_wedge {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (ft : (openCoeffHom s U).hom.FiniteType) (e : openRingChange s t U V)
    (c : K) (x : Sec s (sheafDual (canonicalBundle s)) U) (a : Fin 3 → Γ(X,U)) :
    actualDualCoordinates t V hV (localChange s t hU hV ft e (c ⊗ₜ[k] x))
      (exteriorPower.ιMulti Γ(Y,V) 3 fun i =>
        CommRingCat.KaehlerDifferential.d (f := openCoeffHom t V) (CoefficientChange.ringMap e (a i))) =
    openCoeffHom t V c * CoefficientChange.ringMap e
      (actualDualCoordinates s U hU x (exteriorPower.ιMulti Γ(X,U) 3 fun i =>
        CommRingCat.KaehlerDifferential.d (f := openCoeffHom s U) (a i))) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := (openCoeffHom t V).hom.toAlgebra
  let q := localChange s t hU hV ft e
  let E := fieldDualChart t V hV
  let l := fieldDualChart s U hU x
  let v := exteriorPower.ιMulti Γ(X,U) 3 fun i => KaehlerDifferential.D k Γ(X,U) (a i)
  let w := exteriorPower.ιMulti Γ(Y,V) 3 fun i => KaehlerDifferential.D K Γ(Y,V) (CoefficientChange.ringMap e (a i))
  have pure : E (q (c ⊗ₜ[k] x)) = c • CoefficientChange.onDual e l := by
    calc
      _ = E (q (c • (1 ⊗ₜ[k] x))) := congrArg (fun z => E (q z)) (tmul_eq_smul_one_tmul c x)
      _ = E (c • q (1 ⊗ₜ[k] x)) := congrArg (fun y => E y) (q.map_smul c _)
      _ = c • E (q (1 ⊗ₜ[k] x)) := E.map_smul c _
      _ = _ := congrArg (fun z : CoefficientChange.DualThree K Γ(Y,V) => c • z)
        (localChange_one s t hU hV ft e x)
  have low : l v = actualDualCoordinates s U hU x v := DFunLike.congr_fun (fieldDualChart_apply s U hU x) v
  let φ : Γ(X,U) →+* Γ(Y,V) := CoefficientChange.ringMap e
  let μ : Γ(Y,V) → Γ(Y,V) := fun r => (openCoeffHom t V).hom c * r
  have wedge : CoefficientChange.onDual e l w = φ (l v) := CoefficientChange.onDual_wedge e l a
  have coeff : φ (l v) = φ (actualDualCoordinates s U hU x v) :=
    congrArg (fun p : Γ(X,U) => φ p) low
  have result : μ (CoefficientChange.onDual e l w) = μ (φ (actualDualCoordinates s U hU x v)) :=
    congrArg μ (Eq.trans wedge coeff)
  calc
    _ = E (q (c ⊗ₜ[k] x)) w :=
      (DFunLike.congr_fun (fieldDualChart_apply t V hV (q (c ⊗ₜ[k] x))) w).symm
    _ = (c • CoefficientChange.onDual e l) w := DFunLike.congr_fun pure w
    _ = algebraMap K Γ(Y,V) c * CoefficientChange.onDual e l w := Algebra.smul_def c _
    _ = _ := result

set_option maxRecDepth 2048 in
private theorem fieldDualChart_restrict {U W : X.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (i : W ≤ U) (z : Γ(X,U))
    (loc : @IsLocalization.Away _ _ z Γ(X,W) _ (X.presheaf.map (homOfLE i).op).hom.toAlgebra)
    (x : Sec s (sheafDual (canonicalBundle s)) U) :
    letI := (openCoeffHom s U).hom.toAlgebra
    letI := (openCoeffHom s W).hom.toAlgebra
    fieldDualChart s W hW (sectionsOverFieldRestrict k s (sheafDual (canonicalBundle s)) i x) =
      principalDualExtension s i z loc (fieldDualChart s U hU x) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := (openCoeffHom s W).hom.toAlgebra
  let A := sheafDual (canonicalBundle s)
  let DU := Module.Dual Γ(X,U) (openThreeForms s U)
  let DW := Module.Dual Γ(X,W) (openThreeForms s W)
  let ext : DU → DW := principalDualExtension s i z loc
  let evalW : Γ(A,W) → DW := fun q => actualDualCoordinates s W hW q
  let res : Γ(A,U) → Γ(A,W) := fun q => A.presheaf.map (homOfLE i).op q
  let x₀ : Γ(A,U) := x
  let y : Sec s A W := sectionsOverFieldRestrict k s A i x
  let y₀ : Γ(A,W) := y
  let start : DW := fieldDualChart s W hW y
  let source : DU := actualDualCoordinates s U hU x₀
  let chart : DU := fieldDualChart s U hU x
  have start_eq : start = evalW y₀ := fieldDualChart_apply s W hW y
  have res_eq : y₀ = res x₀ := sectionsOverFieldRestrict_apply k s A i x
  have natural : evalW (res x₀) = ext source := actualDualCoordinates_restrict s hU hW i z loc x₀
  have chart_eq : source = chart := (fieldDualChart_apply s U hU x).symm
  exact (show start = ext chart from
    Eq.trans start_eq (Eq.trans (congrArg evalW res_eq) (Eq.trans natural (congrArg ext chart_eq))))

theorem localChange_restrict {U W : X.Opens} {V Z : Y.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (hV : IsAffineOpen V) (hZ : IsAffineOpen Z) (i : W ≤ U) (j : Z ≤ V)
    (z : Γ(X,U)) (z' : Γ(Y,V))
    (loc : @IsLocalization.Away _ _ z Γ(X,W) _ (X.presheaf.map (homOfLE i).op).hom.toAlgebra)
    (loc' : @IsLocalization.Away _ _ z' Γ(Y,Z) _ (Y.presheaf.map (homOfLE j).op).hom.toAlgebra)
    (ft : (openCoeffHom s U).hom.FiniteType) (fw : (openCoeffHom s W).hom.FiniteType)
    (e : openRingChange s t U V) (v : openRingChange s t W Z)
    (comm : ∀ a, CoefficientChange.ringMap v (X.presheaf.map (homOfLE i).op a) =
       Y.presheaf.map (homOfLE j).op (CoefficientChange.ringMap e a))
    (x : Sec s (sheafDual (canonicalBundle s)) U) :
    localChange s t hW hZ fw v (1 ⊗ₜ[k] sectionsOverFieldRestrict k s (sheafDual (canonicalBundle s)) i x) =
    sectionsOverFieldRestrict K t (sheafDual (canonicalBundle t)) j
      (localChange s t hU hV ft e (1 ⊗ₜ[k] x)) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := (openCoeffHom s W).hom.toAlgebra
  letI := (openCoeffHom t V).hom.toAlgebra
  letI := (openCoeffHom t Z).hom.toAlgebra
  letI := (X.presheaf.map (homOfLE i).op).hom.toAlgebra
  letI := (Y.presheaf.map (homOfLE j).op).hom.toAlgebra
  letI : IsScalarTower k Γ(X,U) Γ(X,W) := IsScalarTower.of_algebraMap_eq
    (fun c => (sectionsScalars_restrict k s i c).symm)
  letI : IsScalarTower K Γ(Y,V) Γ(Y,Z) := IsScalarTower.of_algebraMap_eq
    (fun c => (sectionsScalars_restrict K t j c).symm)
  letI : IsLocalization.Away z Γ(X,W) := loc
  letI : IsLocalization.Away z' Γ(Y,Z) := loc'
  letI : Algebra.FormallyEtale Γ(X,U) Γ(X,W) := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers z)
  letI : Algebra.FormallyEtale Γ(Y,V) Γ(Y,Z) := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers z')
  let p := fieldDualChart s U hU x
  let y := localChange s t hU hV ft e (1 ⊗ₜ[k] x)
  let x' := sectionsOverFieldRestrict k s (sheafDual (canonicalBundle s)) i x
  let y' := sectionsOverFieldRestrict K t (sheafDual (canonicalBundle t)) j y
  have lower : fieldDualChart s W hW x' = extendFunctional (etaleThreeForms k Γ(X,U) Γ(X,W)) p :=
    fieldDualChart_restrict s hU hW i z loc x
  have upper : fieldDualChart t Z hZ y' =
      extendFunctional (etaleThreeForms K Γ(Y,V) Γ(Y,Z)) (fieldDualChart t V hV y) :=
    fieldDualChart_restrict t hV hZ j z' loc' y
  have valY : fieldDualChart t V hV y = CoefficientChange.onDual e p := localChange_one s t hU hV ft e x
  apply (fieldDualChart t Z hZ).injective
  change fieldDualChart t Z hZ (localChange s t hW hZ fw v (1 ⊗ₜ[k] x')) = fieldDualChart t Z hZ y'
  rw [localChange_one,lower,upper,valY]
  exact CoefficientChange.restriction e v comm p

end FanoThreefolds.PanelE.PointProjAtlas
