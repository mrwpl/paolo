import FanoThreefolds.PanelEPointProjAtlasGlobalLocal

noncomputable section

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelE.PointCover
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas.ChartGluing

universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} {Y : Scheme.{v}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))

/-- The affine input used by the verified change of anticanonical sections. -/
structure Chart (U : X.Opens) (V : Y.Opens) where
  affineSource : IsAffineOpen U
  affineTarget : IsAffineOpen V
  finiteSource : (openCoeffHom s U).hom.FiniteType
  rings : openRingChange s t U V

def sectionEquiv {U : X.Opens} {V : Y.Opens} (c : Chart s t U V) :
    K ⊗[k] Sec s (sheafDual (canonicalBundle s)) U ≃ₗ[K] Sec t (sheafDual (canonicalBundle t)) V :=
  localChange s t c.affineSource c.affineTarget c.finiteSource c.rings

/-- The ring square for two given principal restrictions on these charts. -/
structure PrincipalSquare {U W : X.Opens} {V Z : Y.Opens} (i : W ≤ U) (j : Z ≤ V)
    (p : Chart s t U V) (q : Chart s t W Z) where
  sourceElement : Γ(X,U)
  targetElement : Γ(Y,V)
  sourceLocalization : @IsLocalization.Away _ _ sourceElement Γ(X,W) _
    (X.presheaf.map (homOfLE i).op).hom.toAlgebra
  targetLocalization : @IsLocalization.Away _ _ targetElement Γ(Y,Z) _
    (Y.presheaf.map (homOfLE j).op).hom.toAlgebra
  commutes (a : Γ(X,U)) : CoefficientChange.ringMap q.rings (X.presheaf.map (homOfLE i).op a) =
    Y.presheaf.map (homOfLE j).op (CoefficientChange.ringMap p.rings a)

theorem sectionEquiv_restrict {U W : X.Opens} {V Z : Y.Opens} {i : W ≤ U} {j : Z ≤ V}
    {p : Chart s t U V} {q : Chart s t W Z} (r : PrincipalSquare s t i j p q)
    (x : Sec s (sheafDual (canonicalBundle s)) U) :
    sectionEquiv s t q (1 ⊗ₜ[k] sectionsOverFieldRestrict k s (sheafDual (canonicalBundle s)) i x) =
      sectionsOverFieldRestrict K t (sheafDual (canonicalBundle t)) j (sectionEquiv s t p (1 ⊗ₜ[k] x)) :=
  localChange_restrict s t p.affineSource q.affineSource p.affineTarget q.affineTarget
    i j r.sourceElement r.targetElement r.sourceLocalization r.targetLocalization
    p.finiteSource q.finiteSource p.rings q.rings r.commutes x

/-- Assemble the two restriction proofs while the schemes and all their opens are variables. -/
def comparison {ι : Type w} (U : ι → X.Opens) (V : ι → Y.Opens)
    (piece : ∀ a, Chart s t (U a) (V a))
    (overlap : ∀ a b, Chart s t (U a ⊓ U b) (V a ⊓ V b))
    (left : ∀ a b, PrincipalSquare s t (inf_le_left : U a ⊓ U b ≤ U a)
      (inf_le_left : V a ⊓ V b ≤ V a) (piece a) (overlap a b))
    (right : ∀ a b, PrincipalSquare s t (inf_le_right : U a ⊓ U b ≤ U b)
      (inf_le_right : V a ⊓ V b ≤ V b) (piece b) (overlap a b)) :
    LocalComparison s t (sheafDual (canonicalBundle s)) (sheafDual (canonicalBundle t)) U V where
  piece a := sectionEquiv s t (piece a)
  overlap a b := sectionEquiv s t (overlap a b)
  left a b x := sectionEquiv_restrict s t (left a b) x
  right a b x := sectionEquiv_restrict s t (right a b) x

/-- Evaluate the chart map with a specified ring homomorphism equal to the underlying
coefficient map. The substitution takes place before any concrete Proj scheme is introduced. -/
theorem sectionEquiv_wedge {U : X.Opens} {V : Y.Opens} (p : Chart s t U V)
    (φ : Γ(X,U) →+* Γ(Y,V)) (hφ : CoefficientChange.ringMap p.rings = φ)
    (c : K) (x : Sec s (sheafDual (canonicalBundle s)) U) (a : Fin 3 → Γ(X,U)) :
    actualDualCoordinates t V p.affineTarget (sectionEquiv s t p (c ⊗ₜ[k] x))
      (exteriorPower.ιMulti Γ(Y,V) 3 fun i => CommRingCat.KaehlerDifferential.d (f := openCoeffHom t V) (φ (a i))) =
    openCoeffHom t V c * φ (actualDualCoordinates s U p.affineSource x (exteriorPower.ιMulti Γ(X,U) 3 fun i =>
      CommRingCat.KaehlerDifferential.d (f := openCoeffHom s U) (a i))) := by
  subst φ
  exact localChange_wedge s t p.affineSource p.affineTarget p.finiteSource p.rings c x a

end FanoThreefolds.PanelE.PointProjAtlas.ChartGluing
