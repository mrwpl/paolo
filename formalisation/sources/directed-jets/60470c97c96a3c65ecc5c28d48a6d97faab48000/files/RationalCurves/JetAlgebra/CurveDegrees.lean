import RationalCurves.JetAlgebra.FullConeSequence
import RationalCurves.DegreeTensor
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.VectorBundleDegree
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.VectorBundleDegreeEqLineBundleDegreeDet

/-! Degrees of the actual full cone bundle and its jet weight sheaves.
All degrees use the existing rational-section/Cartier-divisor degree;
the vector-bundle degree is compared by its proved degree specification.
No Euler-characteristic fallback outside its geometric domain is used.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

theorem fullJetDimension_eq : fullJetDimension X = X.toVariety.dim := by
  let x := genericPoint X.toScheme
  calc
    _ = rankAtStalk (Tangent.fields (Cone.overField K X.toScheme)) x :=
      ((full_tangent_rank X).stalk x).symm
    _ = rankAtStalk (dual (Omega (Cone.overField K X.toScheme))) x :=
      rankAtStalk_of_iso (dualSheafIsoOld _) x
    _ = _ := tangentBundle_toModules_rankAtStalk_eq X x

variable (C : SmoothProjectiveCurve K)

abbrev curveBase : AlgebraicGeometry.Proj.SchemeOver K :=
  ⟨C.toScheme,C.toScheme ↘ Spec (CommRingCat.of K)⟩

local instance : IsProper (curveBase C).toBase := C.isProper
local instance : IsNoetherian C.toScheme := properFieldScheme_isNoetherian (curveBase C).toBase

theorem vector_degree_via_section (E : VectorBundle C.toVariety) :
    CurveDegree.deg (curveBase C) (le_of_eq C.dim_one) E.det.toModules = VectorBundle.degree E :=
  curveModuleDegree_value_unique (curveBase C) _ (CurveDegree.spec _ _ _)
    (VectorBundle.degree_spec E)

theorem negative_det_degree (E : VectorBundle C.toVariety) (p : ℕ) :
    CurveDegree.deg (curveBase C) (le_of_eq C.dim_one) (moduleNegativePower E.det.toModules p) =
      -(p : ℤ) * VectorBundle.degree E := by
  rw [CurveDegree.negative,vector_degree_via_section]

variable (f : C.toScheme ⟶ X.toScheme)

def fullConeVectorBundle : VectorBundle C.toVariety where
  toModules := fullConeBundle X f
  rank := fullJetDimension X + 1
  locallyFree := (fullConeBundle_rank X f).lf
  isFiniteType := (fullConeBundle_rank X f).ft
  rankAtStalk_eq := (fullConeBundle_rank X f).stalk

def fullJetVectorBundle (k : ℕ) [NeZero k] (m : ℕ) : VectorBundle C.toVariety where
  toModules := fullJetPiece X k f m
  rank := (Weights.jet k).count (fullJetDimension X + 1) m
  locallyFree := fullJetPiece_locallyFree X k f m
  isFiniteType := fullJetPiece_finiteType X k f m
  rankAtStalk_eq := fullJetPiece_stalk_rank X k f m

/-- The cone extension has precisely the degree d in the manuscript. -/
theorem fullCone_degree : VectorBundle.degree (fullConeVectorBundle X C f) =
    VectorBundle.degree ((tangentBundle X).pullback (X := C.toVariety) f) := by
  rw [VectorBundle.degree_eq_lineBundle_degree_det,VectorBundle.degree_eq_lineBundle_degree_det]
  apply LineBundle.degree_congr
  change moduleExteriorPower C.toScheme (fullConeBundle X f) (fullJetDimension X + 1) ≅
    moduleExteriorPower C.toScheme ((Scheme.Modules.pullback f).obj (tangentBundle X).toModules)
      X.toVariety.dim
  rw [← fullJetDimension_eq X]
  exact fullConeBundle_determinant X f ≪≫ moduleExteriorIso C.toScheme (fullJetDimension X)
    ((Scheme.Modules.pullback f).mapIso (dualSheafIsoOld _))

/-- The exact signed degree of each weight piece, before any asymptotic or
summation argument. -/
theorem fullJet_degree (k : ℕ) [NeZero k] (m : ℕ) :
    VectorBundle.degree (fullJetVectorBundle X C f k m) =
      -(((Weights.jet k).exponent (fullJetDimension X + 1) m : ℕ) : ℤ) *
        VectorBundle.degree (fullConeVectorBundle X C f) := by
  have : (moduleExteriorPower C.toScheme (fullJetPiece X k f m)
      ((Weights.jet k).count (fullJetDimension X + 1) m)).IsLineBundle :=
    inferInstanceAs ((fullJetVectorBundle X C f k m).det.toModules.IsLineBundle)
  have : (moduleExteriorPower C.toScheme (fullConeBundle X f)
      (fullJetDimension X + 1)).IsLineBundle :=
    inferInstanceAs ((fullConeVectorBundle X C f).det.toModules.IsLineBundle)
  rw [← vector_degree_via_section C (fullJetVectorBundle X C f k m)]
  change CurveDegree.deg (curveBase C) (le_of_eq C.dim_one)
    (moduleExteriorPower C.toScheme (fullJetPiece X k f m)
      ((Weights.jet k).count (fullJetDimension X + 1) m)) = _
  rw [CurveDegree.congr _ _ _ _ (fullJetPiece_determinant X k f m)]
  exact negative_det_degree C (fullConeVectorBundle X C f) _

end
end RationalCurves.JetAlgebra
