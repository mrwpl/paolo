import RationalCurves.JetAlgebra.GlobalRadialCoefficients
import RationalCurves.JetAlgebra.CoherentSums
import MiyaokaMori.AlgebraicGeometry.Proj.WeightedProj.RelativeProjWeightedPolynomialProductAffineSections

/-! Actual global weight maps into finite sums of the structure sheaf.
The summands are indexed by the manuscript's radial monomials of weight m.
Kernel and epimorphism statements are separate from this construction. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def fullRadialWeightFintype (b m : ℕ) :
    Fintype (weightedMonomials (fun q : Fin b => q.val+1) m) :=
  Scheme.weightedPolynomialQCAlgebra.wmFintype (fun q : Fin b => q.val+1)
    (fun q => Nat.succ_pos q.val) m

variable {K : Type u} [Field K]

def fullRadialWeightPiece (C : SmoothProjectiveCurve K) (b m : ℕ) : C.toScheme.Modules :=
  letI := fullRadialWeightFintype b m
  biproduct (C := C.toScheme.Modules) (fun _ : weightedMonomials (fun q : Fin b => q.val+1) m =>
    (SheafOfModules.unit C.toScheme.ringCatSheaf : C.toScheme.Modules))

def fullRadialWeightProjection (C : SmoothProjectiveCurve K) (b m : ℕ)
    (d : weightedMonomials (fun q : Fin b => q.val+1) m) :
    fullRadialWeightPiece C b m ⟶ SheafOfModules.unit C.toScheme.ringCatSheaf :=
  letI := fullRadialWeightFintype b m
  biproduct.π (C := C.toScheme.Modules) (fun _ : weightedMonomials (fun q : Fin b => q.val+1) m =>
    (SheafOfModules.unit C.toScheme.ringCatSheaf : C.toScheme.Modules)) d

instance fullRadialWeightPiece_coherent (C : SmoothProjectiveCurve K) (b m : ℕ) :
    (fullRadialWeightPiece C b m).IsCoherent := by
  letI := fullRadialWeightFintype b m
  change (biproduct (C := C.toScheme.Modules) (fun _ : weightedMonomials (fun q : Fin b => q.val+1) m =>
    (SheafOfModules.unit C.toScheme.ringCatSheaf : C.toScheme.Modules))).IsCoherent
  let O : C.toScheme.Modules := SheafOfModules.unit C.toScheme.ringCatSheaf
  have hO : O.IsCoherent := isCoherent_of_isLocallyFree O
  letI : ∀ _ : weightedMonomials (fun q : Fin b => q.val+1) m, O.IsCoherent := fun _ => hO
  exact coherent_finite_sum (fun _ : weightedMonomials (fun q : Fin b => q.val+1) m => O)

variable (X : SmoothProjectiveVariety K) (C : SmoothProjectiveCurve K)
  (f : C.toScheme ⟶ X.toScheme) (k b m : ℕ)

def fullRadialWeightMap : (fullJetAlgebra X C f k).part m ⟶ fullRadialWeightPiece C b m :=
  letI := fullRadialWeightFintype b m
  biproduct.lift (C := C.toScheme.Modules) (fun d : weightedMonomials (fun q : Fin b => q.val+1) m =>
    fullRadialMonomialHom X C f k b m d.1)

theorem fullRadialWeightMap_component (d : weightedMonomials (fun q : Fin b => q.val+1) m) :
    fullRadialWeightMap X C f k b m ≫ fullRadialWeightProjection C b m d =
      fullRadialMonomialHom X C f k b m d.1 := by
  letI := fullRadialWeightFintype b m
  exact biproduct.lift_π (C := C.toScheme.Modules)
    (fun d : weightedMonomials (fun q : Fin b => q.val+1) m => fullRadialMonomialHom X C f k b m d.1) d

theorem fullRadialWeightMap_component_affine (d : weightedMonomials (fun q : Fin b => q.val+1) m)
    (V : C.toScheme.affineOpens) (x : Γ((fullJetAlgebra X C f k).part m,V.1)) :
    (fullRadialWeightProjection C b m d).app V.1 ((fullRadialWeightMap X C f k b m).app V.1 x) =
      fullRadialMonomialLinear X C f k b m d.1 V x := by
  have e := congrArg (fun φ : (fullJetAlgebra X C f k).part m ⟶
      SheafOfModules.unit C.toScheme.ringCatSheaf => φ.app V.1 x)
    (fullRadialWeightMap_component X C f k b m d)
  exact e.trans (fullRadialMonomialHom_affine X C f k b m d.1 V x)

end
end RationalCurves.JetAlgebra
