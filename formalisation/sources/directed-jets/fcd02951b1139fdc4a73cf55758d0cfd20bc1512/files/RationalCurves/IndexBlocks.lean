import RationalCurves.PolynomialCoordinates
import RationalCurves.DualFrames
import MiyaokaMori.AlgebraicGeometry.Proj.WeightedProj.WeightedPolynomialAtlasReindex

/-! Put the coordinates in precisely the order of the Taylor blocks. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {C : Scheme.{u}} (L : C.Modules) [L.IsLineBundle] (k r : ℕ)

open Scheme.weightedSymAlgebra MvPolynomial Jets
variable {U A V : C.Opens} {L} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U) (ha : IsAffineOpen A)

def basis (q : Fin k) : Module.Basis (Fin r) Γ(C,A) Γ(dual (blocks L k r q),A) :=
  dualBlock r h a

def localPoly :
    (algebra L k r).sectionsRing A ≃+* Parameters k (Fin r) Γ(C,A) :=
  (polys (blocks L k r) ha (basis k r h a)).trans
    (MvPolynomial.renameEquiv _ (Equiv.sigmaEquivProd (Fin k) (Fin r))).toRingEquiv

theorem local_weight (m : ℕ) (z : (algebra L k r).sectionsRing A) :
    z ∈ (algebra L k r).sectionsGrading A m ↔
    (localPoly k r h a ha z).IsWeightedHomogeneous wt m := by
  let e := Equiv.sigmaEquivProd (Fin k) (Fin r)
  refine (polys_weight (blocks L k r) ha (basis k r h a) m z).trans ?_
  change _ ↔ IsWeightedHomogeneous wt (rename e (polys (blocks L k r) ha (basis k r h a) z)) m
  constructor
  · exact fun p => p.rename_of e.injective (fun _ => rfl)
  · intro p
    have p' := p.rename_of e.symm.injective
      (w' := fun a => a.1.val + 1) (fun _ => rfl)
    rwa [rename_rename, Equiv.symm_comp_self, rename_id] at p'

theorem local_scalar (x : Γ(C,A)) :
    localPoly k r h a ha ((algebra L k r).sectionsUnitHom A x) = MvPolynomial.C x := by
  change rename (Equiv.sigmaEquivProd (Fin k) (Fin r)) (polys (blocks L k r) ha (basis k r h a)
    ((Scheme.weightedSymAlgebra (blocks L k r)).sectionsUnitHom A x)) = _
  rw [polys_scalar,rename_C]

def variableSection (q : Fin k) (j : Fin r) : (algebra L k r).sectionsRing A :=
  genSections (blocks L k r) A q (basis k r h a q j)

theorem local_generator (q : Fin k) (j : Fin r) :
    localPoly k r h a ha (variableSection k r h a q j) = X (q,j) := by
  change rename (Equiv.sigmaEquivProd (Fin k) (Fin r))
    (polys (blocks L k r) ha (basis k r h a)
      (genSections (blocks L k r) A q (basis k r h a q j))) = _
  rw [polys_generator,rename_X]
  rfl

end
end RationalCurves.Ambient
