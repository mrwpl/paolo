import RationalCurves.LineCopies
import RationalCurves.GeometricRank
import MiyaokaMori.AlgebraicGeometry.Proj.WeightedProj.WeightedProjectivizationOfBundle
import MiyaokaMori.AlgebraicGeometry.Modules.Algebra.WeightedSymAlgebraPullback

/-! The ambient relative Proj. Each block takes values in r copies
of L. A linear function on the q-th block has weight q.val + 1. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {C : Scheme.{u}} (L : C.Modules) [L.IsLineBundle] (k r : ℕ)

theorem rank : BundleRank (copies L r) r := by
  intro x
  obtain ⟨U,_,_,hx,s,hs⟩ := exists_affine_frame_le L (p := x) (U := ⊤) (by simp)
  exact ⟨U,hx,⟨Copies.frame r hs⟩⟩

def blocks : Fin k → C.Modules := fun _ => copies L r

instance lf (q : Fin k) : (blocks L k r q).IsLocallyFree := (rank L r).lf
instance ft (q : Fin k) : (blocks L k r q).IsFiniteType := (rank L r).ft

def algebra := Scheme.weightedSymAlgebra (blocks L k r)

def space : Over C := Scheme.relativeProj (algebra L k r)

theorem space_eq :
    space L k r = Scheme.weightedProjBundle (blocks L k r) (lf L k r) := rfl

theorem pull_algebra {Y : Scheme.{u}} (f : Y ⟶ C) :
    letI := fun q => (isLocallyFree_pullback f (blocks L k r q)).1
    letI := fun q => isFiniteType_pullback f (blocks L k r q)
    Nonempty ((algebra L k r).pullback f ≅
      Scheme.weightedSymAlgebra (fun q => (Scheme.Modules.pullback f).obj (blocks L k r q))) :=
  Scheme.weightedSymAlgebra_pullback (blocks L k r) f

end
end RationalCurves.Ambient
