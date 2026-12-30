import RationalCurves.LinearDifferential
import RationalCurves.RebaseFrames

/-! The linear part of a regular function is evaluation on the
basis of the lifted bundle dual to the chosen differentials. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.EtaleChart.Coordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

section
variable {D B : Type u} [CommRing D] [AddCommGroup B] [Module D B]
  {r : ℕ} (b : Basis (Fin r) D B)

def evaluateDual : Dual D (Fin r → D) ≃ₗ[D] B :=
  (Pi.basisFun D (Fin r)).dualBasis.equiv b (Equiv.refl _)

theorem dual_value (l : B →ₗ[D] D) (v : Dual D (Fin r → D)) :
    l (evaluateDual b v) = v (fun j => l (b j)) := by
  let E := Dual.eval D (Fin r → D) (fun j => l (b j))
  have h : l.comp (evaluateDual b).toLinearMap = E := by
    apply (Pi.basisFun D (Fin r)).dualBasis.ext
    intro j
    change l (evaluateDual b ((Pi.basisFun D (Fin r)).dualBasis j)) =
      (Pi.basisFun D (Fin r)).dualBasis j (fun a => l (b a))
    rw [evaluateDual,Basis.equiv_apply,Basis.dualBasis_apply]
    rfl
  exact DFunLike.congr_fun h v

end

variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)

def directions : Basis (Fin r) Γ(X,c.domain) Γ(V,c.domain) :=
  c.restrictedBasis.dualBasis.map (evaluateDual (c.vectors.fields.basis _ le_rfl))

theorem direction_value (v : Γ(Omega p,c.domain)) (a : Fin r) :
    Pfaffian.pair i v (c.directions a) = c.restrictedBasis.repr
      (restrictDirections c.vectors v) a := by
  rw [directions,Basis.map_apply,dual_value,Basis.dualBasis_apply]
  rfl

theorem pair_slope (x : Γ(X,c.domain)) (a : Fin r) :
    c.σ (Pfaffian.pair i (Tangent.d p x) (c.directions a)) = c.slope a x := by
  rw [direction_value]
  rfl

theorem pair_u (b a : Fin r) :
    Pfaffian.pair i (Tangent.d p (c.u b)) (c.directions a) = if a = b then 1 else 0 := by
  rw [direction_value,u,center_d,
    ← show c.restrictedBasis b = restrictDirections c.vectors (c.basis (c.selected b))
      from c.restrictedBasis_apply b]
  simp [Basis.repr_self,Finsupp.single_apply,eq_comm]

end
end RationalCurves.EtaleChart.Coordinates
