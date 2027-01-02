import RationalCurves.LineCopies
import RationalCurves.AmbientHomogeneity
import RationalCurves.WeightedSubstitution

/-! A change of line generator acts by the scalar matrix on the
copies and by simultaneous substitution on weighted polynomials. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Module
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {Y : Scheme.{u}} {U V A B : Y.Opens} {L : Y.Modules}
  {x : Γ(L,U)} {y : Γ(L,V)} (h : IsFrame L U x) (r : ℕ)
namespace Copies
variable (g : IsFrame L V y) (a : A ≤ U) (b : A ≤ V) (z : Γ(Y,A))

theorem coord_factor (h : IsFrame L U x) (e : L.res a x = z • L.res b y) (s : Γ(L,A)) :
    g.coord b s = z * h.coord a s := by
  apply g.coord_unique
  rw [mul_comm,mul_smul,← e,h.coord_smul_frame]

open Matrix

theorem matrix (h : IsFrame L U x) (e : L.res a x = z • L.res b y) :
    ((frame r g).basis A b).toMatrix ((frame r h).basis A a) = z • (1 : Matrix (Fin r) (Fin r) Γ(Y,A)) := by
  ext i j
  rw [Basis.toMatrix_apply]
  refine (coord_factor g a b z h e ((biproduct.π (fun _ : Fin r => L) i).app A (basis r h a j))).trans ?_
  change z * (basis r h a).repr (basis r h a j) i = _
  rw [Basis.repr_self_apply, Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp [eq_comm]

open MvPolynomial

theorem scalar_substitution {R : Type*} [CommRing R] (z : R) (k : ℕ) :
    Weights.substitute k (z • (1 : Matrix (Fin r) (Fin r) R)) = Jets.rescale z := by
  apply MvPolynomial.algHom_ext
  rintro ⟨q,i⟩
  rw [Weights.substitute_X,Jets.rescale_X]
  simp [Weights.linearForm,Matrix.one_apply,mul_ite,ite_mul,apply_ite MvPolynomial.C]

end Copies
end
end RationalCurves
