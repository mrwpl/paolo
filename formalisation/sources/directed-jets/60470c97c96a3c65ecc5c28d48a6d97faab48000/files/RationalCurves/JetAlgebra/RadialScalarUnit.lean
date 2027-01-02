import RationalCurves.JetAlgebra.RadialRelations
import RationalCurves.EtaleJetLift
import Mathlib.RingTheory.Nilpotent.Basic

/-! The actual universal radial scalar is a unit of the truncated ring.
Its constant term is one; its difference from one lies in the actual
nilpotent augmentation kernel. This unit will scale the actual cone seed.
The geometric radial based jet is a separate construction. -/

open RationalCurves.Jets
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (R : Type*) [CommRing R] (k b : ℕ)

theorem radialScalar_isUnit : IsUnit (radialScalar R k b) := by
  have hm : radialScalar R k b-1 ∈ RingHom.ker (atZero (R := MvPolynomial (Fin b) R) k) := by
    rw [RingHom.mem_ker, map_sub, radialScalar_center, map_one, sub_self]
  obtain ⟨n,hn⟩ := atZero_nilpotent (R := MvPolynomial (Fin b) R) (k := k)
  have hz : (radialScalar R k b-1)^n=0 := by
    have h := Ideal.pow_mem_pow hm n
    rw [hn] at h
    exact Ideal.mem_bot.mp h
  have hnil : IsNilpotent (radialScalar R k b-1) := ⟨n,hz⟩
  simpa only [sub_add_cancel] using hnil.isUnit_add_one

def radialScalarUnit : (Trunc (MvPolynomial (Fin b) R) (k+1))ˣ :=
  (radialScalar_isUnit R k b).unit

theorem radialScalarUnit_val : (radialScalarUnit R k b : Trunc (MvPolynomial (Fin b) R) (k+1)) =
    radialScalar R k b := IsUnit.unit_spec _

theorem radialScalarUnit_center :
    Units.map (atZero (R := MvPolynomial (Fin b) R) k).toMonoidHom (radialScalarUnit R k b) = 1 := by
  apply Units.ext
  change atZero k (radialScalarUnit R k b : Trunc (MvPolynomial (Fin b) R) (k+1)) = 1
  rw [radialScalarUnit_val, radialScalar_center]

end
end RationalCurves.JetAlgebra
