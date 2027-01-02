import RationalCurves.EveryPoint.Multiplicity
import RationalCurves.EveryPoint.Evaluations
import RationalCurves.EveryPoint.Wedge

/-! Combine the field wedge, regular lifts and conormal calculation.
The full positive multiplicity of the scheme fibre is retained. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
variable {K R L F B : Type u} [Field K] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field L] [Field F] [Field B]
    [Algebra K R] [Algebra K F] [Algebra K L] [Algebra K B]
    [Algebra R F] [IsFractionRing R F] [IsScalarTower K R F]
    [Algebra R L] [IsScalarTower K R L]
    [Algebra.FormallySmooth K R] [Algebra.FormallySmooth K L]
    [IsAlgClosed K] [CharZero K]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] {U : X.Opens}
    {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}

theorem specialize_forms
    (hq : Function.Surjective (algebraMap R L))
    (l : B →+* F) (hl : l.comp (algebraMap K B) = algebraMap K F)
    (ht : Algebra.trdeg K B = 1) (z : B) (hz : ∀ c, z ≠ algebraMap K B c)
    (s : R) (hs : l z = algebraMap R F s) (hs₀ : s ≠ 0) (hs₁ : ¬ IsUnit s)
    (hu : IsAffineOpen U) (g : Γ(X,U) →+* R)
    (hg : g.comp (fieldOn K U) = algebraMap K R)
    (H : ∀ D : Derivation K F F, (∀ b, D (l b) = 0) →
      Kills i ((algebraMap R F).comp g) D) (d : Derivation K L L) :
    Kills i ((algebraMap R L).comp g) d := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨v,hv⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨e,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs₀ hv
  have he' : 0 < e := Nat.pos_of_ne_zero fun h => hs₁ (by rw [he,h,pow_zero,mul_one]; exact u.isUnit)
  have hv₀ : algebraMap R L v = 0 := by
    apply RingHom.mem_ker.mp
    rw [IsLocalRing.ker_eq_maximalIdeal _ hq,hv.maximalIdeal_eq]
    exact Ideal.subset_span (by simp)
  obtain ⟨n,hn⟩ := normal_vector (K := K) hq hv
  obtain ⟨t,ht'⟩ := lift_residue_tangent hq d
  obtain ⟨D,hD⟩ := extend_fraction_derivation (F := F) t
  obtain ⟨E,hE⟩ := extend_fraction_derivation (F := F) n
  let j := algebraMap R F
  have heval : (j.comp g).comp (fieldOn K U) = algebraMap K F := by
    rw [RingHom.comp_assoc,hg]
    exact (IsScalarTower.algebraMap_eq K R F).symm
  obtain ⟨a,ha⟩ := Extension.forms_on_affine hu (j.comp g) heval D
  obtain ⟨b,hb⟩ := Extension.forms_on_affine hu (j.comp g) heval E
  intro c hc w hw
  obtain ⟨r,hr,hr'⟩ := paired_values hu g j (algebraMap R L) t D d hD ht' a c ha hc w
  obtain ⟨r',hr₂,_⟩ := paired_values hu g j j n E E hE (fun x => (hE x).symm) b b hb hb w
  have wedge := vertical_wedge l hl ht z hz (j.comp g) H D E a b ha hb w hw
  rw [hs,hE,hD,hr,hr₂] at wedge
  have hlocal : n s * r = t s * r' := by
    apply IsFractionRing.injective R F
    rw [map_mul,map_mul]
    exact wedge
  rw [he] at hlocal
  exact hr'.trans (reduce_normal _ t n he' u.isUnit hv₀ hn
    (by rw [ht',hv₀,map_zero]) (cancel_fibre_power t n he' hv.ne_zero hlocal))

end EveryPoint
end
end RationalCurves
