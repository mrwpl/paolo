import RationalCurves.RestrictedBasis

/-! The graph of L over every coefficient ring, including the velocity
ring R[t]/(t^k). A tangent vector is evaluated on the actual section
module of relative forms. Its coefficients in the inclusion are tested
on every such form. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module
universe u v
namespace RationalCurves.EtaleChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {A : Type u} [CommRing A] {R : Type v} [CommRing R]
  {M : Type u} [AddCommGroup M] [Module A M] {r : ℕ}

def prescribeValues (φ : A →+* R) (b : Basis (Fin r) A M) (v : Fin r → R) :
    M →ₛₗ[φ] R where
  toFun x := ∑ j, φ (b.repr x j) * v j
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [_root_.map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem prescribeValues_basis (φ : A →+* R) (b : Basis (Fin r) A M)
    (v : Fin r → R) (j : Fin r) : prescribeValues φ b v (b j) = v j := by
  simp [prescribeValues, b.repr_self, Finsupp.single_apply, apply_ite φ]

theorem evaluate_basis (φ : A →+* R) (b : Basis (Fin r) A M)
    (v : M →ₛₗ[φ] R) (x : M) :
    v x = ∑ j, φ (b.repr x j) * v (b j) := by
  have h := congrArg v (b.sum_repr x)
  simp only [map_sum,map_smulₛₗ,smul_eq_mul] at h
  exact h.symm

namespace Coordinates
variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)
  {α : Γ(X,c.domain) →+* R} (z : Γ(Omega p,c.domain) →ₛₗ[α] R)

def Directed : Prop :=
  ∃ v : Fin r → R, ∀ ω, z ω = ∑ j, α (Pfaffian.pair i ω
    (c.vectors.fields.basis c.domain le_rfl j)) * v j

theorem factors : c.Directed z ↔
    ∃ f : (Fin r → Γ(X,c.domain)) →ₛₗ[α] R, ∀ ω, z ω = f (restrictDirections c.vectors ω) := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨prescribeValues α (Pi.basisFun _ _) v,fun ω => ?_⟩
    rw [hv]
    simp only [prescribeValues,LinearMap.coe_mk,AddHom.coe_mk,Pi.basisFun_repr,
      restrictDirections_apply]
  · rintro ⟨f,hf⟩
    refine ⟨fun j => f (Pi.basisFun _ _ j),fun ω => ?_⟩
    rw [hf, evaluate_basis α (Pi.basisFun _ _) f]
    simp only [Pi.basisFun_repr,restrictDirections_apply]

theorem graph : c.Directed z ↔
    ∀ j : c.Transverse, z (Tangent.d p (c.center j.val)) =
      ∑ b, α (c.L j b) * z (Tangent.d p (c.center (c.selected b))) := by
  rw [c.factors]
  simp only [c.center_d]
  constructor
  · rintro ⟨f,hf⟩ j
    simp only [hf]
    have h := congrArg f (c.row_formula j)
    simp only [map_sum,map_smulₛₗ,smul_eq_mul] at h
    exact h.symm
  · intro h
    let f := prescribeValues α c.restrictedBasis (fun j => z (c.basis (c.selected j)))
    refine ⟨f,?_⟩
    have he : ∀ j, z (c.basis j) = f (c.row j) := by
      intro j
      by_cases hj : j ∈ Set.range c.selected
      · obtain ⟨b,rfl⟩ := hj
        rw [← c.restrictedBasis_apply]
        exact (prescribeValues_basis α c.restrictedBasis (fun j => z (c.basis (c.selected j))) b).symm
      · exact h ⟨j,hj⟩
    have e : z = f.comp (restrictDirections c.vectors) :=
      c.basis.ext fun j => he j
    exact fun ω => DFunLike.congr_fun e ω

end Coordinates
end
end RationalCurves.EtaleChart
