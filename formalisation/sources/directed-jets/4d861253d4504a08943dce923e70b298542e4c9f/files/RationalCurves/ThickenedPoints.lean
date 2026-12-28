import RationalCurves.AffineTestPoints
import RationalCurves.ChartVelocity

/-! Infinitesimal thickening does not change the underlying points.
Thus containment of the seed in an open suffices for every based arc
over every coefficient algebra. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

open AffinePoint Jets
namespace Jets
variable {R : Type u} [CommRing R] (k : ℕ)

def constants : R →+* Trunc R (k+1) := (reduce _).comp Polynomial.C

def closed : space R ⟶ space (Trunc R (k+1)) :=
  Spec.map (CommRingCat.ofHom (atZero k))

theorem closed_surjective : Function.Surjective (closed (R := R) k) := by
  intro x
  change x ∈ Set.range (PrimeSpectrum.comap (atZero (R := R) k))
  rw [range_comap_of_surjective _ _ (atZero_surjective (k := k))]
  intro r hr
  obtain ⟨n,hn⟩ := atZero_nilpotent (R := R) (k := k)
  apply (show PrimeSpectrum (Trunc R (k+1)) from x).isPrime.mem_of_pow_mem n
  have e := Ideal.pow_mem_pow (show r ∈ RingHom.ker (atZero (R := R) k) from hr) n
  rw [hn] at e
  exact (show (⊥ : Ideal (Trunc R (k+1))) ≤ _ from bot_le) e

theorem through {W : Scheme.{u}} (f : space (Trunc R (k+1)) ⟶ W)
    {U : W.Opens} (h : ⊤ ≤ (closed k ≫ f) ⁻¹ᵁ U) : ⊤ ≤ f ⁻¹ᵁ U := by
  intro x _
  obtain ⟨y,rfl⟩ := closed_surjective k x
  exact h (show y ∈ (⊤ : (space R).Opens) from trivial)

end Jets
namespace EtaleChart.Coordinates
variable {W S : Scheme.{u}} {p : W ⟶ S} {s : S ⟶ W} {V : W.Modules}
  {n r k : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)
  {R : Type u} [CommRing R] (α : Γ(S,c.base) →+* R)
  (f : Γ(W,c.domain) →+* Trunc R (k+1))

theorem pointed :
    c.BasedArc α f ↔
      point c.affine f ≫ p = point c.baseAffine ((constants k).comp α) ∧
      Jets.closed k ≫ point c.affine f = point c.baseAffine α ≫ s := by
  rw [along _ p c.baseAffine c.overBase,along _ s c.affine c.section_mem,
    Jets.closed,change_ring,
    (point_inj c.baseAffine).eq_iff,(point_inj c.affine).eq_iff]
  exact ⟨fun h => ⟨RingHom.ext h.1,RingHom.ext h.2⟩,
    fun h => ⟨DFunLike.congr_fun h.1,DFunLike.congr_fun h.2⟩⟩

theorem arc_lift (g : space (Trunc R (k+1)) ⟶ W)
    (hg : g ≫ p = point c.baseAffine ((constants k).comp α))
    (h₀ : Jets.closed k ≫ g = point c.baseAffine α ≫ s) :
    ∃! f : Γ(W,c.domain) →+* Trunc R (k+1), c.BasedArc α f ∧ point c.affine f = g := by
  have a : ⊤ ≤ g ⁻¹ᵁ c.domain := by
    apply Jets.through k
    rw [h₀,along _ s c.affine c.section_mem]
    exact lands _ _
  refine ⟨read g a,⟨?_,point_read _ _ _⟩,fun f h => point_inj c.affine ?_⟩
  · rw [pointed,point_read]
    exact ⟨hg,h₀⟩
  · rw [h.2,point_read]

end EtaleChart.Coordinates
end
end RationalCurves
