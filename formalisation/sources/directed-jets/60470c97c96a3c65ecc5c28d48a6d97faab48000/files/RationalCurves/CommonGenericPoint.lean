import RationalCurves.DirectedClosedChart

/-! Over the integral base all projectivised directed charts have
the same generic point in the ambient relative Proj. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3400
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)

namespace Plot
variable {d f} {n r k : ℕ} (P : d.Plot f n r k)

variable [IsIntegral C] [NeZero k]

theorem reframe (Q : d.Param n r k) (b : P.site.toOpens ≤ f ⁻¹ᵁ Q.patch.c.base) :
    P.center = (P.replaceParam Q b).center := by
  let R := P.replaceParam Q b
  change (d.gradedRing f k).projChart P.site (P.closed P.point) =
    (d.gradedRing f k).projChart P.site (R.closed R.point)
  apply congrArg ((d.gradedRing f k).projChart P.site)
  refine ProjectiveSpectrum.ext (HomogeneousIdeal.toIdeal_injective (Ideal.ext fun z => ?_))
  exact P.change_zero Q b z

theorem smaller (A : C.AffineZariskiSite) (h : A ≤ P.site) (ha : Nonempty A.toOpens) :
    P.center = (P.shrink A (Scheme.AffineZariskiSite.toOpens_mono h) ha).center := by
  let Q := P.shrink A (Scheme.AffineZariskiSite.toOpens_mono h) ha
  let S := d.gradedRing f k
  have eq : S.projFunctor.map (homOfLE h) (Q.closed Q.point) = P.closed P.point := by
    refine ProjectiveSpectrum.ext (HomogeneousIdeal.toIdeal_injective (Ideal.ext fun z => ?_))
    exact P.restrict_zero A (Scheme.AffineZariskiSite.toOpens_mono h) ha z
  change S.projChart P.site (P.closed P.point) = S.projChart A (Q.closed Q.point)
  rw [← eq]
  exact congrArg (fun g => g (Q.closed Q.point)) (S.map_projChart h)

theorem same (Q : d.Plot f n r k) : P.center = Q.center := by
  obtain ⟨x,hx⟩ := nonempty_preirreducible_inter P.site.toOpens.isOpen Q.site.toOpens.isOpen
    (Set.nonempty_coe_sort.mp P.inhabited) (Set.nonempty_coe_sort.mp Q.inhabited)
  obtain ⟨a,b,e,ha⟩ := exists_basicOpen_le_affine_inter P.site.2 Q.site.2 x hx
  let A := P.site.basicOpen a
  have h₁ : A ≤ P.site := P.site.basicOpen_le a
  have h₂ : A ≤ Q.site := ⟨b,e.symm⟩
  have hu : Nonempty A.toOpens := ⟨x,ha⟩
  rw [P.smaller A h₁ hu,Q.smaller A h₂ hu]
  exact (P.shrink A (Scheme.AffineZariskiSite.toOpens_mono h₁) hu).reframe Q.param
    ((Scheme.AffineZariskiSite.toOpens_mono h₂).trans Q.inside)

theorem mem_base :
    (d.projective f k).hom P.center ∈ P.site.toOpens := by
  change (d.gradedRing f k).relativeProj.hom ((d.gradedRing f k).projChart P.site
    (P.closed P.point)) ∈ P.site.toOpens
  rw [← Scheme.Hom.comp_apply, Scheme.GradedAffineAlgebra.projChart_hom, Scheme.Hom.comp_apply]
  exact Subtype.property _

end Plot
end
end RationalCurves.Cone.Data
