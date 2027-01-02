import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.CoherentStalkFinite
import MiyaokaMori.AlgebraicGeometry.Modules.Stalk.ModulesStalkCriteria
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.VectorBundleRank
import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.CoherentDevissageSheafLemmas

/-! Generic rank for the coherent factors of the manuscript's double filtration.
The finite-stalk theorem is used before applying rank-nullity; this works for
torsion sheaves as well as vector bundles. No local freeness of the factors
is assumed. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} [IsIntegral X]

def coherentRank (F : X.Modules) : ℕ :=
  Module.finrank X.functionField (F.stalk (genericPoint X))

theorem coherentRank_eq_rankAtStalk (F : X.Modules) :
    coherentRank F = rankAtStalk F (genericPoint X) := by
  unfold rankAtStalk coherentRank
  let := (X.residue (genericPoint X)).hom.toAlgebra
  rw [Module.finrank_baseChange]

theorem coherentRank_iso {F G : X.Modules} (e : F ≅ G) :
    coherentRank F = coherentRank G :=
  (((stalkFunctor (genericPoint X)).mapIso e).toLinearEquiv).finrank_eq

theorem coherentRank_zero_of_isZero (F : X.Modules) (hF : Limits.IsZero F) :
    coherentRank F = 0 := by
  have := MiyaokaMori.CoherentDevissage.subsingleton_stalk_of_isZero hF (genericPoint X)
  exact Module.finrank_zero_of_subsingleton

variable [IsLocallyNoetherian X]

/-- Generic rank is additive even when a coherent term has torsion. -/
theorem coherentRank_add (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent] :
    coherentRank S.X₂ = coherentRank S.X₁ + coherentRank S.X₃ := by
  let x := genericPoint X
  let := finite_stalk_of_isCoherent S.X₁ x
  let := finite_stalk_of_isCoherent S.X₂ x
  let := finite_stalk_of_isCoherent S.X₃ x
  let f : S.X₁.stalk x →ₗ[X.functionField] S.X₂.stalk x := moduleStalkMap X x S.f
  let g : S.X₂.stalk x →ₗ[X.functionField] S.X₃.stalk x := moduleStalkMap X x S.g
  have hinj : Function.Injective f :=
    MiyaokaMori.ModulesStalkCriteria.stalkMap_injective_of_shortExact hS x
  have hsurj : Function.Surjective g :=
    MiyaokaMori.ModulesStalkCriteria.stalkMap_surjective_of_shortExact hS x
  have he : Function.Exact f g :=
    MiyaokaMori.ModulesStalkCriteria.stalkMap_exact_of_shortExact hS x
  have h := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    he.linearMap_ker_eq, LinearMap.finrank_range_of_inj hinj] at h
  exact h.symm.trans (Nat.add_comm _ _)

end
end RationalCurves.JetAlgebra
