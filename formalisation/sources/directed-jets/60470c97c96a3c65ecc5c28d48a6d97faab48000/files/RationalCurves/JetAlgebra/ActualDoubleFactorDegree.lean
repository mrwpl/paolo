import RationalCurves.JetAlgebra.NegativeWordEpimorphism
import RationalCurves.JetAlgebra.TwistedGeneratorDegree

/-! The actual manuscript double-factor degree bound. The finite
negative-line epimorphism is proved, then reindexed to the checked Fin
presentation used by the coherent-degree lemma. Torsion is retained. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem exists_fin_epimorphic_family {Y : Scheme.{u}} {L G : Y.Modules} {ι : Type} [Fintype ι]
    (φ : ι → (L ⟶ G)) (hφ : Epi (biproduct.desc (C := Y.Modules) φ)) :
    ∃ t : ℕ, ∃ ψ : Fin t → (L ⟶ G), Epi (biproduct.desc (C := Y.Modules) ψ) := by
  classical
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let ψ : Fin n → (L ⟶ G) := fun j => φ (e j)
  let α := biproduct.whiskerEquiv (C := Y.Modules)
    (f := fun _ : Fin n => L) (g := fun _ : ι => L) e (fun _ => Iso.refl L)
  have hfac : α.hom ≫ biproduct.desc φ = biproduct.desc ψ := by
    apply biproduct.hom_ext'
    intro j
    simp [α,ψ,biproduct.whiskerEquiv,Category.assoc]
  letI : Epi (biproduct.desc (C := Y.Modules) φ) := hφ
  have hE : Epi (α.hom ≫ biproduct.desc φ) := inferInstance
  exact ⟨n,ψ,hfac ▸ hE⟩

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem fullCoherentDoubleFactor_degree_lower_bound (k b p i m : ℕ) (hbk : b ≤ k) :
    -(LineBundle.ofModules (fullCurveLine X C f)).degree * ((p : ℤ)+2*(i : ℤ)) *
      (coherentRank (fullCoherentDoubleFactor X C f k b p i m) : ℤ) ≤
      coherentDegree C (fullCoherentDoubleFactor X C f k b p i m) := by
  let A : LineBundle C.toVariety := LineBundle.ofModules (fullCurveLine X C f)
  let D := fullCoherentDoubleFactor X C f k b p i m
  letI : D.IsCoherent := fullCoherentDoubleFactor_coherent X C f k b p i m
  obtain ⟨t,φ,hφ⟩ := exists_fin_epimorphic_family
    (fullNegativeWordMap X C f k b p i m hbk) (fullNegativeWordPresentation_epi X C f k b p i m hbk)
  exact double_twist_degree_bound C A D p i φ hφ

end
end RationalCurves.JetAlgebra
