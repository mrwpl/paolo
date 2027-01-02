import RationalCurves.EvaluateDirected

/-! Compare the twist on the closure with the actual twisting
sheaf on the free chart. Use the powers of free coordinates as
local generators, lifted from the ambient sections. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)


variable {d f} {n r k : ℕ} (P Q : d.Plot f n r k)
variable [IsIntegral C] [NeZero k]

variable (ℓ : ℕ)

theorem free_frame (z : Proj Q.degree) :
    ∃ U : (Proj Q.degree).Opens, z ∈ U ∧
      ∃ t : Γ(Proj.twist Q.degree ((ℓ*k.factorial : ℕ) : ℤ),⊤),
        IsFrame (Proj.twist Q.degree ((ℓ*k.factorial : ℕ) : ℤ)) U
          ((Proj.twist Q.degree ((ℓ*k.factorial : ℕ) : ℤ)).res le_top t) := by
  have cover : ⨆ j : Fin k × Fin (r+1), Proj.basicOpen Q.degree (MvPolynomial.X j) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top'
    · exact fun j => ⟨wt j,MvPolynomial.isWeightedHomogeneous_X _ wt j⟩
    · apply top_unique
      intro p hp
      clear hp
      let B := Algebra.adjoin (Q.degree 0) (Set.range
        (MvPolynomial.X : Fin k × Fin (r+1) → Q.poly))
      induction p using MvPolynomial.induction_on with
      | C a => exact B.algebraMap_mem ⟨_,MvPolynomial.isWeightedHomogeneous_C wt a⟩
      | add p t hp ht => exact B.add_mem hp ht
      | mul_X p j hp => exact B.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self j))
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover.ge (Set.mem_univ z))
  have hdiv : wt j ∣ ℓ * k.factorial :=
    dvd_trans (Nat.dvd_factorial (Nat.succ_pos _) j.1.isLt) (dvd_mul_left _ _)
  obtain ⟨b,hb⟩ := hdiv
  let a : Q.poly := MvPolynomial.X j ^ b
  have ha : a ∈ Q.degree (ℓ*k.factorial) := by
    rw [hb,mul_comm]
    simpa only [smul_eq_mul] using
      SetLike.pow_mem_graded b (show MvPolynomial.X j ∈ Q.degree (wt j) from
        MvPolynomial.isWeightedHomogeneous_X _ wt j)
  refine ⟨Proj.basicOpen Q.degree a,fun h => hj (z.isPrime.mem_of_pow_mem b h),
    Proj.twistSection Q.degree a ha,?_⟩
  exact MiyaokaMori.WeightedJets.ProjTwisting.isFrame_homogeneousSection
    Q.degree _ a ha _ (fun x => x.property)

theorem free_twist_iso (hk : 2 ≤ k) (hl : 0 < ℓ) :
    IsIso (OnChart.toChart (P.chart Q) P.ι (P.toFree Q ℓ)) := by
  have := P.twistY_line ℓ hl
  let G := (Scheme.Modules.pullback (P.chart Q)).obj (P.twistY ℓ)
  have : G.IsLineBundle := by unfold G; infer_instance
  let φ := OnChart.toChart (P.chart Q) P.ι (P.toFree Q ℓ)
  apply OnChart.invert (M := G) φ
  intro z
  obtain ⟨U,hu,t,ht⟩ := Q.free_frame ℓ z
  obtain ⟨s,e⟩ := P.covers_free Q ℓ hk hl t
  let v := pullbackSectionsOn (P.chart Q) (P.twistY ℓ) (P.π ⁻¹ᵁ Q.site.toOpens) ⊤
    (P.chart_full Q) ((P.restriction ℓ).app Q.site.toOpens s)
  have he : φ.app ⊤ v = t := e
  refine ⟨U,hu,G.res le_top v,?_⟩
  rw [Pfaffian.res_apply]
  rw [← he] at ht
  exact ht

theorem readFree_bijective (hk : 2 ≤ k) (hl : 0 < ℓ) :
    Function.Bijective (P.readFree Q ℓ) :=
  have := P.free_twist_iso Q ℓ hk hl
  OnChart.read_bijective (P.chart Q) P.ι (P.toFree Q ℓ) Q.domain
    (P.chart_full Q) (P.chart_range Q)

end
end RationalCurves.Cone.Data.Plot
