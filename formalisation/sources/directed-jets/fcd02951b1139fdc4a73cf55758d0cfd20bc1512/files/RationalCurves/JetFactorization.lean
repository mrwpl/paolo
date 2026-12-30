import RationalCurves.RestrictedExteriorQuotient
import RationalCurves.FullCurveRank
import RationalCurves.JetDeterminantExtension

/-! Factorization for the jet sections on the entire curve. This
uses the actual direct image, including over the bad fibres. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4300

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] [IsIntegral X] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {f : C ⟶ X} [IsIntegral C]
  {n k : ℕ} [SmoothOfRelativeDimension n (overField K X)] [NeZero k]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  {c : C} (hx : f c ∈ Pfaffian.regular i)
  (P : d.Plot f n (rankAtStalk V (f c)) k)
  (ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ)

include hs hk hl in
theorem factorization [Epi (P.restrictTensor ℓ)]
    (hS : BundleRank (P.sections ℓ) ((Weights.jet k).count (rankAtStalk V (f c)+1)
      (ℓ*k.factorial))) :
    let U := Pfaffian.regular i
    let r := rankAtStalk V (f c)
    let m := ℓ*k.factorial
    let s := (Weights.jet k).count (r+1) m
    let L := moduleNegativePower (Reflexive.det V r) ((Weights.jet k).exponent (r+1) m)
    (moduleExteriorPower C (P.sections ℓ) s).IsLineBundle ∧ L.IsLineBundle ∧
    Epi (moduleExteriorMap C s (P.restrictTensor ℓ)) ∧
    ∃ (a : moduleExteriorPower U.toScheme (d.regular_directed n hc k m hx) s ≅
        (Scheme.Modules.pullback U.ι).obj L)
      (φ : moduleExteriorPower X (d.tensors k m) s ⟶ L)
      (t : moduleExteriorPower C (P.sections ℓ) s ⟶ (Scheme.Modules.pullback f).obj L),
      (Scheme.Modules.pullback U.ι).map φ =
        Wedge.quotient U.ι (d.regularProjection n hc k m hx) s a ∧
      moduleExteriorMap C s (P.restrictTensor ℓ) ≫ t = Wedge.alongCurve f s φ ∧
      Mono t ∧ t ≠ 0 ∧ IsIso ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map t) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (overField K X)
  have := isRegular_of_smoothOver (k := K) X (show Smooth (overField K X) from inferInstance)
  have := Omega_isFiniteType (overField K X)
  have := isLocallyFree_omega_of_smooth (overField K X)
  have := Reflexive.isLine i hs hx
  have := hS.lf
  have := hS.ft
  let U := Pfaffian.regular i
  let m := ℓ*k.factorial
  let s := (Weights.jet k).count (rankAtStalk V (f c)+1) m
  have hd : (moduleExteriorPower C (P.sections ℓ) s).IsLineBundle :=
    exteriorPower_top_isLineBundle (P.sections ℓ) s hS.stalk
  obtain ⟨a,φ,hφ,_⟩ := d.determinant_extension n hc k m hs hx
  obtain ⟨b,hb⟩ := P.regular_comparison hc hx ℓ hk hl
  have ht := Wedge.factor f (f ⁻¹ᵁ U) ⟨c,hx⟩ U.ι (f ∣_ U)
    (morphismRestrict_ι f U).symm (d.regularProjection n hc k m hx) s a φ hφ
    (P.restrictTensor ℓ) b hb
  obtain ⟨t,he⟩ := ht
  exact ⟨hd,inferInstance,Wedge.epi _ _,a,φ,t,hφ,he⟩

end
end RationalCurves.Cone.Data.Plot
