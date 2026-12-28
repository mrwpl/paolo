import RationalCurves.JetFactorization

/-! Both arrows of the determinant factorization, with the two
actual pullback identities and all quantifiers for large multiples.
The bundle on the curve is the pushforward of the restricted twist. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Cone
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
set_option maxRecDepth 4500

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] [IsIntegral X] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {f : C ⟶ X} [IsIntegral C]
  {n k : ℕ} [SmoothOfRelativeDimension n (overField K X)] [NeZero k]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  {c : C} (hx : f c ∈ Pfaffian.regular i)
  (P : d.Plot f n (rankAtStalk V (f c)) k)
  (hk : 2 ≤ k) [IsLocallyNoetherian C] [CompactSpace C]
  (p : C ⟶ Spec (CommRingCat.of K)) [Smooth p] (hC : topologicalKrullDim C ≤ 1)

include hs hk p hC in
theorem jet_factorization :
    ∃ b : ℕ, 0 < b ∧ ∀ ℓ ≥ b,
    let U := Pfaffian.regular i
    let r := rankAtStalk V (f c)
    let m := ℓ*k.factorial
    let s := (Weights.jet k).count (r+1) m
    let L := moduleTensorPower
      (moduleSheafDual (moduleSheafDual (moduleSheafDual (moduleExteriorPower X V r))))
      ((Weights.jet k).exponent (r+1) m)
    let S := (Scheme.Modules.pushforward P.π).obj (P.twistY ℓ)
    let ρ := d.projection n hc r k U.ι (fun y => Data.regular_data hx y.property) m
    (moduleExteriorPower C S s).IsLineBundle ∧ L.IsLineBundle ∧
    Epi (moduleExteriorMap C s (P.restrictTensor ℓ)) ∧
    ∃ (a : moduleExteriorPower U.toScheme (d.regular_directed n hc k m hx) s ≅
        (Scheme.Modules.pullback U.ι).obj L)
      (φ : moduleExteriorPower X (d.tensors k m) s ⟶ L)
      (t : moduleExteriorPower C S s ⟶ (Scheme.Modules.pullback f).obj L),
      (Scheme.Modules.pullback U.ι).map φ =
        (moduleExteriorPullbackIso U.ι (d.tensors k m) s).hom ≫
          moduleExteriorMap U.toScheme s ρ ≫ a.hom ∧
      moduleExteriorMap C s (P.restrictTensor ℓ) ≫ t =
        (moduleExteriorPullbackIso f (d.tensors k m) s).inv ≫ (Scheme.Modules.pullback f).map φ ∧
      Mono t ∧ t ≠ 0 ∧ IsIso ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map t) := by
  obtain ⟨b,hb,h⟩ := P.global_rank hc hx hk p hC
  refine ⟨b,hb,fun ℓ hℓ => ?_⟩
  obtain ⟨he,hr⟩ := h ℓ hℓ
  exact P.factorization hc hs hx ℓ hk (lt_of_lt_of_le hb hℓ) hr

#check @jet_factorization
#print axioms jet_factorization
#print axioms Wedge.twice_ext
#print axioms Wedge.along_twice
#print axioms Wedge.along_wedge
#print axioms Wedge.smaller_wedge
#print axioms Wedge.changeTarget
#print axioms Wedge.onWedge
#print axioms Wedge.transported_point
#print axioms Wedge.transport
#print axioms Wedge.natural
#print axioms Wedge.alongCurve
#print axioms Wedge.compare
#print axioms Wedge.agrees
#print axioms Wedge.detected
#print axioms Wedge.kill
#print axioms Wedge.descend
#print axioms Wedge.nonzero
#print axioms Wedge.factor
#print axioms Cone.Data.Plot.factorization

end
end RationalCurves
