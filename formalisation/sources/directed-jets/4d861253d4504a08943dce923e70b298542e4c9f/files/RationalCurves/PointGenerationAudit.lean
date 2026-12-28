import RationalCurves.JetNotGenerated

/-! Independent check of the failure of generation, with the actual
pushforward and the actual global-section germs written out. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection Filter
open RationalCurves.CurveDegree
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (Cone.overField K X)] [IsIntegral X] {V : X.Modules}
  {i : V ⟶ Tangent.fields (Cone.overField K X)} [V.IsCoherent] [Mono i]
  {d : Cone.Data i} {f : C ⟶ X} [IsIntegral C] [IsNoetherian C]
  {n k : ℕ} [SmoothOfRelativeDimension n (Cone.overField K X)] [NeZero k]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  {c : C} (hx : f c ∈ Pfaffian.regular i)
  (P : d.Plot f n (rankAtStalk V (f c)) k) (hk : 2 ≤ k)
  (p : C ⟶ Spec (CommRingCat.of K)) [Smooth p] [IsProper p] (hC : topologicalKrullDim C ≤ 1)
  (D : ℤ)
  (hD : HasCurveModuleDegree (⟨C,p⟩ : AlgebraicGeometry.Proj.SchemeOver K)
    ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (f c)))) D)
  (t : ℚ)
  (ht : t < D * harmonic k / ((rankAtStalk V (f c) + 1 : ℕ) * (k : ℚ)))
  (q z : ℕ) (hq : 0 < q) (hz : ((q * k.factorial : ℕ) : ℚ) * t = z)

include hx hc hs hk hD ht hq hz hC in
theorem no_spanning_expanded (L : C.Modules) [L.IsLineBundle]
    (hL : HasCurveModuleDegree (⟨C,p⟩ : AlgebraicGeometry.Proj.SchemeOver K) L 1) :
    ∀ᶠ w : ℕ in atTop, ∀ x : C,
      let T := Scheme.Modules.tensor ((Scheme.Modules.pushforward P.π).obj (P.twistY (w*q)))
        (moduleTensorPower L (w*z))
      Submodule.span (C.presheaf.stalk x) (Set.range (T.presheaf.germ ⊤ x trivial)) ≠ ⊤ :=
  P.not_generated hc hs hx hk p hC D hD t ht q z hq hz L hL

theorem determinant_section_expanded {X : Scheme.{u}} (M : X.Modules) {r : ℕ} (x : X)
    (h : Submodule.span (X.presheaf.stalk x) (Set.range (M.presheaf.germ ⊤ x trivial)) = ⊤)
    (hb : ∀ y : X, ∃ U : X.Opens, y ∈ U ∧ Nonempty (BundleFrame M U (Fin r))) :
    ∃ t : Γ(moduleExteriorPower X M r,⊤), t ≠ 0 :=
  SpansAt.det (x := x) (M := M) h hb

#check SpansAt.wedge
#check SpansAt.twist_nonnegative
#check Cone.Data.Plot.not_generated
#check no_spanning_expanded
#check determinant_section_expanded
#print axioms no_spanning_expanded
#print axioms determinant_section_expanded
#print axioms SpansAt
#print axioms SpansAt.wedge
#print axioms SpansAt.nonzero
#print axioms SpansAt.det
#print axioms SpansAt.det_nonnegative
#print axioms SpansAt.twist_nonnegative
#print axioms Cone.Data.Plot.not_generated
end
end RationalCurves
