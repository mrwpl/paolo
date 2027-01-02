import RationalCurves.TruncatedHorizontal

/-! The negative degree is the pullback of the ambient factorial
polarization. The high coefficients themselves are in the relevant
homogeneous ideal, separately from the vanishing of whole tensor blocks. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Ambient CategoryTheory.Limits AlgebraicGeometry.Intersection
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [Smooth (Cone.overField K X)] [IsIntegral X]
  {V : X.Modules} {i : V ⟶ Tangent.fields (Cone.overField K X)}
  [V.IsCoherent] [Mono i] (d : Cone.Data i) (C : SmoothProjectiveCurve K)
  (f : C.carrier ⟶ X) (n : ℕ) [SmoothOfRelativeDimension n (Cone.overField K X)]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  (c : C.carrier) (hclosed : IsClosed ({c} : Set C.carrier)) (hx : f c ∈ Pfaffian.regular i)
  (D : ℤ)
  (hD : HasCurveModuleDegree (⟨C.carrier,C.carrier ↘ Spec (CommRingCat.of K)⟩ :
    AlgebraicGeometry.Proj.SchemeOver K)
    ((Scheme.Modules.pullback f).obj (moduleSheafDual (moduleSheafDual (moduleExteriorPower X V (rankAtStalk V (f c)))))) D)
  (hd : 0 < D)

open CurveDegree

include hc hs hclosed hx hD hd in
theorem cutoff_horizontal_expanded :
    letI : IsIntegral C.carrier := C.isIntegral
    ∃ b k : ℕ, k = d.system.δ*b ∧ 0 < b ∧
    ∃ hk : 2 ≤ k, letI : NeZero k := ⟨by omega⟩; ∃ P : d.Plot f n (rankAtStalk V (f c)) k, c ∈ P.site.toOpens ∧
    ∃ R : AlgebraicGeometry.Proj.SchemeOver K, ∃ _h₁ : IsIntegral R.scheme,
    ∃ _h₂ : IsNoetherian R.scheme, ∃ _h₃ : IsProper R.toBase,
    ∃ hd : topologicalKrullDim R.scheme = 1,
    ∃ j : R.scheme ⟶ P.total, ∃ _ : IsClosedImmersion j,
    let g := j ≫ P.π
    g ≫ (C.carrier ↘ Spec (CommRingCat.of K)) = R.toBase ∧
    IsFinite g ∧ IsDominant g ∧ Surjective g ∧
    deg R hd.le ((Scheme.Modules.pullback (j ≫ P.ι)).obj
      (Ambient.twist ((Scheme.Modules.pullback f).obj (Cone.M d.e)) k (d.N+1) k.factorial)) < 0 ∧
    (∀ q : Fin k, b < q.val + 1 → ∀ I : Fin (k.factorial / (q.val+1)) → Fin (d.N+1),
      Block.component q I (j ≫ P.ι) = 0) :=
  d.truncated_curve C f n hc hs c hclosed hx D hD hd

theorem high_at_point {Y Z : Scheme.{u}} {L : Y.Modules} [L.IsLineBundle] {k r : ℕ}
    (j : Z ⟶ (space L k r).left) (b : ℕ)
    {U A : Y.Opens} {x : Γ(L,U)} (h : IsFrame L U x) (a : A ≤ U)
    (ha : IsAffineOpen A) (z : Z) (hz : (j ≫ (space L k r).hom) z ∈ A)
    (h0 : ∀ q : Fin k, b < q.val + 1 → ∀ I : Fin (k.factorial / (q.val+1)) → Fin r,
      Block.component q I j = 0) (q : Fin k) (hb : b < q.val + 1) (i : Fin r) :
    variableSection k r h a q i ∈
      ((Scheme.relativeProj.affineIso (algebra L k r) ⟨A,ha⟩).hom
        ⟨j z,hz⟩).asHomogeneousIdeal :=
  Block.high j b h a ha z hz h0 q hb i

#check high_at_point
#check cutoff_horizontal_expanded
#check Cone.Data.truncated_curve
#print axioms Ambient.Block.Cut
#print axioms Ambient.Block.high
#print axioms Cone.Data.truncated_curve
#print axioms high_at_point
#print axioms cutoff_horizontal_expanded
end
end RationalCurves
