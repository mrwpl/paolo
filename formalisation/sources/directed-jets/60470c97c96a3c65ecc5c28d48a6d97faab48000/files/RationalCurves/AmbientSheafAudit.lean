import RationalCurves.AmbientComparison

/-! Check the epimorphism using the direct sum of the pulled line,
the tensor presheaf and the written coefficient ideal. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

open Jets Cone
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r : ℕ}


open MvPolynomial

variable {d} {k n : ℕ} [NeZero k] {Y : Scheme.{u}} (l : Y ⟶ X)
  (P : d.Param n r k) {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.patch.c.base)

def ambientIdealWritten :
    Ideal (MvPolynomial (Fin k × Fin (d.N+1)) Γ(Y,A)) :=
  let α := (l.appLE P.patch.c.base A a).hom
  let z := raw k (fun j => α (P.patch.c.σ (P.patch.w j)))
  let scalarBase := (C : Γ(Y,A) →+* Parameters k (Fin (d.N+1)) Γ(Y,A)).comp
    (α.comp (fieldOn K P.patch.c.base))
  Ideal.span (Set.range (Sum.elim
    (fun a : d.equations.ι × Fin (k+1) =>
      term (eval₂Hom (((reduce (k+1)).comp Polynomial.C).comp scalarBase) z (d.equations.F a.1)) a.2)
    (fun b : Fin d.system.count × Fin k =>
      term (∑ j, eval₂Hom (((reduce k).comp Polynomial.C).comp scalarBase)
        (fun l => cut (Nat.le_succ k) (z l)) ((d.system.polynomial b.1).coeff j) *
        reduce k (Polynomial.derivative (rep (z j)))) b.2)))

theorem ambientIdealWritten_eq :
    ambientIdealWritten l P a = (P.patch.family.base (P.coeffs l a)).ideal k := by
  dsimp only [ambientIdealWritten,Family.ideal]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext z
  rcases z with (⟨_,_⟩|⟨_,_⟩) <;> rfl

open CategoryTheory.Limits

variable [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (hl : ∀ y : Y, l y ∈ Pfaffian.splitOpen i r) (m : ℕ)

theorem ambient_epi_checked :
    Epi (show (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
      ((Weights.jet k).tensorPresheaf
        (⨁ fun _ : Fin (d.N+1) => (Scheme.Modules.pullback l).obj (M d.e)) (d.N+1) m) ⟶
      (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
        (d.cocycle n hc r k l hl m).system from d.fromAmbient n hc r k l hl m) :=
  d.fromAmbient_epi n hc r k l hl m

theorem ambient_zero_checked
    (s : Γ((Weights.jet k).weightedSheaf
      (⨁ fun _ : Fin (d.N+1) => (Scheme.Modules.pullback l).obj (M d.e)) (d.N+1) m,A)) :
    (d.fromAmbient n hc r k l hl m).app A s = 0 ↔
      ((Weights.jet k).chart m (Copies.frame (d.N+1) (P.frame l)) a s).val ∈ ambientIdealWritten l P a := by
  rw [ambientIdealWritten_eq]
  exact d.kernel_on n hc r k l hl m P a s

#check @Cone.Data.presentAmbient
#check @ambient_epi_checked
#check @ambient_zero_checked
#print axioms ambientIdealWritten
#print axioms ambientIdealWritten_eq
#print axioms ambient_epi_checked
#print axioms ambient_zero_checked
#print axioms copies
#print axioms Copies.projections
#print axioms Copies.coordinates
#print axioms Copies.coordinates_res
#print axioms Copies.basis
#print axioms Copies.frame
#print axioms Copies.coord_factor
#print axioms Copies.matrix
#print axioms Copies.scalar_substitution
#print axioms Weights.chart
#print axioms Weights.chart_res
#print axioms Weights.chart_change
#print axioms ScalarChanges.Presents.polynomial
#print axioms ScalarChanges.Presents.change
#print axioms ScalarChanges.Presents.localIso
#print axioms ScalarChanges.Presents.independent
#print axioms ScalarChanges.Presents.natural
#print axioms ScalarChanges.Presents.compareOnBasis
#print axioms ScalarChanges.Presents.compare
#print axioms ScalarChanges.Presents.compare_on
#print axioms Cone.Data.Param.generator
#print axioms Cone.Data.Param.frame
#print axioms Cone.Data.Param.generator_res
#print axioms Cone.Data.Param.generator_change
#print axioms Cone.Data.presentation
#print axioms Cone.Data.ambientBundle
#print axioms Cone.Data.presentAmbient
#print axioms Cone.Data.fromAmbient
#print axioms Cone.Data.fromAmbient_epi
#print axioms Cone.Data.kernel_on

end
end RationalCurves
