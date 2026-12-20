import FanoThreefolds.NativeGenusTwelveRecognitionLocalScale

/-! Gluing the Jacobian factors. The determinant of the pivot change
cancels the transition of the negative Plücker line on the source. -/

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.SheafOfModules
open FanoThreefolds.PanelB (resRing)
open FanoThreefolds.PanelE.GenusNine.Adjacent (twist_transition)
open Stacks.AlgebraicGeometry.AffineDifferentials (sectionsDerivation)
universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Chart
noncomputable section
open GenusTwelve (Column Net mapNet position)
open GenusTwelve.Family (total)
open Augmented Pivot
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {Y : Scheme.{u}} (B : Net k) (g : Y ⟶ total B)

abbrev shiftMatrix (q r : Column) :=
  shift q r (Xright B g q r) (transition B g q r)

private theorem tangent_change (q r : Column) :
    act (shiftMatrix B g q r) (dx B g (Xleft B g q r)) = dx B g (Xright B g q r) := by
  let s := base B g
  let W := overlap B g q r
  let f := s.appLE ⊤ W le_top
  letI := f.hom.toAlgebra
  letI := Module.compHom (Γ(Volume.cotangent s,W)) f.hom
  let δ : Derivation Γ(Spec (.of k),⊤) Γ(Y,W) Γ(Volume.cotangent s,W) :=
    sectionsDerivation s ⊤ W le_top
  let A := transition B g q r
  obtain ⟨inv,h⟩ := change_frame B g q r
  have inv' : Xleft B g q r = A⁻¹ * Xright B g q r := by
    calc
      _ = (A⁻¹ * A) * Xleft B g q r := by rw [show A⁻¹ * A = 1 from inv,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc,← show Xright B g q r = A * Xleft B g q r from h]
  exact shift_diff δ q r (Xleft B g q r) (Xright B g q r) A A⁻¹
    ((normalized_iff _ _).mp ((normalized B g q).map _)) (normalized_right B g q r) h inv'

private theorem determinant_change (q r : Column) (V : Matrix Three Slots Γ(Y,overlap B g q r)) :
    delta indexOrder (system (mapNet (left B g q r) (forms B g q)) (Xleft B g q r) q)
        (V * shiftMatrix B g q r) =
      (factor B g q r).val * delta indexOrder (system (common B g q r) (Xright B g q r) r) V := by
  rw [common_eq,← transition_det]
  obtain ⟨inv,h⟩ := change_frame B g q r
  exact transform (common B g q r) (Xleft B g q r) (Xright B g q r) q r
    (transition B g q r) (transition B g q r)⁻¹ inv rfl (normalized_right B g q r)
    h (common_isotropic B g q r) V

variable [IsClosedImmersion g] (e : trivialization B g)

section Restrict
variable (q : Column) {U : Y.Opens} (h : U ≤ cell B g q) (aff : IsAffineOpen U)

abbrev resForm := Volume.alt (base B g) aff
  (Volume.scalar e (generatorRestrict (twist B g) h (basis B g q)))

theorem restrict_reading (v : Three → Slots) :
    resRing h (localForm B g e q (dx B g (frame B g q) ∘ v)) =
      resForm B g e q h aff (dx B g ((frame B g q).map (resRing h)) ∘ v) :=
  Volume.alt_res (base B g) e (affine B g q) aff h (basis B g q)
    (Pivot.flat (frame B g q) ∘ v)

theorem restrict_generators :
    Spans (dx B g ((frame B g q).map (resRing h))) (resForm B g e q h aff) := by
  let x := fun v : Three → Slots => localForm B g e q (dx B g (frame B g q) ∘ v)
  have gen := Volume.span_map (resRing h) x (generators B g e q)
  have eq : resRing h ∘ x =
      fun v : Three → Slots => resForm B g e q h aff
        (dx B g ((frame B g q).map (resRing h)) ∘ v) :=
    funext (restrict_reading B g e q h aff)
  rw [eq] at gen
  exact gen

theorem restrict_valid (a : Γ(Y,cell B g q)) (va : Valid B g e q a) :
    Factors (system (mapNet (resRing h) (forms B g q)) ((frame B g q).map (resRing h)) q)
      (dx B g ((frame B g q).map (resRing h))) (resForm B g e q h aff) (resRing h a) := by
  intro v
  have eq := congrArg (resRing h) (va v)
  rw [delta_map,system_map,tests_map,map_mul,restrict_reading B g e q h aff] at eq
  exact eq

end Restrict

set_option maxRecDepth 4096 in
private theorem matching_nonempty [IsIntegral Y] (q r : Column) [Nonempty (overlap B g q r)]
    (a : Γ(Y,cell B g q)) (b : Γ(Y,cell B g r))
    (va : Valid B g e q a) (vb : Valid B g e r b) :
    left B g q r a = right B g q r b := by
  let W := overlap B g q r
  have h : W ≤ cell B g q := inf_le_left
  have h' : W ≤ cell B g r := inf_le_right
  have aff : IsAffineOpen W := affine_overlap B g q r
  refine compare_scalars (system (mapNet (left B g q r) (forms B g q)) (Xleft B g q r) q)
    (system (common B g q r) (Xright B g q r) r)
    (dx B g (Xleft B g q r)) (dx B g (Xright B g q r))
    (resForm B g e q h aff) (resForm B g e r h' aff)
    (left B g q r a) (right B g q r b)
    (system_zero B g q h)
    (restrict_generators B g e q h aff) (restrict_generators B g e r h' aff)
    (restrict_valid B g e q h aff a va) (restrict_valid B g e r h' aff b vb)
    (shiftMatrix B g q r) (factor B g q r)
    (tangent_change B g q r) ?_ (determinant_change B g q r)
  let P : GeneratorSections Y.toRingedSpace (twist B g) W :=
    generatorRestrict (twist B g) h (basis B g q)
  let Q : GeneratorSections Y.toRingedSpace (twist B g) W :=
    generatorRestrict (twist B g) h' (basis B g r)
  let t : Γ(Y,W)ˣ := factor B g q r
  have rel := twist_transition (ambient B g) (position q) (position r) (-1)
  have compare := Volume.alt_change (Y := Y) (U := W) (T := twist B g)
    (base B g) e aff P Q t rel
  intro x
  change Volume.alt (base B g) aff (Volume.scalar e P) x =
    t.val * Volume.alt (base B g) aff (Volume.scalar e Q) x
  exact compare x

theorem matching [IsIntegral Y] (q r : Column) (a : Γ(Y,cell B g q)) (b : Γ(Y,cell B g r))
    (va : Valid B g e q a) (vb : Valid B g e r b) :
    left B g q r a = right B g q r b := by
  by_cases hn : Nonempty (overlap B g q r)
  · letI := hn
    exact matching_nonempty B g e q r a b va vb
  · have eq : overlap B g q r = ⊥ := le_bot_iff.mp fun y hy => (hn ⟨⟨y,hy⟩⟩).elim
    letI : Subsingleton Γ(Y,overlap B g q r) :=
      CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty eq)
    exact Subsingleton.elim _ _

abbrev fromTop (q : Column) := resRing (le_top : cell B g q ≤ ⊤)

theorem global_factor [IsIntegral Y] :
    ∃ a : Γ(Y,⊤), ∀ q, Valid B g e q (fromTop B g q a) := by
  choose v hv using exists_local B g e
  have comp : TopCat.Presheaf.IsCompatible Y.sheaf.obj (cell B g) v :=
    fun q r => matching B g e q r (v q) (v r) (hv q) (hv r)
  have cover : (⊤ : Y.Opens) ≤ iSup (cell B g) :=
    (GenusTwelve.chart_cover (ambient B g)).ge
  obtain ⟨a,ha,-⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf (cell B g) ⊤
    (fun q => homOfLE (le_top : cell B g q ≤ ⊤)) cover v comp
  refine ⟨a,fun q => ?_⟩
  have eq : fromTop B g q a = v q := ha q
  exact eq.symm ▸ hv q

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Chart
