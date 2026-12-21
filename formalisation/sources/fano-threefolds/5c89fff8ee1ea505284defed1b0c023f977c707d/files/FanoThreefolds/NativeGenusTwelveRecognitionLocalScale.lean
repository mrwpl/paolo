import FanoThreefolds.NativeGenusTwelveRecognitionChartFrames
import FanoThreefolds.NativeGenusTwelveRecognitionVolumeReadings

/-! Local determinant factors on the intrinsic source. The chosen three
coordinate rows are allowed to vary. No individual choice has to generate
the canonical bundle on an entire affine chart. -/

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial Stacks.ProjectiveChart
open Stacks.SheafOfModules
open FanoThreefolds.PanelE.GenusNine.Adjacent (pulledTwist twistBasis)
open Stacks.AlgebraicGeometry.AffineDifferentials (sectionsDerivation d_appLE_eq_zero)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Chart
noncomputable section
open GenusTwelve (Column ChartVars Net mapNet universalFrame position)
open GenusTwelve.Family (total embed)
open Augmented Pivot
attribute [local instance] MvPolynomial.gradedAlgebra

section Comparison
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

def Spans (x : Slots → M) (ω : M [⋀^Three]→ₗ[R] R) : Prop :=
  Submodule.span R (Set.range fun v : Three → Slots => ω (x ∘ v)) = ⊤

def Factors (F : Matrix Constraints Slots R) (x : Slots → M)
    (ω : M [⋀^Three]→ₗ[R] R) (a : R) : Prop :=
  ∀ v : Three → Slots, delta indexOrder F (tests R v) = a * ω (x ∘ v)

theorem extend_tests [IsDomain R] (F : Matrix Constraints Slots R) (x : Slots → M)
    (ω : M [⋀^Three]→ₗ[R] R) (a : R) (zero : act F x = 0)
    (span : Spans x ω) (valid : Factors F x ω a) (V : Matrix Three Slots R) :
    delta indexOrder F V = a * ω (act V x) := by
  obtain ⟨b,hb⟩ := scale indexOrder F x zero ω span
  have eq : a = b := by
    refine scalar_ext (fun v : Three → Slots => ω (x ∘ v)) span ?_
    intro v
    exact (valid v).symm.trans ((hb (tests R v)).trans (by rw [act_tests]))
  rw [eq,hb]

theorem compare_scalars [IsDomain R] (F G : Matrix Constraints Slots R)
    (x y : Slots → M) (ω η : M [⋀^Three]→ₗ[R] R) (a b : R)
    (zero : act F x = 0) (sx : Spans x ω) (sy : Spans y η)
    (va : Factors F x ω a) (vb : Factors G y η b)
    (L : Matrix Slots Slots R) (z : Rˣ)
    (applyL : act L x = y) (forms : ∀ t, ω t = z.val * η t)
    (change : ∀ V, delta indexOrder F (V * L) = z.val * delta indexOrder G V) :
    a = b := by
  refine scalar_ext (fun v : Three → Slots => η (y ∘ v)) sy ?_
  intro v
  apply z.isUnit.mul_right_inj.mp
  have h := change (tests R v)
  rw [extend_tests F x ω a zero sx va,act_mul,applyL,act_tests,forms,vb v] at h
  rw [mul_left_comm]
  exact h

end Comparison

variable {k : Type u} [Field k] {Y : Scheme.{u}} (B : Net k) (g : Y ⟶ total B)

abbrev twist := pulledTwist (ambient B g) (-1)
abbrev trivialization := Volume.omega (base B g) ≅ twist B g
abbrev dx {U : Y.Opens} (X : FrameM Γ(Y,U)) : Slots → Γ(Volume.cotangent (base B g),U) :=
  Volume.d (base B g) ∘ Pivot.flat X

theorem read_d_coeff (q : Column) (c : k) :
    Volume.d (base B g) (coeff B g q c) = 0 := by
  rw [read_coeff,chartPresentation_C]
  exact d_appLE_eq_zero (base B g) _ (Scheme.Hom.universalRelativeDerivation (base B g))
    ⊤ (cell B g q) le_top _

theorem d_coeff_res {U : Y.Opens} (q : Column) (h : U ≤ cell B g q) (c : k) :
    Volume.d (base B g) (PanelB.resRing h (coeff B g q c)) = 0 := by
  have eq := (Scheme.Hom.universalRelativeDerivation (base B g)).d_map (homOfLE h).op
    (coeff B g q c)
  exact eq.trans ((congrArg ((Volume.cotangent (base B g)).val.map (homOfLE h).op)
    (read_d_coeff B g q c)).trans (map_zero _))

theorem system_zero {U : Y.Opens} (q : Column) (h : U ≤ cell B g q) :
    act (system (mapNet (PanelB.resRing h) (forms B g q)) ((frame B g q).map (PanelB.resRing h)) q)
      (dx B g ((frame B g q).map (PanelB.resRing h))) = 0 := by
  let s := base B g
  let f := s.appLE ⊤ U le_top
  letI := f.hom.toAlgebra
  letI := Module.compHom (Γ(Volume.cotangent s,U)) f.hom
  let δ : Derivation Γ(Spec (.of k),⊤) Γ(Y,U) Γ(Volume.cotangent s,U) :=
    sectionsDerivation s ⊤ U le_top
  refine system_differential δ _ _ q (fun t i j => d_coeff_res B g q h (B t i j)) ?_
    ((normalized_iff _ _).mp ((normalized B g q).map _))
  rw [values_map,isotropic]
  funext i
  exact map_zero _

theorem chart_zero (q : Column) :
    act (system (forms B g q) (frame B g q) q) (dx B g (frame B g q)) = 0 := by
  let s := base B g
  let f := s.appLE ⊤ (cell B g q) le_top
  letI := f.hom.toAlgebra
  letI := Module.compHom (Γ(Volume.cotangent s,cell B g q)) f.hom
  let δ : Derivation Γ(Spec (.of k),⊤) Γ(Y,cell B g q) Γ(Volume.cotangent s,cell B g q) :=
    sectionsDerivation s ⊤ (cell B g q) le_top
  exact system_differential δ _ _ q (fun t i j => read_d_coeff B g q (B t i j))
    (isotropic B g q) ((normalized_iff _ _).mp (normalized B g q))

theorem affine [IsClosedImmersion g] (q : Column) : IsAffineOpen (cell B g q) := by
  letI : IsClosedImmersion (ambient B g) := inferInstanceAs (IsClosedImmersion (g ≫ embed B))
  exact isAffineOpen_subschemeChart (ambient B g) (position q)

theorem affine_overlap [IsClosedImmersion g] (q r : Column) : IsAffineOpen (overlap B g q r) := by
  unfold overlap cell
  rw [PointProjAtlas.overlap_eq_basicOpen]
  exact (affine B g q).basicOpen _

theorem d_span [IsClosedImmersion g] (q : Column) :
    Submodule.span Γ(Y,cell B g q) (Set.range (dx B g (frame B g q))) = ⊤ := by
  let s := base B g
  let f := s.appLE ⊤ (cell B g q) le_top
  letI := f.hom.toAlgebra
  letI := Module.compHom (Γ(Volume.cotangent s,cell B g q)) f.hom
  let δ : Derivation Γ(Spec (.of k),⊤) Γ(Y,cell B g q) Γ(Volume.cotangent s,cell B g q) :=
    sectionsDerivation s ⊤ (cell B g q) le_top
  have sp := Volume.d_span s (affine B g q) (isAffineOpen_top (Spec (.of k))) le_top
  refine Volume.span_of_variables δ sp (polynomialMap B g q) (onto B g q) (read_d_coeff B g q)
    (Pivot.flat (frame B g q)) ?_
  rintro ⟨⟨⟨j,hj⟩,i⟩⟩
  refine ⟨(i,j),?_⟩
  change _ = polynomialMap B g q (universalFrame k q i j)
  rw [universalFrame,Grassmannian.chartMatrix_apply_of_notMem (k := 4) (n := 7) q _ _ hj]

variable [IsClosedImmersion g] (e : trivialization B g)

abbrev basis (q : Column) := twistBasis (ambient B g) (-1) (position q)
abbrev localForm (q : Column) :=
  Volume.alt (base B g) (affine B g q) (Volume.scalar e (basis B g q))

theorem generators (q : Column) : Spans (dx B g (frame B g q)) (localForm B g e q) :=
  Volume.alt_span (base B g) (affine B g q) (Volume.scalar e (basis B g q))
    _ (d_span B g q)

def Valid (q : Column) (a : Γ(Y,cell B g q)) : Prop :=
  Factors (system (forms B g q) (frame B g q) q) (dx B g (frame B g q)) (localForm B g e q) a

theorem exists_local [IsIntegral Y] (q : Column) : ∃ a, Valid B g e q a := by
  by_cases hn : Nonempty (cell B g q)
  · letI := hn
    obtain ⟨a,ha⟩ := scale indexOrder _ _ (chart_zero B g q) (localForm B g e q) (generators B g e q)
    exact ⟨a,fun v => (ha (tests _ v)).trans (by rw [act_tests])⟩
  · have eq : cell B g q = ⊥ := le_bot_iff.mp fun y hy => (hn ⟨⟨y,hy⟩⟩).elim
    letI : Subsingleton Γ(Y,cell B g q) :=
      CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty eq)
    exact ⟨0,fun _ => Subsingleton.elim _ _⟩

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Chart
