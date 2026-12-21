import FanoThreefolds.NativeGenusBoundProductGeometry
import FanoThreefolds.NativeGenusBoundJetExact
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GeometricGenusNormalizationBound
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch

/-! Section counts on a ruled surface. A Cartier fibre of the second
projection is the original genus-zero curve. Subtracting this fibre
costs at most twice the first coefficient plus one. The estimate is
exact whenever the successive first cohomology groups vanish. -/

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open DelPezzo (IsSmoothProjectiveIntegralSurface)
open FanoThreefolds.PanelB.DegreeBound.HighDegree (pairing_with_cartier_curve)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag Point

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {T S Z : Scheme.{u}}

/-- The section estimate and its sharpness under the vanishing used later. -/
def ScrollRanks (s : S ⟶ Spec (.of k)) (h b : S.picardGroup) : Prop :=
  ∀ (a : ℤ), 0 ≤ a → ∀ r : ℕ,
    let c := fun j : ℕ => a • h + (j : ℤ) • b
    sections s (c r) ≤ (2*a+1)*((r : ℤ)+1) ∧
    ((∀ j : ℕ, j < r → Subsingleton (cohomologyOverField k s (picardRep (c j)) 1)) →
      sections s (c r) = (2*a+1)*((r : ℤ)+1))

private theorem pull_rank (t : T ⟶ Spec (.of k)) (p : S ⟶ T) [IsProper (p ≫ t)]
    (i : Z ⟶ S) [IsIso (i ≫ p)] (a : T.picardGroup) :
    sections t a ≤ sections (p ≫ t) (schemePullbackClassHom p a) := by
  obtain ⟨L,hl,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq T.presheaf T.ringCatIsSheaf a
  let M : T.Modules := L
  letI invM : Stacks.Ample.IsInvertibleModule T M := hl.toAlgebraicGeometry
  let N := (Scheme.Modules.pullback p).obj M
  letI : Stacks.Ample.IsInvertibleModule S N := isInvertible_pullbackObj p M
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (p ≫ t) N
  letI : FiniteDimensional k (globalSectionsOverField k (p ≫ t) N) :=
    recognitionSectionsFinite _ N
  letI : IsIso (i ≫ p).c := PresheafedSpace.c_isIso_of_iso (i ≫ p).toPshHom
  have bij : Function.Bijective (recognitionRestriction t M (i ≫ p)) :=
    Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c (i ≫ p) M
  have inj : Function.Injective (recognitionRestriction t M p) := by
    intro x y h
    apply bij.injective
    apply Scheme.Modules.inv_app_injective ((Scheme.Modules.pullbackComp i p).app M) (op ⊤)
    exact (pullbackSectionTop_comp i p M x).trans
      ((congrArg (pullbackSectionTop i N) h).trans (pullbackSectionTop_comp i p M y).symm)
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  refine (sections_global t M hl).le.trans (le_trans ?_
    (sections_pullback t p M (inv := invM)).symm.le)
  rw [← finrank_globalSectionsOverField]
  exact_mod_cast rank

variable [IsAlgClosed k]

private theorem ruling_count (s : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface s)
    (D : S.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (d : topologicalKrullDim D.subscheme = 1) (g : genus (D.subschemeι ≫ s) = 0)
    (a : S.picardGroup) (nonneg : 0 ≤ DelPezzo.CubicPicard.form s surf a (picardClass D)) :
    sections (D.subschemeι ≫ s) (schemePullbackClassHom D.subschemeι a) =
      DelPezzo.CubicPicard.form s surf a (picardClass D) + 1 := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  let u := D.subschemeι ≫ s
  letI : IsProper u := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ u.appTop) :=
    fixedConstants_iso u (recognitionConstantRank u)
  obtain ⟨L,hl,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq S.presheaf S.ringCatIsSheaf a
  letI inv := hl.toAlgebraicGeometry
  let M : S.Modules := L
  let N := (Scheme.Modules.pullback D.subschemeι).obj M
  change 0 ≤ DelPezzo.CubicPicard.form s surf (S.picardClass L inv) (picardClass D) at nonneg
  change sections u (schemePullbackClassHom D.subschemeι (S.picardClass L inv)) =
    DelPezzo.CubicPicard.form s surf (S.picardClass L inv) (picardClass D) + 1
  have eq := pairing_with_cartier_curve s surf D d.le L
  rw [eq] at nonneg
  rw [eq]
  refine (sections_pullback s D.subschemeι M (inv := inv)).trans ?_
  refine le_antisymm (curve_bound u d N nonneg) ?_
  have rr := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k u d.le N
  change genus u = 0 at g
  rw [g,Nat.cast_zero,sub_zero] at rr
  exact rr.symm.le.trans (sub_le_self _ (by positivity))

private theorem ruling_induction (s : S ⟶ Spec (.of k)) [IsProper s]
    (D : S.IdealSheafData) [IsEffectiveCartierDivisor D] (x : S.picardGroup) (d : ℤ)
    (start : sections s x = d)
    (count : ∀ j : ℕ, sections (D.subschemeι ≫ s)
      (schemePullbackClassHom D.subschemeι (x + (j : ℤ) • picardClass D)) = d)
    (r : ℕ) :
    let c := fun j : ℕ => x + (j : ℤ) • picardClass D
    sections s (c r) ≤ d*((r : ℤ)+1) ∧
    ((∀ j : ℕ, j < r → Subsingleton (cohomologyOverField k s (picardRep (c j)) 1)) →
      sections s (c r) = d*((r : ℤ)+1)) := by
  intro c
  induction r with
  | zero => simp [c,start]
  | succ r ih =>
    have pred : c (r+1) - picardClass D = c r := by
      simp only [c,Nat.cast_add,Nat.cast_one,add_smul,one_smul,← add_assoc,add_sub_cancel_right]
    have inc : d*(((r+1 : ℕ) : ℤ)+1) = d*((r : ℤ)+1)+d := by push_cast; ring
    rw [inc]
    constructor
    · have h := subtract_cartier s D (c (r+1))
      rw [pred] at h
      exact h.trans (add_le_add ih.1 (count (r+1)).le)
    · intro van
      have last : Subsingleton (cohomologyOverField k s (picardRep (c (r+1) - picardClass D)) 1) := by
        rw [pred]
        exact van r (Nat.lt_succ_self _)
      have h := exact_subtract_cartier s D (c (r+1)) last
      rw [pred] at h
      exact h.trans (congrArg₂ (· + ·) (ih.2 (fun j hj => van j (Nat.lt_succ_of_lt hj))) (count (r+1)))

private theorem ruling_start (t : T ⟶ Spec (.of k)) [IsProper t]
    (p : S ⟶ T) [IsProper (p ≫ t)]
    (D : S.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIso (D.subschemeι ≫ p)]
    (a : T.picardGroup) (empty : sections (p ≫ t) (schemePullbackClassHom p a - picardClass D) ≤ 0) :
    sections (p ≫ t) (schemePullbackClassHom p a) =
      sections (D.subschemeι ≫ p ≫ t) (schemePullbackClassHom D.subschemeι (schemePullbackClassHom p a)) := by
  refine le_antisymm ((subtract_cartier (p ≫ t) D _).trans (add_le_of_nonpos_left empty)) ?_
  rw [pull_comp,← Category.assoc,sections_iso]
  exact pull_rank t p D.subschemeι a

set_option maxHeartbeats 500000 in
theorem scroll_ranks_of_fibre (t : T ⟶ Spec (.of k)) [IsProper t] [IsIntegral T]
    (dt : topologicalKrullDim T = 1) (g : genus t = 0)
    (p : S ⟶ T) (surf : IsSmoothProjectiveIntegralSurface (p ≫ t))
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L] (amp : Scheme.Modules.IsAmple T L)
    (D : S.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIso (D.subschemeι ≫ p)] :
    let B := DelPezzo.CubicPicard.form (p ≫ t) surf
    let x := schemePullbackClassHom p (pointLineClass L)
    let b := picardClass D
    B x x = 0 → B x b = 2 → B b b = 0 → ScrollRanks (p ≫ t) x b := by
  intro B x b xx xb bb
  let s := p ≫ t
  letI : IsIntegral S := surf.1.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  letI : Nonempty D.subscheme := ⟨inv (D.subschemeι ≫ p) (genericPoint T)⟩
  letI : IsIntegral D.subscheme := isIntegral_of_isOpenImmersion (D.subschemeι ≫ p)
  have d : topologicalKrullDim D.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (D.subschemeι ≫ p).homeomorph.isHomeomorph).trans dt
  have gen : genus (D.subschemeι ≫ s) = 0 := by
    dsimp only [s]
    rw [← Category.assoc]
    exact (genus_comp_iso_eq k t (asIso (D.subschemeι ≫ p))).trans g
  have sym (y z : S.picardGroup) : B y z = B z y := DelPezzo.surfacePicardForm_comm s surf.2.2.le y z
  intro a ha
  have neg : B (a • x-b) x < 0 := by
    rw [sym,map_sub,map_zsmul,xx,xb,smul_eq_mul]
    omega
  have empty : sections s (a • x-b) ≤ 0 := no_sections_of_negative s surf.2.2 t p rfl L amp _ neg
  have count (j : ℕ) : sections (D.subschemeι ≫ s)
      (schemePullbackClassHom D.subschemeι (a • x + (j : ℤ) • b)) = 2*a+1 := by
    have deg : B (a • x + (j : ℤ) • b) b = 2*a := by
      rw [sym,map_add,map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul,sym b x,xb,bb]
      ring
    exact (ruling_count s surf D d gen _ (show 0 ≤ B (a • x + (j : ℤ) • b) b by rw [deg]; omega)).trans
      (congrArg (· + 1) deg)
  have eq : schemePullbackClassHom p (a • pointLineClass L) = a • x := map_zsmul _ _ _
  have init := ruling_start t p D (a • pointLineClass L) (by rw [eq]; exact empty)
  rw [eq] at init
  have start : sections s (a • x) = 2*a+1 := init.trans
    (by simpa only [Nat.cast_zero,zero_smul,add_zero] using count 0)
  intro r
  exact ruling_induction s D (a • x) (2*a+1) start count r

/-- Apply the fibre calculation to any conic times the projective line,
without choosing a parametrization of the conic. -/
theorem line_product_ranks
    (t : T ⟶ Spec (.of k)) [IsProper t] [vt : IsProjectiveVariety k t] [Smooth t]
    (dt : topologicalKrullDim T = 1) (g : genus t = 0)
    (p : S ⟶ T) (r : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (sq : IsPullback p r t (projToSpecCoeff k 1))
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L] (amp : Scheme.Modules.IsAmple T L)
    (deg : invertibleCurveDegree k t dt.le L = 2) :
    ScrollRanks (p ≫ t) (schemePullbackClassHom p (pointLineClass L))
      (schemePullbackClassHom r (pointLineClass (X := AlgebraicGeometry.Proj (polyGrading k 1))
        (twistingSheaf (polyGrading k 1) 1))) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let q := projToSpecCoeff k 1
  letI : IsProper q := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  letI : IsIntegral T := vt.toIsVariety.toIsIntegral
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  have d : topologicalKrullDim P = 1 := PanelG.RegularCut.polynomialProj_dimension k 1
  let M : P.Modules := twistingSheaf (polyGrading k 1) 1
  let F : polyGrading k 1 1 := ⟨MvPolynomial.X 0,MvPolynomial.isHomogeneous_X k 0⟩
  let v : Γ(M,⊤) := degreeSection (polyGrading k 1) 1 F
  have nz : v ≠ 0 := Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 1 1 F
    (MvPolynomial.X_ne_zero _)
  obtain ⟨surf,xx,xb,bb,_⟩ := line_product_invariants t dt p r sq L amp deg
  obtain ⟨D,cart,cls,sec⟩ := product_section t q d p r sq M (line_degree k) v nz
  letI := cart
  letI := sec
  change picardClass D = schemePullbackClassHom r (pointLineClass M) at cls
  change ScrollRanks (p ≫ t) _ (schemePullbackClassHom r (pointLineClass M))
  rw [← cls]
  exact scroll_ranks_of_fibre t dt g p surf L amp D xx (by rw [cls]; exact xb)
    (by rw [cls]; exact bb)

end FanoThreefolds.PanelE.GenusBound.Conic
