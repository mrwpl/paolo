import FanoThreefolds.NativeGenusBoundTangentCentre

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas

universe u
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
open Projection

attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {n : ℕ} (a : Fin (n+1)) (x : Fin (n+1) → k)

def differenceForm (t : Fin (n+1)) : polyGrading k n 1 :=
  ⟨X t - X a * C (x t), (isHomogeneous_X k t).sub
    ((isHomogeneous_X k a).mul (isHomogeneous_C _ (x t)))⟩

theorem difference_value {R : Type u} [CommRing R] [Algebra k R] (y : Fin (n+1) → R)
    (t : Fin (n+1)) :
    aeval y (differenceForm a x t).val = y t - y a * algebraMap k R (x t) := by
  change aeval y (X t - X a * C (x t)) = _
  rw [map_sub,map_mul,aeval_X,aeval_X,aeval_C]

/-- In the quotient by the centred linear forms every homogeneous
equation is evaluated on a scalar multiple of the marked vector. -/
private theorem homogeneous_mem_differences {R : Type u} [CommRing R] [Algebra k R]
    (y : Fin (n+1) → R) {d : ℕ} (G : polyGrading k n d) (van : aeval x G.val = 0) :
    aeval y G.val ∈ Ideal.span (Set.range (fun i => y i - y a * algebraMap k R (x i))) := by
  let I := Ideal.span (Set.range (fun i => y i - y a * algebraMap k R (x i)))
  let φ : R →ₐ[k] R ⧸ I := Ideal.Quotient.mkₐ k I
  have factor : (fun i => φ (y i)) = (fun i => φ (y a) * algebraMap k (R ⧸ I) (x i)) := by
    funext i
    have h : φ (y i - y a * algebraMap k R (x i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    rw [map_sub,map_mul,φ.commutes] at h
    exact sub_eq_zero.mp h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ (aeval y G.val) = 0
  rw [comp_aeval_apply,factor]
  have scale : aeval (fun i => φ (y a) * algebraMap k (R ⧸ I) (x i)) G.val =
      φ (y a)^d * aeval (fun i => algebraMap k (R ⧸ I) (x i)) G.val :=
    Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
      (algebraMap k (R ⧸ I)) _ _ G.property
  have zero : aeval (fun i => algebraMap k (R ⧸ I) (x i)) G.val = 0 :=
    (comp_aeval_apply x (Algebra.ofId k (R ⧸ I)) G.val).symm.trans
      ((congrArg (algebraMap k (R ⧸ I)) van).trans (map_zero _))
  rw [scale,zero,mul_zero]

variable {Y : Scheme.{u}} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    [IsClosedImmersion j] (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p]

private theorem restrict_reflects_zero {T : Scheme.{u}} {U : T.Opens}
    (h : ⊤ ≤ U) (r : Γ(T,U)) : T.presheaf.map (homOfLE h).op r = 0 ↔ r = 0 := by
  letI : IsIso (homOfLE h) := ⟨⟨homOfLE le_top,Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩
  exact map_eq_zero_iff (T.presheaf.map (homOfLE h).op).hom
    (ConcreteCategory.bijective_of_isIso (T.presheaf.map (homOfLE h).op)).1

private theorem evaluate_coefficient (s : Y ⟶ Spec (.of k)) (face : p ≫ s = 𝟙 _)
    (U : Y.Opens) (inside : ⊤ ≤ p ⁻¹ᵁ U) (c : k) :
    (p.appLE U ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom ((openCoeffHom s U).hom c) = c := by
  let e := Scheme.ΓSpecIso (.of k)
  have tri : s.appLE ⊤ U le_top ≫ p.appLE U ⊤ inside = (p ≫ s).appTop :=
    (Scheme.Hom.appLE_comp_appLE p s ⊤ U ⊤ le_top inside).trans
      (appLE_top_top_eq_appTop (p ≫ s) (by simp))
  have eq : openCoeffHom s U ≫ p.appLE U ⊤ inside ≫ e.hom = 𝟙 (CommRingCat.of k) := by
    calc
      _ = e.inv ≫ (s.appLE ⊤ U le_top ≫ p.appLE U ⊤ inside) ≫ e.hom := by
        simp only [openCoeffHom,e,Category.assoc]
      _ = 𝟙 _ := by rw [tri,face]; simp
  exact ConcreteCategory.congr_hom eq c

private theorem evaluate_zero_iff (U : Y.Opens) (inside : ⊤ ≤ p ⁻¹ᵁ U) (r : Γ(Y,U)) :
    (p.appLE U ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom r = 0 ↔ p.app U r = 0 := by
  let e := Scheme.ΓSpecIso (.of k)
  exact (map_eq_zero_iff e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1).trans
    (restrict_reflects_zero inside (p.app U r))

set_option maxHeartbeats 400000 in
theorem point_presents (overk : p ≫ j ≫ projToSpecCoeff k n = 𝟙 _) (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart j a)
    (coord : ∀ t, (p.appLE (subschemeChart j a) ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
      (coordRatio j a t) = x t) :
    presents k ((p ≫ j) (genericPoint (Spec (.of k)))) x := by
  let U := subschemeChart j a
  letI : Nonempty (subschemeChart (p ≫ j) a) :=
    ⟨⟨genericPoint (Spec (.of k)),inside trivial⟩⟩
  let e := Scheme.ΓSpecIso (.of k)
  let τ : chart j a →+* k := (p.appLE U ⊤ inside ≫ e.hom).hom
  letI := chartAlgebra j a
  let φ : chart j a →ₐ[k] k :=
    { τ with commutes' := evaluate_coefficient p (j ≫ projToSpecCoeff k n) overk U inside }
  intro d F
  have value : φ (normalized j a F.val) = aeval x F.val := by
    rw [← evaluate_ratios,comp_aeval_apply,show (fun t => φ (coordRatio j a t)) = x from funext coord]
  rw [← value,← normalized_zero_iff (p ≫ j) a d F]
  exact evaluate_zero_iff p U inside (normalized j a F.val)

abbrev affineChart (z : Fin (n+1)) : Y.affineOpens :=
  ⟨subschemeChart j z,isAffineOpen_subschemeChart j z⟩

set_option maxHeartbeats 450000 in
/-- The scheme ideal of the actual rational section is generated on
every chart by all centred coordinates. The chart need not contain it. -/
theorem point_ideal (xa : x a = 1)
    (rep : presents k ((p ≫ j) (genericPoint (Spec (.of k)))) x)
    (z : Fin (n+1)) :
    letI := chartAlgebra j z
    p.ker.ideal (affineChart j z) = Ideal.span
      (Set.range (fun i => coordRatio j z i - coordRatio j z a * algebraMap k (chart j z) (x i))) := by
  letI := chartAlgebra j z
  rw [Scheme.Hom.ker_apply]
  let f := p ≫ j
  let η := genericPoint (Spec (.of k))
  let U := subschemeChart j z
  let idl := Ideal.span (Set.range (fun i =>
    coordRatio j z i - coordRatio j z a * algebraMap k (chart j z) (x i)))
  have van (d) (G : polyGrading k n d) (hit : aeval x G.val = 0) :
      normalized j z G.val ∈ RingHom.ker (p.app U).hom := by
    apply RingHom.mem_ker.mpr
    change normalized f z G.val = 0
    cases isEmpty_or_nonempty (subschemeChart f z) with
    | inl h =>
      letI : Subsingleton (chart f z) := by
        have empty : subschemeChart f z = ⊥ :=
          le_bot_iff.mp (fun w hw => (h.false ⟨w,hw⟩).elim)
        exact CommRingCat.subsingleton_of_isTerminal ((Spec (.of k)).sheaf.isTerminalOfEqEmpty empty)
      exact Subsingleton.elim _ _
    | inr h =>
      letI := h
      exact (normalized_zero_iff f z d G).mpr ((rep d G).mp hit)
  apply le_antisymm
  · intro r hr
    by_cases hz : x z = 0
    · have unit : (1 : chart j z) ∈ idl := by
        have mem := Ideal.subset_span (Set.mem_range_self (f := fun i =>
          coordRatio j z i - coordRatio j z a * algebraMap k (chart j z) (x i)) z)
        simpa only [idl,normalized_self,hz,map_zero,mul_zero,sub_zero] using! mem
      exact ((Ideal.eq_top_iff_one idl).mpr unit).ge (show r ∈ (⊤ : Ideal (chart j z)) from trivial)
    · let Xz : polyGrading k n 1 := ⟨X z,isHomogeneous_X k z⟩
      have hη : η ∈ subschemeChart f z := by
        change Xz.val ∉ (f η).asHomogeneousIdeal
        exact fun h => hz ((aeval_X x z).symm.trans ((rep 1 Xz).mpr h))
      letI : Nonempty (subschemeChart f z) := ⟨⟨η,hη⟩⟩
      obtain ⟨d,G,rfl⟩ := homogeneous_surjective j z r
      have zero : normalized f z G.val = 0 := RingHom.mem_ker.mp hr
      have atX := (rep d G).mpr ((normalized_zero_iff f z d G).mp zero)
      rw [← evaluate_ratios j z G.val]
      exact homogeneous_mem_differences a x (coordRatio j z) G atX
  · apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    have zero : aeval x (differenceForm a x t).val = 0 := by
      rw [difference_value,xa,one_mul,Algebra.algebraMap_self_apply,sub_self]
    have h := van 1 (differenceForm a x t) zero
    rw [← evaluate_ratios,difference_value] at h
    exact h

end
end FanoThreefolds.PanelE.GenusBound.GenericLine
