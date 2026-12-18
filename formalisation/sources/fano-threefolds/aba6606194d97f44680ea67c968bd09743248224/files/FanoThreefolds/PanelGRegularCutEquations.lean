import FanoThreefolds.PanelGRegularCutTarget
import Mathlib.Data.List.Induction
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth
import Mathlib.RingTheory.Localization.Ideal
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal

section
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u

namespace FanoThreefolds.PanelG.RegularCut
attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible

abbrev Form (k : Type u) [Field k] (N : ℕ) := Σ a : ℕ, polyGrading k N a

noncomputable def formsIdeal {k : Type u} [Field k] {N : ℕ} (ls : List (Form k N)) :
    (AlgebraicGeometry.Proj (polyGrading k N)).IdealSheafData :=
  ⨆ a ∈ ls, equationIdeal a.2

noncomputable def cutSection {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (f : Form k N) :
    (cutTwist j (f.1 : ℤ)).sections :=
  Stacks.SheafOfModules.sectionsOfTop _ (pullbackGlobalSections j
    (twistingSheaf (polyGrading k N) (f.1 : ℤ)) (degreeSection (polyGrading k N) f.1 f.2))

noncomputable abbrev cutIdeal {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (f : Form k N) :=
  zeroScheme X (cutTwist j (f.1 : ℤ)) ((cutSection j f).eval (op ⊤))

/-- A sequence of literal restricted equations. The source may be replaced only by
an isomorphism commuting with its map to the same polynomial projective space. -/
inductive CutTower (k : Type u) [Field k] (N : ℕ) :
    {X : Scheme.{u}} → (X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) → List (Form k N) → Prop where
  | nil : CutTower k N (𝟙 _) []
  | snoc {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)} {ls : List (Form k N)}
      (prev : CutTower k N j ls) (f : Form k N)
      (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property (cutSection j f)) :
      CutTower k N ((cutIdeal j f).subschemeι ≫ j) (ls ++ [f])
  | overIso {X Y : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
      {b : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N)} {ls : List (Form k N)}
      (prev : CutTower k N j ls) (e : Y ≅ X) (triangle : e.hom ≫ j = b) : CutTower k N b ls

end FanoThreefolds.PanelG.RegularCut
end

section
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelG.RegularCut

attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible

variable {k : Type u} [Field k] {N : ℕ}

@[simp] theorem formsIdeal_nil : formsIdeal ([] : List (Form k N)) = ⊥ := by simp [formsIdeal]

theorem formsIdeal_snoc (ls : List (Form k N)) (f : Form k N) :
    formsIdeal (ls ++ [f]) = formsIdeal ls ⊔ equationIdeal f.2 := by
  classical
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun ha => ?_
    rcases List.mem_append.mp ha with h | h
    · exact le_sup_of_le_left (le_iSup_of_le a (le_iSup_of_le h le_rfl))
    · obtain rfl := List.mem_singleton.mp h
      exact le_sup_right
  · refine sup_le (iSup_le fun a => iSup_le fun ha => ?_) ?_
    · exact le_iSup_of_le a (le_iSup_of_le (List.mem_append_left [f] ha) le_rfl)
    · exact le_iSup_of_le f (le_iSup_of_le (by simp : f ∈ ls ++ [f]) le_rfl)

theorem cutIdeal_eq_comap {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))
    (f : Form k N) : cutIdeal j f = (equationIdeal f.2).comap j := by
  let L := twistingSheaf (polyGrading k N) (f.1 : ℤ)
  let v := degreeSection (polyGrading k N) f.1 f.2
  have ev : (cutSection j f).eval (op ⊤) = pullbackGlobalSections j L v :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  change zeroScheme X (cutTwist j (f.1 : ℤ)) ((cutSection j f).eval (op ⊤)) = _
  rw [ev]
  exact Stacks.Divisors.zeroScheme_pullback j L v

theorem cutIdeal_comp_ker {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))
    [IsClosedImmersion j] (f : Form k N) :
    ((cutIdeal j f).subschemeι ≫ j).ker = j.ker ⊔ equationIdeal f.2 := by
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι,cutIdeal_eq_comap,
    Stacks.IdealSheaf.map_comap_of_isClosedImmersion,sup_comm]

theorem CutTower.closedImmersion {X : Scheme.{u}} {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)}
    {ls : List (Form k N)} (t : CutTower k N j ls) : IsClosedImmersion j := by
  induction t with
  | nil => infer_instance
  | snoc _ _ _ ih =>
    letI := ih
    infer_instance
  | overIso _ e triangle ih =>
    rw [← triangle]
    letI := ih
    infer_instance

theorem cutTower_of_same_kernel {X Y : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))
    (b : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion b]
    {ls : List (Form k N)} (h : CutTower k N j ls) (ker : j.ker = b.ker) : CutTower k N b ls := by
  letI : IsClosedImmersion j := h.closedImmersion
  let lift := IsClosedImmersion.lift j b ker.le
  letI : IsIso lift := IsClosedImmersion.isIso_lift j b ker
  exact h.overIso (asIso lift) (IsClosedImmersion.lift_fac _ _ _)

theorem regularPrefix {A : Type*} [CommRing A] (xs ys : List A)
    (reg : RingTheory.Sequence.IsRegular A (xs ++ ys)) : RingTheory.Sequence.IsRegular A xs := by
  refine ⟨((RingTheory.Sequence.isWeaklyRegular_append_iff A xs ys).1 reg.toIsWeaklyRegular).1,?_⟩
  intro ht
  apply reg.top_ne_smul
  refine le_antisymm ?_ le_top
  calc
    (⊤ : Submodule A A) = Ideal.ofList xs • ⊤ := ht
    _ ≤ Ideal.ofList (xs ++ ys) • ⊤ := by
      have h : Ideal.ofList xs ≤ Ideal.ofList (xs ++ ys) := by rw [Ideal.ofList_append]; exact le_sup_left
      gcongr

/-- The scheme-theoretic common zero set acquires the actual Cartier tower once the
polynomial-sequence comparison on each prefix is available. -/
theorem cutTower_of_prefix_regular
    (nextRegular : ∀ (xs : List (Form k N)) (f : Form k N),
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
        ((xs ++ [f]).map fun a => (a.2 : MvPolynomial (Fin (N+1)) k)) →
      IsRegularSection (formsIdeal xs).subscheme.sheaf.obj (formsIdeal xs).subscheme.ringCatSheaf.property
        (cutSection (formsIdeal xs).subschemeι f))
    (ls : List (Form k N))
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      (ls.map fun a => (a.2 : MvPolynomial (Fin (N+1)) k))) :
    CutTower k N (formsIdeal ls).subschemeι ls := by
  induction ls using List.reverseRec with
  | nil =>
    apply cutTower_of_same_kernel (𝟙 _) _ (CutTower.nil (k := k) (N := N))
    rw [Scheme.Hom.ker_eq_bot_of_isIso,Scheme.IdealSheafData.ker_subschemeι,formsIdeal_nil]
  | append_singleton xs f ih =>
    let v : Form k N → MvPolynomial (Fin (N+1)) k := fun a => a.2
    have prev : RingTheory.Sequence.IsRegular _ (xs.map v) :=
      regularPrefix (xs.map v) ([f].map v) (by simpa only [List.map_append,v] using reg)
    have step := CutTower.snoc (ih prev) f (nextRegular xs f reg)
    apply cutTower_of_same_kernel _ _ step
    rw [cutIdeal_comp_ker,Scheme.IdealSheafData.ker_subschemeι,Scheme.IdealSheafData.ker_subschemeι,formsIdeal_snoc]

theorem formsIdeal_ofFn {c : ℕ} (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i)) :
    formsIdeal (List.ofFn fun i => (⟨d i,F i⟩ : Form k N)) = ⨆ i, equationIdeal (F i) := by
  classical
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun ha => ?_
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact le_iSup (fun i => equationIdeal (F i)) i
  · refine iSup_le fun i => ?_
    exact le_iSup_of_le (⟨d i,F i⟩ : Form k N)
      (le_iSup_of_le (List.mem_ofFn.mpr ⟨i,rfl⟩) le_rfl)

end FanoThreefolds.PanelG.RegularCut
end

section
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

open AlgebraicGeometry
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped Pointwise

universe u
namespace FanoThreefolds.PanelG.RegularCut
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem cancel_after_prefix {R : Type*} [CommRing R] (xs : List R) (z : R)
    (reg : RingTheory.Sequence.IsRegular R (xs ++ [z])) (a : R)
    (h : z*a ∈ Ideal.ofList xs) : a ∈ Ideal.ofList xs := by
  have weak := ((RingTheory.Sequence.isWeaklyRegular_append_iff R xs [z]).1
    reg.toIsWeaklyRegular).2
  have one := (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ z).1 weak
  have htop : Ideal.ofList xs • (⊤ : Ideal R) = Ideal.ofList xs := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [htop] at one
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.ofList xs) z).1 one a h

variable {k : Type u} [Field k] {N : ℕ}

private noncomputable def fractionHom (k : Type u) [Field k] {N : ℕ} (i : Fin (N+1)) :
    MvPolynomial (Fin N) k →+* Localization.Away (MvPolynomial.X (R := k) i) :=
  (algebraMap (ChartRing k N i) _).comp (chartRingEquiv k i).toRingHom

private theorem fractionHom_dehom (i : Fin (N+1)) (f : Form k N) :
    fractionHom k i (dehomCoeff k i f.2.val) =
      Localization.mk f.2.val
        (⟨MvPolynomial.X i ^ f.1, ⟨f.1, rfl⟩⟩ :
          Submonoid.powers (MvPolynomial.X (R := k) i)) := by
  have hf : f.2.val ∈ MvPolynomial.homogeneousSubmodule (Fin (N+1)) k (f.1 • 1) := by
    simpa only [smul_eq_mul, mul_one] using f.2.property
  change (chartRingEquiv k i (dehomCoeff k i f.2.val)).val = _
  rw [chartRingEquiv_dehomCoeff k i f.1 f.2.val hf, HomogeneousLocalization.Away.val_mk]

/-- On a standard projective chart the last equation is a nonzerodivisor modulo
the actual ideal of all preceding dehomogenized equations. Clearing denominators
is performed in the localization of the homogeneous polynomial ring. -/
theorem regular_append_dehom_cancel (ls : List (Form k N)) (f : Form k N)
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      ((ls ++ [f]).map fun b => b.2.val)) (i : Fin (N+1))
    (a : MvPolynomial (Fin N) k) :
    let J := (Ideal.ofList (ls.map fun b => b.2.val)).map (dehomCoeff k i)
    dehomCoeff k i f.2.val * a ∈ J → a ∈ J := by
  let R := MvPolynomial (Fin (N+1)) k
  let x : R := MvPolynomial.X i
  let I : Ideal R := Ideal.ofList (ls.map fun b => b.2.val)
  let S := Localization.Away x
  let I' : Ideal S := I.map (algebraMap R S)
  let d := dehomCoeff k i
  let φ := fractionHom k i
  have fractions : I.map d ≤ I'.comap φ := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    have hI : b.2.val ∈ I := Ideal.subset_span (List.mem_map.mpr ⟨b, hb, rfl⟩)
    change fractionHom k i (dehomCoeff k i b.2.val) ∈ I'
    rw [fractionHom_dehom, Localization.mk_eq_mk'_apply]
    exact (IsLocalization.mk'_mem_map_algebraMap_iff (Submonoid.powers x) S I _ _).2
      ⟨1, (Submonoid.powers x).one_mem, by simpa only [one_mul] using hI⟩
  intro J ha
  have prod : φ (d f.2.val) * φ a ∈ I' := by
    rw [← map_mul]
    exact fractions ha
  let gr := MvPolynomial.homogeneousSubmodule (Fin (N+1)) k
  have hx : x ∈ gr 1 := X_mem_degree_one k i
  obtain ⟨n, A, hA, eA⟩ := HomogeneousLocalization.Away.mk_surjective gr hx (chartRingEquiv k i a)
  have da : d A = a :=
    (chartRingEquiv k i).injective ((chartRingEquiv_dehomCoeff k i n A hA).trans eA)
  have afrac : φ a = Localization.mk A (⟨x ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers x) := by
    change (chartRingEquiv k i a).val = _
    rw [← eA, HomogeneousLocalization.Away.val_mk]
  change fractionHom k i (dehomCoeff k i f.2.val) * φ a ∈ I' at prod
  rw [fractionHom_dehom, afrac, Localization.mk_mul, Localization.mk_eq_mk'_apply] at prod
  obtain ⟨s, hs, hprod⟩ :=
    (IsLocalization.mk'_mem_map_algebraMap_iff (Submonoid.powers x) S I _ _).1 prod
  have reg' : RingTheory.Sequence.IsRegular R ((ls.map fun b => b.2.val) ++ [f.2.val]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using reg
  have hsa : s*A ∈ I := cancel_after_prefix _ f.2.val reg' (s*A)
    (by simpa only [mul_left_comm, mul_assoc, mul_comm] using hprod)
  have hh : d (s*A) ∈ I.map d := Ideal.mem_map_of_mem d hsa
  obtain ⟨m, hm⟩ := hs
  have dx : d x = 1 := dehomCoeff_X_self k i
  simpa only [←hm, map_mul, map_pow, dx, one_pow, one_mul, da] using hh

end FanoThreefolds.PanelG.RegularCut
end

section
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelG.RegularCut
attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible

variable {k : Type u} [Field k] {N : ℕ}

private theorem single_chart_equation (f : Form k N) (i : Fin (N+1)) :
    (equationIdeal f.2).ideal
      ⟨Proj.basicOpen (polyGrading k N) (MvPolynomial.X i), isAffineOpen_basicOpen_X (R := k) i⟩ =
      Ideal.span {sectionsChartEquiv k i (dehomCoeff k i f.2.val)} := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (equationIdeal f.2), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k f.2 _
    (Scheme.IdealSheafData.ker_subschemeι _) i

/-- The affine chart of the actual prefix subscheme has precisely the ideal
generated by the preceding equations, evaluated with the chart coordinate equal to one. -/
theorem formsIdeal_chart_kernel (ls : List (Form k N)) (i : Fin (N+1)) :
    RingHom.ker (chartPresentation (formsIdeal ls).subschemeι i) =
      (Ideal.ofList (ls.map fun b => b.2.val)).map (dehomCoeff k i) := by
  let U : (AlgebraicGeometry.Proj (polyGrading k N)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k N) (MvPolynomial.X i), isAffineOpen_basicOpen_X (R := k) i⟩
  let e := sectionsChartEquiv k i
  let J := (Ideal.ofList (ls.map fun b => b.2.val)).map (dehomCoeff k i)
  let T := {a : Form k N // a ∈ ls}
  have fam : formsIdeal ls = ⨆ b : T, equationIdeal b.val.2 := by
    apply le_antisymm
    · exact iSup_le fun b => iSup_le fun hb =>
        le_iSup (fun a : T => equationIdeal a.val.2) ⟨b,hb⟩
    · exact iSup_le fun b =>
        le_iSup_of_le b.val (le_iSup_of_le b.property le_rfl)
  have span : J = Ideal.span (Set.range fun b : T => dehomCoeff k i b.val.2.val) := by
    dsimp only [J]
    rw [Ideal.map_ofList]
    apply congrArg Ideal.span
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,hz⟩ := List.mem_map.mp hz
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact ⟨⟨b,hb⟩,hz⟩
    · rintro ⟨b,rfl⟩
      exact List.mem_map.mpr ⟨b.val.2.val,List.mem_map.mpr ⟨b.val,b.property,rfl⟩,rfl⟩
  have aff : (formsIdeal ls).ideal U = J.map e.toRingHom := by
    rw [fam, Scheme.IdealSheafData.ideal_iSup, iSup_apply, span,
      Ideal.span_range_eq_iSup, Ideal.map_iSup]
    congr 1
    funext b
    rw [Ideal.map_span, Set.image_singleton]
    exact single_chart_equation b.val i
  have ker : RingHom.ker ((formsIdeal ls).subschemeι.app U.1).hom = J.map e.toRingHom := by
    rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]
    exact aff
  change (RingHom.ker ((formsIdeal ls).subschemeι.app U.1).hom).comap e.toRingHom = J
  rw [ker]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := J)

private theorem regular_chart_entry (ls : List (Form k N)) (f : Form k N)
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      ((ls ++ [f]).map fun b => b.2.val)) (i : Fin (N+1)) :
    IsRegular (chartPresentation (formsIdeal ls).subschemeι i (dehomCoeff k i f.2.val)) := by
  let j := (formsIdeal ls).subschemeι
  let φ := chartPresentation j i
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  apply mem_nonZeroDivisors_iff_left.mpr
  intro z hz
  obtain ⟨a,rfl⟩ := chartPresentation_surjective j i z
  have hprod : dehomCoeff k i f.2.val * a ∈ RingHom.ker φ :=
    RingHom.mem_ker.mpr ((φ.map_mul _ _).trans hz)
  apply RingHom.mem_ker.mp
  have ker := formsIdeal_chart_kernel ls i
  change RingHom.ker φ = _ at ker
  rw [ker] at hprod ⊢
  exact regular_append_dehom_cancel ls f reg i a hprod

private theorem next_cartier (ls : List (Form k N)) (f : Form k N)
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      ((ls ++ [f]).map fun b => b.2.val)) :
    Stacks.Divisors.IsEffectiveCartierDivisor
      ((equationIdeal f.2).comap (formsIdeal ls).subschemeι) := by
  let P := AlgebraicGeometry.Proj (polyGrading k N)
  let Q := formsIdeal ls
  let j := Q.subschemeι
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen
  intro x
  have covered : x ∈ (⨆ i : Fin (N+1), subschemeChart j i) := by
    rw [iSup_subschemeChart_eq_top j]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp covered
  let U : P.affineOpens := ⟨Proj.basicOpen (polyGrading k N) (MvPolynomial.X i),
    isAffineOpen_basicOpen_X (R := k) i⟩
  let V : Q.subscheme.affineOpens := ⟨subschemeChart j i, isAffineOpen_subschemeChart j i⟩
  let g := dehomCoeff k i f.2.val
  refine ⟨V.1,V.2,hi,chartPresentation j i g,regular_chart_entry ls f reg i,?_⟩
  have hg : (equationIdeal f.2).ideal U = Ideal.span {sectionsChartEquiv k i g} :=
    single_chart_equation f i
  rw [Stacks.IdealSheaf.ideal_comap_appLE (equationIdeal f.2) j U V le_rfl,
    hg, Ideal.map_span, Set.image_singleton, Scheme.Hom.appLE_eq_app] <;> rfl

/-- The actual pullback of the next homogeneous section is regular on the literal
closed subscheme of projective space defined by all preceding equations. -/
theorem regular_cutSection_of_regular_append (ls : List (Form k N)) (f : Form k N)
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      ((ls ++ [f]).map fun b => b.2.val)) :
    IsRegularSection (formsIdeal ls).subscheme.sheaf.obj (formsIdeal ls).subscheme.ringCatSheaf.property
      (cutSection (formsIdeal ls).subschemeι f) := by
  let Q := formsIdeal ls
  let j := Q.subschemeι
  let T := twistingSheaf (polyGrading k N) (f.1 : ℤ)
  let L := cutTwist j (f.1 : ℤ)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible Q.subscheme.sheaf.obj
      Q.subscheme.ringCatSheaf.property L := cutTwistInvertible j _
  let v := degreeSection (polyGrading k N) f.1 f.2
  have ev : (cutSection j f).eval (op ⊤) = pullbackGlobalSections j T v :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top L _
  have pull : zeroScheme Q.subscheme L (pullbackGlobalSections j T v) =
      (equationIdeal f.2).comap j := Stacks.Divisors.zeroScheme_pullback j T v
  apply (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Q.subscheme L _).mp
  rw [ev, pull]
  exact next_cartier ls f reg

end FanoThreefolds.PanelG.RegularCut
end
