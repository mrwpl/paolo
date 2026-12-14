import FanoThreefolds.PanelBRestartBoundHexagon
import DelPezzo.CubicLinesPicard
import DelPezzo.ExceptionalClass
import FanoThreefolds.PanelBUnmarkedExceptional
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniChartFunctionField
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.OpenRestriction
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.InvertibleDegreeFieldExtension
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineChartMorphisms

section
open AlgebraicGeometry CategoryTheory
open DelPezzo
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

private def coordinates : PlaneClass ≃ ℤ × (Fin 3 → ℤ) where
  toFun x := (x.degree, ![x.m₀, x.m₁, x.m₂])
  invFun x := ⟨x.1,x.2 0,x.2 1,x.2 2⟩
  left_inv x := by cases x; rfl
  right_inv x := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl

/-- Three ordinary blowup coordinates on a genuine del Pezzo of degree six. -/
theorem three_coordinates {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) (h6 : CanonicalSquareIs s 6) :
    CubicPicard.HasCoordinates s hS 3 := by
  classical
  letI : IsProjectiveVariety k s := hS.1
  letI : MMP.Mori.IsVariety k s := hS.1.toIsVariety
  letI : Smooth s := hS.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have nonquadric : ¬IsSplitQuadricOver s := fun q => by
    have eq := canonicalSquareIs_unique s h6 (classification_of_split_quadric s hS q).2
    omega
  obtain ⟨T,model⟩ := classification_plane_model_of_not_split s hS ha nonquadric
  have card : T.card = 3 := by
    have eq := canonicalSquareIs_unique s h6 (classification_of_plane_model s hS T model).2
    omega
  obtain ⟨_, _, points, e, baseTriangle⟩ := model
  let closed := OrdinaryCentres.closed_finset T points
  let t := blowUpToBase (OrdinaryCentres.finiteIdeal T closed) ≫ projToSpecCoeff k 2
  let surface := OrdinaryCentres.finiteBlowup_isSurface _ (polynomialPlane_isSmoothProjectiveIntegralSurface k) T closed points
  exact card ▸ CubicPicard.coordinates_of_iso s t hS surface e baseTriangle
    (CubicPicard.coordinates_plane_finite k T closed points)

noncomputable abbrev geometricLineClass {k : Type u} [Field k] {S : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s)
    (P : MMP.Mori.PrimeDivisor S) : Stacks.Picard.ofScheme S := by
  letI : IsProjectiveVariety k s := hS.1
  letI : Smooth s := hS.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  exact surfaceDivisorClass s ((MMP.Mori.isSmoothScheme_iff s).2 hS.2.1) (Finsupp.single P 1)

/-- The subtype of actual exceptional primes, with the regular ambient
instances furnished by the supplied surface, at arbitrary universe. -/
abbrev ExceptionalPrimes {k : Type u} [Field k] {S : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s) := by
  letI : IsProjectiveVariety k s := hS.1
  letI : Smooth s := hS.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  exact {P : MMP.Mori.PrimeDivisor S // MMP.Mori.IsMinusOneCurve s P}

private theorem coord_pair (x y : PlaneClass) :
    (coordinates x).1 * (coordinates y).1 -
      ∑ i : Fin 3, (coordinates x).2 i * (coordinates y).2 i = pairing x y := by
  simp [coordinates, pairing, Fin.sum_univ_succ]
  <;> ring

/-- Enumeration of the six actual exceptional prime divisors, preserving their
entire pairwise intersection graph in the given geometric surface. -/
theorem degree_six_geometric_lines {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) (h6 : CanonicalSquareIs s 6) :
    ∃ e : Fin 6 ≃ ExceptionalPrimes s hS,
      ∀ i j, CubicPicard.form s hS (geometricLineClass s hS (e i).val)
          (geometricLineClass s hS (e j).val) = pairing (exceptional i) (exceptional j) := by
  classical
  letI : IsProjectiveVariety k s := hS.1
  letI : MMP.Mori.IsVariety k s := hS.1.toIsVariety
  letI : Smooth s := hS.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  let P := ExceptionalPrimes s hS
  let c (C : MMP.Mori.PrimeDivisor S) := geometricLineClass s hS C
  let b := CubicPicard.form s hS
  let K := CubicPicard.canonical s hS
  have criterion (D : Stacks.Picard.ofScheme S) :
      ((∃ C, c C = D ∧ MMP.Mori.IsMinusOneCurve s C) ↔ b D D = -1 ∧ b K D = -1) ∧
       ∀ E F, c E = D → MMP.Mori.IsMinusOneCurve s E → c F = D → F = E :=
    exceptionalClassStatement_proved k S s hS ((surface_anticanonical_iff_intrinsic s hS).2 ha) D
  obtain ⟨f,hf,hK⟩ := three_coordinates s hS ha h6
  let g := coordinates.trans f.toEquiv
  have gpair (x y : PlaneClass) : b (g x) (g y) = pairing x y :=
    (hf (coordinates x) (coordinates y)).trans (coord_pair x y)
  have gK (x : PlaneClass) : b K (g x) = -pairing anti x := by
    change CubicPicard.form s hS (CubicPicard.canonical s hS) (f (coordinates x)) = _
    rw [← hK, hf]
    simp [coordinates, pairing, anti, Fin.sum_univ_succ]
    <;> ring
  have existsPrime (i : Fin 6) : ∃ C, c C = g (exceptional i) ∧ MMP.Mori.IsMinusOneCurve s C := by
    apply (criterion _).1.mpr
    exact ⟨(gpair _ _).trans (numerical_data i).1,
      (gK _).trans (congrArg Neg.neg (numerical_data i).2)⟩
  choose line cl minus using existsPrime
  let l (i : Fin 6) : P := ⟨line i,minus i⟩
  have linj : Function.Injective l := by
    intro i j h
    exact distinct_classes (g.injective ((cl i).symm.trans
      ((congrArg (fun w : P => c w.val) h).trans (cl j))))
  have lsur : Function.Surjective l := by
    intro E
    let x := g.symm (c E.val)
    have gx : g x = c E.val := g.apply_symm_apply _
    obtain ⟨sq,deg⟩ := (criterion _).1.mp ⟨E.val,gx.symm,E.property⟩
    have roots : pairing x x = -1 ∧ pairing anti x = 1 := by
      rw [gpair] at sq
      rw [gK] at deg
      exact ⟨sq,by omega⟩
    obtain ⟨i,hi⟩ := (classification x).mp roots
    have classEq : c (line i) = c E.val := (cl i).trans ((congrArg g hi.symm).trans gx)
    exact ⟨i,Subtype.ext ((criterion _).2 E.val (line i) rfl E.property classEq)⟩
  refine ⟨Equiv.ofBijective l ⟨linj,lsur⟩,fun i j => ?_⟩
  change b (c (line i)) (c (line j)) = _
  rw [cl i,cl j,gpair]

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open AlgebraicGeometry CategoryTheory DelPezzo

universe u

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

/-- This predicate uses only the actual integral intersection numbers of prime curves.
It is invariant under reindexing the complete intersection graph. -/
def OppositeInGraph {P : Type*} (b : P → P → ℤ) (E F : P) : Prop :=
  E ≠ F ∧ b E F = 0 ∧ ∀ T : P, b E T = 1 → b F T ≠ 1

private theorem opposite_equiv {P Q : Type*} (b : P → P → ℤ) (c : Q → Q → ℤ)
    (e : P ≃ Q) (iso : ∀ x y, c (e x) (e y) = b x y) (x y : P) :
    OppositeInGraph c (e x) (e y) ↔ OppositeInGraph b x y := by
  constructor
  · rintro ⟨ne,zero,adj⟩
    refine ⟨fun h => ne (congrArg e h), (iso x y).symm.trans zero, fun z hx hy => ?_⟩
    exact adj (e z) ((iso x z).trans hx) ((iso y z).trans hy)
  · rintro ⟨ne,zero,adj⟩
    refine ⟨fun h => ne (e.injective h), (iso x y).trans zero, ?_⟩
    intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    intro hx hy
    exact adj z ((iso x z).symm.trans hx) ((iso y z).symm.trans hy)

/-- For every marked exceptional prime on a degree-six del Pezzo over the
algebraically closed field, there is exactly one *actual* opposite prime. -/
theorem existsUnique_opposite_line {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) (h6 : CanonicalSquareIs s 6) :
    let P := ExceptionalPrimes s hS
    let b (E F : P) := CubicPicard.form s hS (geometricLineClass s hS E.val)
      (geometricLineClass s hS F.val)
    ∀ E : P, ∃! F : P, OppositeInGraph b E F := by
  let P := ExceptionalPrimes s hS
  let b (E F : P) := CubicPicard.form s hS (geometricLineClass s hS E.val)
    (geometricLineClass s hS F.val)
  obtain ⟨e,pair⟩ := degree_six_geometric_lines s hS ha h6
  have test (i j : Fin 6) : OppositeInGraph b (e i) (e j) ↔ IsOpposite i j :=
    opposite_equiv (fun i j => pairing (exceptional i) (exceptional j)) b e pair i j
  change ∀ E : P, ∃! F : P, OppositeInGraph b E F
  intro E
  obtain ⟨i,rfl⟩ := e.surjective E
  obtain ⟨j,hj,unique⟩ := unique_opposite i
  refine ⟨e j,(test i j).mpr hj,?_⟩
  intro F
  obtain ⟨v,rfl⟩ := e.surjective F
  exact fun h => congrArg e (unique v ((test i v).mp h))

/-- Every isometry fixing the marked prime fixes its unique opposite, with
no appeal to an ordering of the curves or to geometric monodromy. -/
theorem fixes_opposite {P : Type*} {b : P → P → ℤ} {E F : P}
    (only : ∃! Q : P, OppositeInGraph b E Q) (hF : OppositeInGraph b E F)
    (σ : Equiv.Perm P) (pair : ∀ x y, b (σ x) (σ y) = b x y) (mark : σ E = E) :
    σ F = F := by
  have transported := (opposite_equiv b b σ pair E F).mpr hF
  rw [mark] at transported
  exact only.unique transported hF

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DelPezzo

universe u
namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

/-- The numerical exceptional classes, with the full integral intersection predicate. -/
abbrev MinusClasses {V : Type*} (b : V → V → ℤ) (K : V) :=
  {x : V // b x x = -1 ∧ b K x = -1}

/-- The geometric hexagon singles out an opposite *class*. Its characterization uses the
pairing, the canonical class and the marked class only. -/
theorem existsUnique_opposite_class {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface s)
    (anti : IntrinsicAnticanonicalAmple s) (d : CanonicalSquareIs s 6) :
    let b := CubicPicard.form s surf
    let C := MinusClasses (fun x y => b x y) (CubicPicard.canonical s surf)
    ∀ E : C, ∃! F : C, OppositeInGraph (fun A B : C => b A.val B.val) E F := by
  intro b C E
  letI : IsProjectiveVariety k s := surf.1
  letI : MMP.Mori.IsVariety k s := surf.1.toIsVariety
  letI : Smooth s := surf.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  let P := ExceptionalPrimes s surf
  let c (p : P) := geometricLineClass s surf p.val
  let crit := exceptionalClassStatement_proved k S s surf ((surface_anticanonical_iff_intrinsic s surf).2 anti)
  let toClass (p : P) : C := ⟨c p,(crit (c p)).1.mp ⟨p.val,rfl,p.property⟩⟩
  have inj : Function.Injective toClass := by
    intro p q h
    apply Subtype.ext
    exact (crit (c q)).2 q.val p.val rfl q.property (congrArg Subtype.val h)
  have sur : Function.Surjective toClass := by
    rintro ⟨z,hz⟩
    obtain ⟨p,eqp,minus⟩ := (crit z).1.mpr hz
    exact ⟨⟨p,minus⟩,Subtype.ext eqp⟩
  let e := Equiv.ofBijective toClass ⟨inj,sur⟩
  let pairC := fun a b' : C => b a.val b'.val
  let pairP := fun a b' : P => b (c a) (c b')
  have comp (a b' : P) : OppositeInGraph pairC (e a) (e b') ↔ OppositeInGraph pairP a b' := by
    constructor
    · rintro ⟨ne,orth,adj⟩
      exact ⟨fun eqn => ne (congrArg e eqn),orth,fun z h₁ h₂ => adj (e z) h₁ h₂⟩
    · rintro ⟨ne,orth,adj⟩
      refine ⟨fun eqn => ne (e.injective eqn),orth,?_⟩
      intro z
      obtain ⟨v,rfl⟩ := e.surjective z
      exact adj v
  obtain ⟨p,rfl⟩ := e.surjective E
  obtain ⟨v,hv,only⟩ := existsUnique_opposite_line s surf anti d p
  refine ⟨e v,(comp p v).mpr hv,?_⟩
  intro y
  obtain ⟨w,rfl⟩ := e.surjective y
  exact fun hw => congrArg e (only w ((comp p w).mp hw))

/-- A semilinear Picard isometry fixing the canonical class and the marked
integral class fixes the distinguished opposite. -/
theorem opposite_class_fixed {V : Type*} (b : V → V → ℤ) (K : V)
    (E F : MinusClasses b K)
    (only : ∃! Q, OppositeInGraph (fun A B : MinusClasses b K => b A.val B.val) E Q)
    (hF : OppositeInGraph (fun A B : MinusClasses b K => b A.val B.val) E F)
    (e : V ≃ V) (iso : ∀ x y, b (e x) (e y) = b x y) (can : e K = K) (mark : e E.val = E.val) :
    e F.val = F.val := by
  have test (x : V) : (b (e x) (e x) = -1 ∧ b K (e x) = -1) ↔ (b x x = -1 ∧ b K x = -1) := by
    have kx : b K (e x) = b K x :=
      (congrArg (fun v => b v (e x)) can).symm.trans (iso K x)
    rw [iso x x,kx]
  let perm := e.subtypeEquiv (p := fun x => b x x = -1 ∧ b K x = -1)
    (q := fun x => b x x = -1 ∧ b K x = -1) (fun x => (test x).symm)
  have fixed := fixes_opposite only hF perm (fun x y => iso x.val y.val) (Subtype.ext mark)
  exact congrArg Subtype.val fixed

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open AlgebraicGeometry CategoryTheory

universe u

namespace FanoThreefolds.PanelB.DegreeBound

/-- On the affine complement of the fixed hyperplane, one coefficient eliminates
from the exact universal linear equation. Localizing at the generic parameter
preserves factoriality of this chart. -/
theorem factorial_generic_member_chart {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {n : ℕ} (g : Fin (n+1) → R) (h : IsUnit (g 0))
    (S : Submonoid (MvPolynomial (Fin (n+1)) R ⧸ Ideal.span {Algebra.universalLinearForm g}))
    (B : Type*) [CommRing B]
    [Algebra (MvPolynomial (Fin (n+1)) R ⧸ Ideal.span {Algebra.universalLinearForm g}) B]
    [IsLocalization S B] :
    UniqueFactorizationMonoid B := by
  obtain ⟨v, hv⟩ := h
  have inv : (↑v⁻¹ : R) * g 0 = 1 := by rw [← hv]; exact v.inv_mul
  let e := Algebra.quotientSpanUniversalLinearFormEquiv g inv
  letI := Algebra.isDomain_quotient_span_universalLinearForm g inv
  letI := e.toRingEquiv.symm.toMulEquiv.uniqueFactorizationMonoid
    (inferInstance : UniqueFactorizationMonoid (MvPolynomial (Fin n) R))
  exact UniqueFactorizationMonoid.of_isLocalization S B

private noncomputable abbrev WeilPrime {S : Scheme.{u}} [IsNoetherian S] [IsIntegral S]
    (P : PrimeDivisor S) : weilDivisorClassGroup S :=
  ((OpenWeilRestriction.primeWeil P : WeilDivisor S) : weilDivisorClassGroup S)

/-- The two boundary primes of the factorial affine chart generate the full
class group of the generic member. This applies over its actual function field. -/
theorem classes_of_marked_boundary {U S : Scheme.{u}} [IsNoetherian U] [IsNoetherian S]
    [IsIntegral U] [IsIntegral S] (j : U ⟶ S) [IsOpenImmersion j] [IsDominant j]
    [Subsingleton (weilDivisorClassGroup U)] (E R : PrimeDivisor S) (ne : E ≠ R)
    (boundary : ∀ Z : PrimeDivisor S, Z.genericPoint ∉ Set.range j.base ↔ Z = E ∨ Z = R)
    (x : weilDivisorClassGroup S) :
    ∃ a b : ℤ, a • WeilPrime E + b • WeilPrime R = x := by
  classical
  let Z : Bool → PrimeDivisor S := fun b => if b then R else E
  have inj : Function.Injective Z := by
    intro a b h
    cases a <;> cases b <;> simp_all [Z, ne, ne.symm]
  have excluded (P : PrimeDivisor S) :
      P ∉ Set.range (OpenWeilRestriction.primeDivisorMap j) ↔ P ∈ Set.range Z := by
    rw [OpenWeilRestriction.mem_range_primeDivisorMap_iff, boundary]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    · rintro ⟨b, rfl⟩
      cases b <;> simp [Z]
  have ker := OpenWeilRestriction.ker_restrictClass j Z inj excluded
  have mem : x ∈ (OpenWeilRestriction.restrictClass j).ker :=
    AddMonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  rw [ker] at mem
  have range : Set.range (fun b => WeilPrime (Z b)) = {WeilPrime E, WeilPrime R} := by
    ext w
    constructor
    · rintro ⟨b,rfl⟩
      cases b <;> simp [Z]
    · rintro (rfl | h)
      · exact ⟨false,rfl⟩
      · obtain rfl := Set.mem_singleton_iff.1 h
        exact ⟨true,rfl⟩
  change x ∈ AddSubgroup.closure (Set.range fun b => WeilPrime (Z b)) at mem
  rw [range] at mem
  exact AddSubgroup.mem_closure_pair.1 mem

/-- The opposite line of a marked exceptional hexagon cannot lie in the
integral divisor lattice generated by the anticanonical and marked classes. -/
theorem opposite_line_outside_lattice {P : Type*} [AddCommGroup P]
    (H E F : P) (hdeg edeg : P →+ ℤ)
    (hH : hdeg H = 6) (hE : hdeg E = 1) (hF : hdeg F = 1)
    (eH : edeg H = 1) (eE : edeg E = -1) (eF : edeg F = 0) :
    ¬ ∃ a b : ℤ, a • H + b • E = F := by
  rintro ⟨a,b,h⟩
  have u := congrArg hdeg h
  have v := congrArg edeg h
  simp only [map_add, map_zsmul, zsmul_eq_mul, hH, hE, hF, eH, eE, eF] at u v
  omega

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DelPezzo Stacks.Divisors

universe u
namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

set_option maxHeartbeats 800000

/-- Over the perfect parameter field a degree-six del Pezzo carrying a
descending marked exceptional class cannot have its Picard group generated by the
anticanonical and marked classes. The opposite descends as a reduced Cartier divisor. -/
theorem degree_six_marked_obstruction (k K : Type u) [Field k] [PerfectField k] [Field K]
    [Algebra k K] [IsGalois k K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) (H M : Y.picardGroup)
    (surf : IsSmoothProjectiveIntegralSurface (pullback.snd s (specMapAlgebraMap k K)))
    (anti : IntrinsicAnticanonicalAmple (pullback.snd s (specMapAlgebraMap k K)))
    (degree : CanonicalSquareIs (pullback.snd s (specMapAlgebraMap k K)) 6)
    (polar : Stacks.Picard.schemePullbackClassHom (pullback.fst s (specMapAlgebraMap k K)) H =
      -CubicPicard.canonical (pullback.snd s (specMapAlgebraMap k K)) surf)
    (marked : let f := Stacks.Picard.schemePullbackClassHom (pullback.fst s (specMapAlgebraMap k K))
      let b := CubicPicard.form (pullback.snd s (specMapAlgebraMap k K)) surf
      b (f M) (f M) = -1 ∧ b (f H) (f M) = 1) :
    ¬ ∀ x : Y.picardGroup, ∃ a b : ℤ, x = a • H + b • M := by
  classical
  let τ := specMapAlgebraMap k K
  let S := pullback s τ
  let q := pullback.fst s τ
  let t := pullback.snd s τ
  let B := CubicPicard.form t surf
  let ω := CubicPicard.canonical t surf
  let f := Stacks.Picard.schemePullbackClassHom q
  letI : IsProjectiveVariety K t := surf.1
  letI : IsIntegral S := surf.1.toIsVariety.toIsIntegral
  change f H = -ω at polar
  change B (f M) (f M) = -1 ∧ B (f H) (f M) = 1 at marked
  have mkdeg : B ω (f M) = -1 := by
    have hx := marked.2
    rw [polar,map_neg] at hx
    change -(B ω (f M)) = 1 at hx
    omega
  let C := MinusClasses (fun x y => B x y) ω
  let E : C := ⟨f M,marked.1,mkdeg⟩
  have only := existsUnique_opposite_class t surf anti degree E
  obtain ⟨F,hF⟩ := only.exists
  obtain ⟨J,cJ,iJ,idJ,fixedIdeal⟩ :=
    exceptional_ideal_of_fixed_class t surf anti F.val F.property.1 F.property.2
  letI : IsEffectiveCartierDivisor J := cJ
  letI : IsIntegral J.subscheme := iJ
  have stable (σ : K ≃ₐ[k] K) :
      (galoisBaseChangeMap k K Y s σ) ⁻¹' (J.support : Set S) = (J.support : Set S) := by
    let a := galoisBaseChangeMap k K Y s σ
    letI : IsIso a := isIso_galoisBaseChangeMap k K Y s σ
    let A := Stacks.Picard.schemePullbackClassHom a
    let P : S.picardGroup ≃ S.picardGroup :=
      { toFun := A
        invFun := Stacks.Picard.schemePullbackClassHom (inv a)
        left_inv := fun x => (Stacks.Picard.schemePullbackClass_comp (inv a) a x).trans (by
          rw [IsIso.inv_hom_id,Stacks.Picard.schemePullbackClass_id])
        right_inv := fun x => (Stacks.Picard.schemePullbackClass_comp a (inv a) x).trans (by
          rw [IsIso.hom_inv_id,Stacks.Picard.schemePullbackClass_id]) }
    have fix (v : Y.picardGroup) : P (f v) = f v :=
      (Stacks.Picard.schemePullbackClass_comp a q v).trans
        (congrArg (fun g => Stacks.Picard.schemePullbackClass g v) (galoisBaseChangeMap_fst k K Y s σ))
    have can : P ω = ω := by
      have h := fix H
      change A (f H) = f H at h
      rw [polar,map_neg] at h
      exact neg_injective h
    have isometry (x y : S.picardGroup) : B (P x) (P y) = B x y := by
      letI : Algebra K K := σ.toRingEquiv.toRingHom.toAlgebra
      letI : IsIso (specMapAlgebraMap K K) := by
        change IsIso (Spec.map σ.toRingEquiv.toCommRingCatIso.hom)
        infer_instance
      exact picardForm_semilinear_pullback K K t t (asIso a) (galoisBaseChangeMap_snd k K Y s σ)
        surf.2.2 surf.2.2 x y
    exact fixedIdeal a (opposite_class_fixed (fun x y => B x y) ω E F only hF P isometry can (fix M))
  obtain ⟨x,hx⟩ := invariant_cartier_class_in_image k K s J stable
  have fX : f x = F.val := hx.trans idJ
  have hp : B (f H) (f H) = 6 := by
    have same : B (-ω) (-ω) = B ω ω :=
      (congrArg (fun l : S.picardGroup →+ ℤ => l (-ω)) (map_neg B ω)).trans
        ((congrArg (fun z : ℤ => -z) (map_neg (B ω) ω)).trans (neg_neg _))
    rw [polar,same]
    obtain ⟨e,num,kform⟩ := three_coordinates t surf anti degree
    change CubicPicard.form t surf (CubicPicard.canonical t surf) (CubicPicard.canonical t surf) = 6
    rw [← kform,num]
    norm_num [Fin.sum_univ_succ]
  have fdeg : B (f H) F.val = 1 := by
    calc
      B (f H) F.val = B (-ω) F.val := congrArg (fun z => B z F.val) polar
      _ = -(B ω F.val) := congrArg (fun l : S.picardGroup →+ ℤ => l F.val) (map_neg B ω)
      _ = 1 := (congrArg (fun n : ℤ => -n) (show B ω F.val = -1 from F.property.2)).trans (by decide)
  have eh : B (f M) (f H) = 1 := (surfacePicardForm_comm t surf.2.2.le _ _).trans marked.2
  intro all
  obtain ⟨n,m,eq⟩ := all x
  apply opposite_line_outside_lattice (f H) (f M) F.val (B (f H)) (B (f M))
    hp marked.2 fdeg eh marked.1 hF.2.1
  refine ⟨n,m,?_⟩
  rw [← fX,eq,map_add,map_zsmul,map_zsmul]

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace DelPezzo Stacks.Divisors

universe u
namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

/-- A Cartier curve cuts the actual two-dimensional Picard pairing down to the
degree of the restricted line bundle. The curve can be singular. -/
theorem pairing_with_cartier_curve {k : Type u} [Field k] {S : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface s)
    (E : S.IdealSheafData) [IsEffectiveCartierDivisor E]
    (hd : topologicalKrullDim E.subscheme ≤ 1) (N : S.Modules)
    [n : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 N] :
    letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
    CubicPicard.form s surf (S.picardClass N n) (picardClass E) =
      MMP.Mori.degreeOn k s E.subschemeι hd N := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  let T : S.Modules := invertibleSheaf E
  letI hT : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 T :=
    isInvertible_invertibleSheaf_picard E
  letI := DelPezzo.invertible_pair T N
  change surfacePicardForm s surf.2.2.le (S.picardClass N n) (S.picardClass T hT) = _
  refine (surfacePicardForm_comm s surf.2.2.le (S.picardClass N n) (S.picardClass T hT)).trans
    ((surfacePicardForm_picardClass s surf.2.2.le T N).trans ?_)
  unfold surfacePair
  rw [intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 S) 1 surf.2.2.le
    ![T,N] E hd ((Scheme.Modules.pullbackId S).app T)]
  simp only [Category.comp_id]
  rw [intersectionNumber_congr_family k s E.subschemeι 1 hd
    (show (fun i : Fin 1 => ![T,N] i.succ) = fun _ => N from funext fun i => by fin_cases i; rfl)]
  exact intersectionNumber_one_eq_invertibleCurveDegree k s E.subschemeι hd N

/-- The degree of an original polarization on a constant marked curve is unchanged
when the two ambient surfaces themselves are different members of a pencil. Only
the cartesian square on the *curves* is used. -/
theorem marked_pairing_field_extension {k L : Type u} [Field k] [Field L] [Algebra k L]
    {S Y X : Scheme.{u}} (s : S ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of L))
    (surf : IsSmoothProjectiveIntegralSurface s) (surf' : IsSmoothProjectiveIntegralSurface q)
    (r : S ⟶ X) (r' : Y ⟶ X) (H : X.Modules)
    [hH : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]
    (E : S.IdealSheafData) (E' : Y.IdealSheafData) [IsEffectiveCartierDivisor E]
    [IsEffectiveCartierDivisor E'] (hd : topologicalKrullDim E.subscheme ≤ 1)
    (b : E'.subscheme ⟶ E.subscheme) (tri : b ≫ E.subschemeι ≫ r = E'.subschemeι ≫ r')
    (pb : IsPullback b (E'.subschemeι ≫ q) (E.subschemeι ≫ s) (specMapAlgebraMap k L)) :
    CubicPicard.form q surf' (Stacks.Picard.schemePullbackClassHom r' (X.picardClass H hH)) (picardClass E') =
      CubicPicard.form s surf (Stacks.Picard.schemePullbackClassHom r (X.picardClass H hH)) (picardClass E) := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  letI : IsProper q := isProper_of_isProjectiveMorphism q surf'.1.isProjective
  have d' := (topologicalKrullDim_baseChange k L b (E'.subschemeι ≫ q) (E.subschemeι ≫ s) pb).trans_le hd
  let V := (Scheme.Modules.pullback r).obj H
  let W := (Scheme.Modules.pullback r').obj H
  let ve := (Scheme.Modules.pullback E.subschemeι).obj V
  let we := (Scheme.Modules.pullback E'.subschemeι).obj W
  have eqr := CubicPicard.pullbackClass_of_iso r H V hH inferInstance (Iso.refl _)
  have eqr' := CubicPicard.pullbackClass_of_iso r' H W hH inferInstance (Iso.refl _)
  rw [eqr,eqr',pairing_with_cartier_curve s surf E hd V,pairing_with_cartier_curve q surf' E' d' W]
  have e : we ≅ (Scheme.Modules.pullback b).obj ve :=
    (Scheme.Modules.pullbackComp E'.subschemeι r').app H ≪≫
    (Scheme.Modules.pullbackCongr tri.symm).app H ≪≫
    ((Scheme.Modules.pullbackComp b (E.subschemeι ≫ r)).app H).symm ≪≫
    (Scheme.Modules.pullback b).mapIso ((Scheme.Modules.pullbackComp E.subschemeι r).app H).symm
  exact (invertibleCurveDegree_eq_of_iso L (E'.subschemeι ≫ q) d' e).trans
    (invertibleCurveDegree_baseChange_field k L b (E'.subschemeι ≫ q) (E.subschemeι ≫ s) pb hd ve)

/-- A specified original-field isomorphism of a marked curve with the actual projective
line gives an isomorphism over the extended field of the specified cartesian curve. -/
theorem marked_projective_line_field_extension {k L : Type u} [Field k] [Field L] [Algebra k L]
    {C C' : Scheme.{u}} (s : C ⟶ Spec (.of k)) (t : C' ⟶ Spec (.of L))
    (b : C' ⟶ C) (pb : IsPullback b t s (specMapAlgebraMap k L))
    (e : projectiveLine k ≅ C) (et : e.hom ≫ s = projectiveLine k ↘ Spec (.of k)) :
    ∃ a : projectiveLine L ≅ C', a.hom ≫ t = projectiveLine L ↘ Spec (.of L) := by
  let f := algebraMap k L
  have line : IsPullback (projectiveLineMap f ≫ e.hom) (projectiveLine L ↘ Spec (.of L))
      s (specMapAlgebraMap k L) :=
    (isPullback_projectiveLineMap f).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa using et.symm) (by simp)
  refine ⟨line.isoPullback ≪≫ pb.isoPullback.symm,?_⟩
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,pb.isoPullback_inv_snd,line.isoPullback_hom_snd]

/-- Arithmetic adjunction turns the degree-one *actual rational Cartier curve* into
a curve of self-intersection minus one. -/
theorem marked_square_of_rational {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface s)
    (anti : IntrinsicAnticanonicalAmple s) (E : S.IdealSheafData)
    [ec : IsEffectiveCartierDivisor E] [IsIntegral E.subscheme]
    (degree : CubicPicard.form s surf (-CubicPicard.canonical s surf) (picardClass E) = 1)
    (line : ∃ e : projectiveLine k ≅ E.subscheme,
      e.hom ≫ E.subschemeι ≫ s = projectiveLine k ↘ Spec (.of k)) :
    CubicPicard.form s surf (picardClass E) (picardClass E) = -1 := by
  letI : IsProjectiveVariety k s := surf.1
  letI : MMP.Mori.IsVariety k s := surf.1.toIsVariety
  letI : IsIntegral S := surf.1.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  letI : Smooth s := surf.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  let P := PrimeDivisor.ofEffectiveCartier E ec
  let D : MMP.Mori.Divisor S := Finsupp.single P 1
  let sm := (MMP.Mori.isSmoothScheme_iff s).2 surf.2.1
  let cD := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm D
  have cl : picardClass E = surfaceDivisorClass s sm D := by
    obtain ⟨e⟩ := MMP.Threefold.Resolution.nonempty_divisorialSheaf_single_iso_invertibleSheaf' P ec cD
    exact (Scheme.picardClass_eq_iff S _ _ _ _).2 ⟨e.symm⟩
  let am := (surface_anticanonical_iff_intrinsic s surf).2 anti
  let A : CastelnuovoSurface k := ⟨S,s,surf,
    (cohomologyStatement_proved k S s surf am).1 1 (by decide), bicanonicalVanishingStatement_proved k S s surf am⟩
  obtain ⟨K,hK,_,_⟩ := am
  have canon : surfaceDivisorClass s sm K = CubicPicard.canonical s surf :=
    surfaceDivisorClass_canonical s sm surf.2.2 hK
  have curve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two surf.1.toIsVariety surf.2.2 P
  obtain ⟨e,he⟩ := line
  letI : IsIso e.hom := e.isIso_hom
  have rat : MMP.Mori.IsSmoothRationalCurve s P.idealSheaf := by
    change MMP.Mori.IsSmoothRationalCurve s E
    exact ⟨⟨curve,inferInstance,e.hom,he,(inferInstance : IsFinite e.hom),
      MMP.Mori.isBirationalMorphism_of_isIso e.hom⟩,e,he⟩
  have adj := (A.prime_adjunction_projectiveLine_iff K hK P).2.mpr rat
  have mix : A.primeDegree K P = CubicPicard.form s surf (CubicPicard.canonical s surf) (picardClass E) := calc
    _ = A.divisorPair D K := (A.divisorPair_single_eq_primeDegree P K).symm
    _ = A.divisorPair K D := A.divisorPair_comm _ _
    _ = CubicPicard.form s surf (surfaceDivisorClass s sm K) (surfaceDivisorClass s sm D) :=
      (A.surfacePicardForm_divisors K D).symm
    _ = _ := by rw [canon,← cl]
  have w := degree
  rw [map_neg] at w
  change -(CubicPicard.form s surf (CubicPicard.canonical s surf) (picardClass E)) = 1 at w
  rw [cl,A.surfacePicardForm_divisors,A.divisorPair_single_eq_primeDegree]
  change A.primeDegree K P + A.primeDegree D P = -2 at adj
  omega

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

