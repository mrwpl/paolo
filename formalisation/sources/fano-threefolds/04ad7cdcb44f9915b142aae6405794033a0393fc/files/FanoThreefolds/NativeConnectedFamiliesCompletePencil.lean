import FanoThreefolds.NativeConnectedFamiliesSections
import FanoThreefolds.NativeConnectedFamiliesMovingCut
import FanoThreefolds.NativeSpecialFamilyComparisonPencil

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelF.SpecialFamilyComparison (Presented)
open FanoThreefolds.PanelF.SpecialFamilyComparison.GM
  (LineRing parameter lineMap value parameterPoint parameter_over value_scalar
    parameter_of_rational line_finiteType)
namespace CompletePencil
noncomputable section
variable {k : Type u} [Field k]

theorem rational (p : Spec (.of k) ⟶ parameter k) (hp : p ≫ lineMap k = 𝟙 _) :
    ∃ x : k, parameterPoint (value x) = p := by
  obtain ⟨h,hc,rfl⟩ := parameter_of_rational p hp
  refine ⟨h (X 0), congrArg parameterPoint ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro c
    exact (RingHom.congr_fun (value_scalar (h (X 0))) c).trans (RingHom.congr_fun hc c).symm
  · intro i
    rw [value,eval_X]
    exact congrArg (fun j => h (X j)) (Subsingleton.elim _ _)

abbrev atPoint (x : k) := parameterPoint (value x) (IsLocalRing.closedPoint k)

private theorem mem_basic (x : k) (r : LineRing k) :
    atPoint x ∈ (PrimeSpectrum.basicOpen r : (parameter k).Opens) ↔ value x r ≠ 0 := by
  change r ∉ (PrimeSpectrum.comap (value x) (IsLocalRing.closedPoint k)).asIdeal ↔ _
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change ¬ value x r ∈ IsLocalRing.maximalIdeal k ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_iff_ne_zero]

/-- A principal open containing both endpoints. The polynomial test is needed
only off zero because the supplied equations at zero already satisfy the hypotheses. -/
theorem keep_zero (r : LineRing k) (one : value 1 r ≠ 0) :
    ∃ U : (parameter k).Opens, atPoint (0:k) ∈ U ∧ atPoint (1:k) ∈ U ∧
      ∀ x : k, atPoint x ∈ U → x = 0 ∨ value x r ≠ 0 := by
  let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  have nz : e r ≠ 0 := by
    intro z
    have eq := e.injective (z.trans (map_zero e).symm)
    exact one (by rw [eq,map_zero])
  obtain ⟨q,hq,nd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (e r) nz 0
  have fac (x : k) : value x r = x ^ (e r).rootMultiplicity 0 * q.eval x := by
    have eq : (e r).eval x = value x r :=
      MvPolynomial.eval₂_uniqueAlgEquiv (f := r) (φ := RingHom.id k) (a := fun _ => x)
    rw [← eq]
    conv_lhs => rw [hq]
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,sub_zero]
  have test (x : k) :
      atPoint x ∈ (PrimeSpectrum.basicOpen (e.symm q) : (parameter k).Opens) ↔
        q.eval x ≠ 0 := by
    rw [mem_basic]
    have ev : value x (e.symm q) = q.eval x :=
      MvPolynomial.eval₂_uniqueAlgEquiv_symm (f := q) (φ := RingHom.id k)
        (a := fun _ : Fin 1 => x)
    rw [ev]
  refine ⟨PrimeSpectrum.basicOpen (e.symm q),(test 0).mpr ?_,(test 1).mpr ?_,?_⟩
  · exact fun hz => nd (Polynomial.dvd_iff_isRoot.mpr hz)
  · rw [fac] at one
    exact (mul_ne_zero_iff.mp one).2
  · intro x hx
    by_cases z : x = 0
    · exact Or.inl z
    · exact Or.inr (by rw [fac]; exact mul_ne_zero (pow_ne_zero _ z) ((test _).mp hx))

open MovingCut
variable {m n : ℕ} {d : Fin m → ℕ}

def interpolate {a : ℕ} (P Q : polyGrading k n a) : polyGrading (LineRing k) n a :=
  (1 - X (0 : Fin 1) : LineRing k) • mapForm C P + (X (0 : Fin 1) : LineRing k) • mapForm C Q

def pencil (A B : Forms k n d) : Forms (LineRing k) n d :=
  fun i => interpolate (A i) (B i)

def atValue (F : Forms (LineRing k) n d) (x : k) : Forms k n d :=
  fun i => mapForm (value x) (F i)

private theorem evaluate_interpolate {a : ℕ} (P Q : polyGrading k n a) (x : k) :
    mapForm (value x) (interpolate P Q) = (1 - x) • P + x • Q := by
  apply Subtype.ext
  simp only [mapForm,interpolate,Submodule.coe_add,Submodule.coe_smul,smul_eq_C_mul,
    map_add,map_mul,map_sub,map_one,MvPolynomial.map_C,MvPolynomial.map_map,
    value_scalar,MvPolynomial.map_id]
  simp [value]

theorem pencil_zero (A B : Forms k n d) : atValue (pencil A B) 0 = A := by
  funext i
  simp only [atValue,pencil,evaluate_interpolate,sub_zero,one_smul,zero_smul,add_zero]

theorem pencil_one (A B : Forms k n d) : atValue (pencil A B) 1 = B := by
  funext i
  simp only [atValue,pencil,evaluate_interpolate,sub_self,zero_smul,one_smul,zero_add]

abbrev noRows (K : Type u) [Field K] (n : ℕ) : Quadrics K n (Fin 0) := fun j => Fin.elim0 j
abbrev ideal (L : Forms k n d) := cut (noRows k n) L
abbrev member (L : Forms k n d) : SchemeOverField k := model (ideal L)
abbrev total (F : Forms (LineRing k) n d) := project (liftQuadrics (Fin 1) (noRows k n)) F

theorem ideal_eq (L : Forms k n d) : ideal L = ⨆ i, equation (L i) := by
  simp [ideal,cut,fixedIdeal]

private theorem presented (F : Forms (LineRing k) n d) (x : k) :
    Presented (total F) (parameterPoint (value x)) (member (atValue F x)) := by
  obtain ⟨g,sq,_⟩ := MovingCut.fibre (noRows k n) F (value x) (value_scalar x)
    (atValue F x) (fun _ => rfl)
  exact ⟨g,sq⟩

variable [IsAlgClosed k]

private theorem mark (F : Forms (LineRing k) n d) (size : n = 3 + m)
    (U : (parameter k).Opens) (x : k) (inside : atPoint x ∈ U)
    (L : Forms k n d) (rows : atValue F x = L)
    (sm : Smooth (member L).map) (dim : topologicalKrullDim (member L).obj = 3) :
    GoodMark (lineMap k) (total F) U (member L) := by
  subst L
  refine ⟨parameterPoint (value x),parameter_over _ (value_scalar x),inside,presented F x,dim,?_⟩
  let V := ULift.{u} (Fin n)
  let e := renameEquiv k (Equiv.ulift : V ≃ Fin n).symm
  have count : Nat.card V = 3 + m := ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin n)).trans size
  have ker (t : Fin (n+1)) : RingHom.ker e.toAlgHom.toRingHom = relations (noRows k n) t := by
    rw [(RingHom.injective_iff_ker_eq_bot e.toAlgHom.toRingHom).mp e.injective]
    apply Eq.symm
    apply Ideal.span_eq_bot.mpr
    rintro _ ⟨j,rfl⟩
    exact Fin.elim0 j
  exact MovingCut.near (noRows k n) F (value x) (value_scalar x) (atValue F x)
    (fun _ => rfl) id (fun _ => V) (fun _ => inferInstance) (fun _ => e.toAlgHom)
    (fun _ => e.surjective) ker (fun _ => count) (iSup_subschemeChart_eq_top _) sm dim

/-- A fixed polynomial regularity certificate at the second endpoint suffices.
No smoothness of an intermediate hypersurface is required. -/
theorem compare (A B : Forms k n d) (size : n = 3 + m) (Valid : Forms k n d → Prop)
    (δ : ∀ (R : Type u) [CommRing R], Forms R n d → R)
    (specialize : ∀ (F : Forms (LineRing k) n d) (x : k),
      δ k (atValue F x) = value x (δ (LineRing k) F))
    (test : ∀ L, δ k L ≠ 0 → Valid L)
    (members : ∀ L, Valid L → Smooth (member L).map →
      topologicalKrullDim (member L).obj = 3 → FanoMember (member L))
    (va : Valid A) (sa : Smooth (member A).map) (da : topologicalKrullDim (member A).obj = 3)
    (vb : δ k B ≠ 0) (sb : Smooth (member B).map) (db : topologicalKrullDim (member B).obj = 3) :
    DeformationEquivalent (member A) (member B) := by
  let F := pencil A B
  have one : value 1 (δ (LineRing k) F) ≠ 0 := by
    rw [← specialize,show atValue F 1 = B from pencil_one A B]
    exact vb
  obtain ⟨U,h₀,h₁,good⟩ := keep_zero _ one
  letI := line_finiteType k
  letI : IsProper (total F) := proper _ _
  letI : LocallyOfFinitePresentation (total F) := presentation _ _
  refine compare_marked ?_ (mark F size U 0 h₀ A (pencil_zero A B) sa da)
    (mark F size U 1 h₁ B (pencil_one A B) sb db)
  intro p hp mem
  obtain ⟨x,rfl⟩ := rational p hp
  refine ⟨member (atValue F x),presented F x,members _ ?_⟩
  rcases good x mem with rfl | nz
  · rw [show atValue F 0 = A from pencil_zero A B]
    exact va
  · apply test
    rwa [specialize]

end
end CompletePencil
end FanoThreefolds.PanelF.ConnectedFamilies
