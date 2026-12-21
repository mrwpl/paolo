import FanoThreefolds.NativeGenusNineRecognitionIndependentQuadrics
import FanoThreefolds.NativeGenusNineConstructionDisplayedMinors
import FanoThreefolds.NativeGenusNineConstructionCellPolynomials

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (One variableForm restrictForm)
universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusNine.Adjacent (mask bigCellValues bigCell_coordinates)
open GenusNine.Transversal (graphValues graphValues_map)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Coordinates in the exact order of the primitive Plücker embedding. -/
def pack {V : Type*} (z : V) (b l : Six V) (w : V) : Fin 14 → V :=
  ![z,b 0,b 1,b 2,b 3,b 4,b 5,l 0,l 1,l 2,l 3,l 4,l 5,w]

def firstBlock (i : Fin 6) : Fin 14 := ⟨i.val + 1,by omega⟩
def secondBlock (i : Fin 6) : Fin 14 := ⟨i.val + 7,by omega⟩

section Pack

variable {V W : Type*}

theorem pack_first (z : V) (b l : Six V) (w : V) (i : Fin 6) :
    pack z b l w (firstBlock i) = b i := by fin_cases i <;> rfl

theorem pack_second (z : V) (b l : Six V) (w : V) (i : Fin 6) :
    pack z b l w (secondBlock i) = l i := by fin_cases i <;> rfl

theorem pack_map (f : V → W) (z : V) (b l : Six V) (w : V) :
    (fun i => f (pack z b l w i)) = pack (f z) (f ∘ b) (f ∘ l) (f w) := by
  funext i
  fin_cases i <;> rfl

theorem pack_span {k : Type u} [Field k] [AddCommGroup V] [Module k V]
    {z w : V} {b l : Six V} (h : Leading.Witnesses k z b l w) :
    Submodule.span k (Set.range (pack z b l w)) = ⊤ := by
  apply h.span
  · exact Submodule.subset_span ⟨0,rfl⟩
  · exact Submodule.subset_span ⟨13,rfl⟩
  · intro i
    exact Submodule.subset_span ⟨firstBlock i,pack_first z b l w i⟩
  · intro i
    exact Submodule.subset_span ⟨secondBlock i,pack_second z b l w i⟩

end Pack

variable {k : Type u} [Field k] {R : Type u} [CommRing R]

theorem actual_cell (x : Six R) :
    graphValues (mask false) x = pack 1 x (cof x) (cubic x) := by
  rw [bigCell_coordinates]
  funext i
  fin_cases i <;> simp only [bigCellValues,pack,cof,cubic,pow_two,mul_assoc] <;> rfl

noncomputable def onCell (k : Type u) [Field k] :
    MvPolynomial (Fin 14) k →ₐ[k] MvPolynomial (Fin 6) k :=
  aeval (graphValues (mask false) MvPolynomial.X)

theorem read_cell [Algebra k R] (x : Six R) (F : MvPolynomial (Fin 14) k) :
    aeval x (onCell k F) = aeval (pack 1 x (cof x) (cubic x)) F := by
  have h : (fun i => aeval x (graphValues (mask false)
      (MvPolynomial.X : Six (MvPolynomial (Fin 6) k)) i)) = graphValues (mask false) x := by
    let φ : MvPolynomial (Fin 6) k →ₐ[k] R := aeval x
    have map := graphValues_map (R := MvPolynomial (Fin 6) k) (S := R)
      (mask false) φ.toRingHom (MvPolynomial.X : Six (MvPolynomial (Fin 6) k))
    exact map.trans (congrArg (graphValues (mask false)) (funext fun i => aeval_X (R := k) x i))
  unfold onCell
  rw [comp_aeval_apply,h,actual_cell]

private theorem normalize {K : Type u} [Field K] (f : R →+* K)
    {z w : R} {b l : Six R} (nz : f z ≠ 0) (g : Graph z b l w) :
    ∃ x : Six K, (fun i => f (pack z b l w i)) =
      fun i => f z * pack 1 x (cof x) (cubic x) i := by
  let x := (f z)⁻¹ • (f ∘ b : Six K)
  have y : cof (f ∘ b) = f z • (f ∘ l : Six K) := by
    rw [cof_map,g.cof_b]
    funext i
    exact map_mul f _ _
  have t : cubic (f ∘ b) = f z ^ 2 * f w := by
    rw [cubic_map,g.det_b,map_mul,map_pow]
  have b0 : f z • x = f ∘ b := smul_inv_smul₀ nz _
  have a0 : f z • cof x = f ∘ l := by
    unfold x
    rw [cof_smul,y]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
  have w0 : f z * cubic x = f w := by
    unfold x
    rw [cubic_smul,t]
    field_simp
  refine ⟨x,(pack_map f z b l w).trans ?_⟩
  refine Eq.trans ?_ (pack_map (fun c : K => f z * c) 1 x (cof x) (cubic x)).symm
  change pack (f z) (f ∘ b) (f ∘ l) (f w) = pack (f z * 1) (f z • x) (f z • cof x) (f z * cubic x)
  rw [mul_one,b0,a0,w0]

/-- A point of the homogeneous graph with its first coordinate nonzero
annihilates every form vanishing on the actual open Schubert cell. -/
theorem Graph.kills [IsDomain R] [Algebra k R] {z w : R} {b l : Six R}
    (g : Graph z b l w) (nz : z ≠ 0) {d : ℕ} (F : polyGrading k 13 d)
    (van : onCell k F.val = 0) : aeval (pack z b l w) F.val = 0 := by
  let K := FractionRing R
  let f := IsScalarTower.toAlgHom k R K
  have inj : Function.Injective f := IsFractionRing.injective R K
  obtain ⟨x,h⟩ := normalize f.toRingHom ((map_ne_zero_iff f inj).mpr nz) g
  change (fun i => f (pack z b l w i)) = fun i => f z * pack 1 x (cof x) (cubic x) i at h
  have scale : aeval (fun i => f z * pack 1 x (cof x) (cubic x) i) F.val =
      f z ^ d * aeval (pack 1 x (cof x) (cubic x)) F.val :=
    Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
      (algebraMap k K) _ _ F.property
  apply inj
  rw [comp_aeval_apply,h,scale,← read_cell,van,map_zero,map_zero,mul_zero]

noncomputable def ambient (k : Type u) [Field k] (i : Index) : polyGrading k 13 2 :=
  quadrics (variableForm k 13 0) (variableForm k 13 ∘ firstBlock)
    (variableForm k 13 ∘ secondBlock) (variableForm k 13 13) i

private theorem ambient_eval [Algebra k R] (a : Fin 14 → R) (i : Index) :
    aeval a (ambient k i).val =
      value (a 0) (a ∘ firstBlock) (a ∘ secondBlock) (a 13) i := by
  unfold ambient
  rw [read_values]
  simp only [Function.comp_def,variableForm,aeval_X]

private theorem ambient_pack [Algebra k R] (z : R) (b l : Six R) (w : R) (i : Index) :
    aeval (pack z b l w) (ambient k i).val = value z b l w i := by
  rw [ambient_eval,show pack z b l w ∘ firstBlock = b from funext (pack_first z b l w),
    show pack z b l w ∘ secondBlock = l from funext (pack_second z b l w)] <;> rfl

theorem ambient_zero (k : Type u) [Field k] (i : Index) :
    onCell k (ambient k i).val = 0 := by
  let x : Six (MvPolynomial (Fin 6) k) := MvPolynomial.X
  have g : Graph 1 x (cof x) (cubic x) := by
    refine ⟨(one_smul _ _).symm,cof_cof x,?_,?_⟩
    · rw [one_mul,mul_cof]
    · rw [one_pow,one_mul]
  change aeval (graphValues (mask false) x) (ambient k i).val = 0
  rw [actual_cell,ambient_pack]
  exact g.vanish _

theorem restrict_ambient {n : ℕ} (z : One k n) (b l : Six (One k n)) (w : One k n) (i : Index) :
    restrictForm (pack z b l w) (ambient k i) = quadrics z b l w i := by
  apply Subtype.ext
  change aeval (fun t => (pack z b l w t).val) (ambient k i).val = _
  rw [pack_map (fun a : One k n => a.val)]
  exact ambient_pack _ _ _ _ _

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
