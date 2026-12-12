import StacksFrontier.AlgebraicGeometry.Constructions.ProjPointOfRingHom
import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.HomogeneousRescale
import Mathlib.Logic.Equiv.Fin.Basic

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.QuadricCoordinates

noncomputable section

variable (k : Type u) [CommRing k] {n : ℕ} {B D : Type u}
  [CommRing B] [Algebra k B] [CommRing D] [Algebra k D]

/-- An affine tuple with a unit pivot gives a point of the polynomial projective scheme. -/
def point (z : Fin (n+1) → B) (i : Fin (n+1)) (hi : IsUnit (z i)) :
    Spec (.of B) ⟶ Proj (polyGrading k n) :=
  Stacks.ProjPoint.point _ (eval₂Hom (algebraMap k B) z) (X i) (X_mem_one k n i)
    Nat.one_pos (by simpa using hi)

theorem point_pivot (z : Fin (n+1) → B) (i j : Fin (n+1)) (hi : IsUnit (z i))
    (hj : IsUnit (z j)) : point k z i hi = point k z j hj :=
  Stacks.ProjPoint.point_indep _ _ _ _ _ _ _ _

theorem point_toBase (z : Fin (n+1) → B) (i : Fin (n+1)) (hi : IsUnit (z i)) :
    point k z i hi ≫ projToSpecCoeff k n = Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
  unfold point projToSpecCoeff
  rw [← Category.assoc, Stacks.ProjPoint.point_comp_toSpecZero, ← Spec.map_comp,
    Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap]
  congr 1
  ext x
  change (eval₂Hom (algebraMap k B) z)
    (algebraMap (polyGrading k n 0) _ (algebraMap k (polyGrading k n 0) x)) = _
  change (eval₂Hom (algebraMap k B) z)
    ((algebraMap k (polyGrading k n 0) x : polyGrading k n 0) : MvPolynomial _ k) = _
  rw [SetLike.GradeZero.coe_algebraMap]
  simp [MvPolynomial.algebraMap_eq]

theorem specMap_point (f : B →ₐ[k] D) (z : Fin (n+1) → B) (i : Fin (n+1))
    (hi : IsUnit (z i)) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ point k z i hi =
      point k (fun j => f (z j)) i (hi.map f) := by
  unfold point
  rw [Stacks.ProjPoint.SpecMap_comp_point]
  apply Stacks.ProjPoint.point_congr_ringHom
  apply MvPolynomial.ringHom_ext <;> intro a <;> simp

theorem point_scale (z w : Fin (n+1) → B) (i j : Fin (n+1)) (hi : IsUnit (z i))
    (hj : IsUnit (w j)) (t : Bˣ) (hw : ∀ a, w a = (t : B) * z a) :
    point k z i hi = point k w j hj := by
  have hwi : IsUnit (w i) := hw i ▸ t.isUnit.mul hi
  refine Eq.trans ?_ (point_pivot k w i j hwi hj)
  apply Stacks.ProjPoint.point_eq_of_scale _ t
  intro d f hf
  simpa only [funext hw] using
    ((MvPolynomial.mem_homogeneousSubmodule d f).mp hf).eval₂Hom_const_mul (algebraMap k B) z (t : B)

variable (n)

/-- The coordinates Tᵢ=1 and Tⱼ=Xⱼ on the standard affine chart. -/
def chartTuple (i : Fin (n+1)) : Fin (n+1) → MvPolynomial (Fin n) k :=
  i.insertNth 1 X

@[simp] theorem chartTuple_self (i : Fin (n+1)) : chartTuple k n i i = 1 := by
  simp [chartTuple]

@[simp] theorem chartTuple_succAbove (i : Fin (n+1)) (j : Fin n) :
    chartTuple k n i (i.succAbove j) = X j := by simp [chartTuple]

def chart (i : Fin (n+1)) : Spec (.of (MvPolynomial (Fin n) k)) ⟶ Proj (polyGrading k n) :=
  point k (chartTuple k n i) i (by simp)

theorem chart_toBase (i : Fin (n+1)) :
    chart k n i ≫ projToSpecCoeff k n =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) :=
  point_toBase _ _ _ _

private abbrev chartEval (i : Fin (n+1)) :=
  MvPolynomial.eval₂Hom (algebraMap k (MvPolynomial (Fin n) k)) (chartTuple k n i)

private def chartAway (i : Fin (n+1)) :=
  Stacks.ProjPoint.awayEval (polyGrading k n) (chartEval k n i) (X i) (by simp [chartEval])

private theorem chartAway_mk (i : Fin (n+1)) (d : ℕ) (f : MvPolynomial (Fin (n+1)) k)
    (hf : f ∈ polyGrading k n (d • 1)) :
    chartAway k n i (HomogeneousLocalization.Away.mk _ (X_mem_one k n i) d f hf) =
      chartEval k n i f := by
  unfold chartAway
  rw [Stacks.ProjPoint.awayEval_mk]
  have h : (chartEval k n i) (X i) = 1 := by simp [chartEval]
  have e : (show IsUnit ((chartEval k n i) (X i)) from h ▸ isUnit_one).unit = 1 :=
    Units.ext ((IsUnit.unit_spec _).trans h)
  rw [e]
  simp

private theorem chartAway_bijective (i : Fin (n+1)) : Function.Bijective (chartAway k n i) := by
  let e := MvPolynomial.renameEquiv k (finSuccAboveEquiv i).symm
  have he : (chartAway k n i).comp (chartHom k n i) = e.toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, chartHom_C, coeffToAway_eq_mk, chartAway_mk]
      simp [chartEval, e]
    · intro j
      obtain ⟨a, rfl⟩ := (finSuccAboveEquiv i).surjective j
      rw [RingHom.comp_apply, chartHom_X, chartCoord, chartAway_mk]
      simp [chartEval, e, finSuccAboveEquiv_apply]
      exact congrArg X ((finSuccAboveEquiv i).symm_apply_apply a).symm
  have h (a) : chartAway k n i (chartEquiv k n i a) = e a := DFunLike.congr_fun he a
  constructor
  · intro a b hab
    obtain ⟨v, rfl⟩ := (chartEquiv k n i).surjective a
    obtain ⟨w, rfl⟩ := (chartEquiv k n i).surjective b
    exact congrArg (chartEquiv k n i) (e.injective ((h v).symm.trans (hab.trans (h w))))
  · intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ⟨_, h a⟩

private instance (i : Fin (n+1)) : IsIso (CommRingCat.ofHom (chartAway k n i)) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (chartAway_bijective k n i)

instance (i : Fin (n+1)) : IsOpenImmersion (chart k n i) := by
  change IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (chartAway k n i)) ≫ Proj.awayι _ _ (X_mem_one k n i) Nat.one_pos)
  infer_instance

theorem chart_opensRange (i : Fin (n+1)) :
    (chart k n i).opensRange = Proj.basicOpen (polyGrading k n) (X i) := by
  change (Spec.map (CommRingCat.ofHom (chartAway k n i)) ≫
    Proj.awayι _ _ (X_mem_one k n i) Nat.one_pos).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

end

end DelPezzo.QuadricCoordinates
