import FanoThreefolds.NativeGenusTenRecognitionFirstMember
import FanoThreefolds.NativeGenusTenRecognitionNondegenerate
import FanoThreefolds.NativeGenusTenRecognitionCutDegree
import FanoThreefolds.NativeGenusTenConstructionFlagDegree
import FanoThreefolds.NativeGenusTenConstructionPicard
import FanoThreefolds.RecognitionSectionsCohomology

/-! Two independent hyperplanes cut properly on the split adjoint fivefold.
The first member is integral. The kernel on the first member is contained
in the image of global functions by the Cartier exact sequence. -/

open AlgebraicGeometry CategoryTheory Module Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut (equationIdeal cutTwist cutTwistInvertible
  cutBaseInvertible cutIdeal_eq_comap cutSection)

universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition.Slice
open LowGenus
open GenusTen (adjointIdeal)
open GenusTen.Adjoint (embedding ambient ambient_integral ambient_smooth_dimension
  ambient_dimension ambient_twist_surjective twistHom twistHom_apply hyperplane_ample)

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  recognitionDivisorInvertible cutBaseInvertible cutTwistInvertible
  MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem scalar_obstruction {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (f : A →ₗ[k] B) (one : finrank k A = 1)
    (v : Fin 2 → B) (ind : LinearIndependent k v) (hit : ∀ i, ∃ a, f a = v i) : False := by
  letI : Module.Finite k A := Module.finite_of_finrank_pos (by rw [one]; decide)
  have le : Submodule.span k (Set.range v) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hit i
  have bound := (Submodule.finrank_mono le).trans (f.finrank_range_le.trans_eq one)
  rw [finrank_span_eq_card ind,Fintype.card_fin] at bound
  exact (by decide : ¬ (2:ℕ) ≤ 1) bound

variable [IsAlgClosed k]

set_option maxHeartbeats 560000 in
private theorem two_vanishing [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t)
    (v : Fin 2 → globalSectionsOverField k s H) (ind : LinearIndependent k v)
    (van : ∀ a, zeroScheme X H (v a) ≤ zeroScheme X H (t.eval (op ⊤))) : False := by
  let D := zeroScheme X H (t.eval (op ⊤))
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let F : O ⟶ H := H.unitHomEquiv.symm t
  let G := (Scheme.Modules.pullbackPushforwardAdjunction D.subschemeι).unit.app H
  obtain ⟨w,seq⟩ := shortExact_zeroScheme_of_isRegularSection X H t reg
  letI : Mono F := seq.mono_f
  have one : finrank k (globalSectionsOverField k s O) = 1 :=
    (finrank_globalSectionsOverField k s O).trans (recognitionConstantRank s)
  apply scalar_obstruction (globalSectionsOverFieldMap k s F).hom one v ind
  intro a
  refine Stacks.AlgebraicGeometry.Modules.exists_app_eq_of_exact F G w seq.exact ⊤ (v a) ?_
  change (ConcreteCategory.hom (((Scheme.Modules.pullbackPushforwardAdjunction
    D.subschemeι).unit.app H).app ⊤)) (v a) = 0
  rw [← pullbackGlobalSections_eq_unit]
  apply (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H (v a) D.subschemeι).mpr
  rw [factorsThrough_ideal_iff_ideal_le_ker,D.ker_subschemeι]
  exact van a

private theorem read_cut (j : X ⟶ Space k 13) (F : polyGrading k 13 1) :
    (cutSection j ⟨1,F⟩).eval (op ⊤) = restrictForms j 1 F :=
  (Stacks.SheafOfModules.sectionsOfTop_eval_top _ _).trans
    (pullbackGlobalSections_eq_pullbackSectionTop j _ _)

set_option maxHeartbeats 550000 in
private theorem second_proper [IsIntegral X] (j : X ⟶ Space k 13) [IsClosedImmersion j]
    (inj : Function.Injective (restrictForms j 1))
    (L : Fin 2 → polyGrading k 13 1) (ind : LinearIndependent k L) :
    ¬ equationIdeal (L 1) ≤ ((stepIdeal j (L 0)).subschemeι ≫ j).ker := by
  let p := j ≫ projToSpecCoeff k 13
  letI : IsProper p := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 13))
  let D := stepIdeal j (L 0)
  let v := restrictForms j 1 ∘ L
  have iv : LinearIndependent k v := ind.map' _ (LinearMap.ker_eq_bot.mpr inj)
  have r : IsRegularSection _ _ (cutSection j ⟨1,L 0⟩) :=
    isRegularSection_of_eval_top_ne_zero (cutTwist j 1) _ ((read_cut j _).trans_ne (iv.ne_zero 0))
  intro bad
  refine two_vanishing p (cutTwist j 1) (cutSection j ⟨1,L 0⟩) r v iv ?_
  intro a
  have le : equationIdeal (L a) ≤ (D.subschemeι ≫ j).ker := by
    fin_cases a
    · exact le_sup_right.trans_eq (step_kernel j (L 0)).symm
    exact bad
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le,D.ker_subschemeι] at le
  change zeroScheme X (cutTwist j 1) (restrictForms j 1 (L a)) ≤ D
  have eq := congrArg (zeroScheme X (cutTwist j 1)) (read_cut j (L a))
  exact eq.symm.le.trans ((cutIdeal_eq_comap j ⟨1,L a⟩).le.trans le)

variable [CharZero k]

theorem injective_ambient (k : Type u) [Field k] [CharZero k] :
    Function.Injective (restrictForms (embedding k) 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro F h
  exact linear_zero_of_below F (((equationIdeal_le_iff (embedding k) F).mpr h).trans_eq
    (Scheme.IdealSheafData.ker_subschemeι (adjointIdeal k)))

/-- Independence survives on the ambient scheme. Thus the second form
is nonzero on the actual first cut. -/
theorem proper_pair (L : Fin 2 → polyGrading k 13 1) (ind : LinearIndependent k L) :
    (¬ equationIdeal (L 0) ≤ (embedding k).ker) ∧
    ¬ equationIdeal (L 1) ≤ ((stepIdeal (embedding k) (L 0)).subschemeι ≫ embedding k).ker := by
  letI := ambient_integral k
  refine ⟨fun h => ind.ne_zero 0 ?_,second_proper (embedding k) (injective_ambient k) L ind⟩
  exact injective_ambient k (((equationIdeal_le_iff (embedding k) _).mp h).trans (map_zero _).symm)

set_option maxHeartbeats 600000 in
theorem first_integral (F : polyGrading k 13 1)
    (proper : ¬ equationIdeal F ≤ (embedding k).ker)
    [Nonempty (stepIdeal (embedding k) F).subscheme] :
    IsIntegral (stepIdeal (embedding k) F).subscheme := by
  let j := embedding k
  let s := j ≫ projToSpecCoeff k 13
  let H := cutTwist j 1
  letI : IsIntegral (ambient k) := ambient_integral k
  letI : IsProper s := inferInstanceAs (IsProper (embedding k ≫ projToSpecCoeff k 13))
  letI : SmoothOfRelativeDimension 5 s := ambient_smooth_dimension k
  letI : Smooth s := SmoothOfRelativeDimension.smooth 5 s
  letI invH : Stacks.Ample.IsInvertibleModule (ambient k) H := cutTwistInvertible j 1
  let h := (ambient k).picardClass H invH
  have gen : Function.Surjective (zmultiplesHom (ambient k).picardGroup h) := by
    intro c
    obtain ⟨n,hn⟩ := ambient_twist_surjective k c
    refine ⟨n,?_⟩
    change n • h = c
    rw [← show twistHom j 1 = h from twistHom_apply j 1]
    exact (DFunLike.congr_fun ((zmultiplesHom (ambient k).picardGroup).apply_symm_apply
      (twistHom j)) n).trans hn
  have nz : (cutSection j ⟨1,F⟩).eval (op ⊤) ≠ 0 :=
    (read_cut j F).trans_ne (fun e => proper ((equationIdeal_le_iff j F).mpr e))
  exact primitive_member s (ambient_dimension k) H (hyperplane_ample j) gen
    (cutSection j ⟨1,F⟩) nz

end FanoThreefolds.PanelE.GenusTenRecognition.Slice
