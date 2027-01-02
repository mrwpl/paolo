import RationalCurves.PolynomialCoordinates
import RationalCurves.DualFrames
import RationalCurves.WeightedSubstitution
import MiyaokaMori.AlgebraicGeometry.Proj.WeightedProj.WeightedPolynomialAtlasReindex

/-! Affine coordinates for the weighted symmetric algebra of an arbitrary
vector bundle, rather than only copies of one line. The coframe is the
actual dual sheaf coframe; the overlap substitution is the tangent matrix.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module MvPolynomial
open Scheme.weightedSymAlgebra
universe u
namespace RationalCurves.JetAlgebra.Symmetric
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

attribute [local instance] Scheme.weightedSymAlgebra.sectionsAlgebra

variable {Y : Scheme.{u}} {M : Y.Modules} [M.IsLocallyFree] [M.IsFiniteType]
  (k : ℕ) {r : ℕ} {U A B V : Y.Opens}
  (b : BundleFrame M U (Fin r)) (a : A ≤ U) (ha : IsAffineOpen A)

abbrev algebra (M : Y.Modules) [M.IsLocallyFree] [M.IsFiniteType] (k : ℕ) :=
  @Scheme.weightedSymAlgebra Y k (fun _ : Fin k => M) (fun _ => inferInstance)
    (fun _ => inferInstance)

def coframe : Basis (Fin r) Γ(Y,A) Γ(dual M,A) :=
  (b.dual.basis A a).map (Ambient.dualLinear M A)

omit [M.IsLocallyFree] [M.IsFiniteType] in
theorem coframe_res (h : B ≤ A) (j : Fin r) :
    (dual M).res h (coframe b a j) = coframe b (h.trans a) j := by
  unfold coframe
  rw [Basis.map_apply, Basis.map_apply]
  have hh := Pfaffian.res_apply (dualSheafIsoOld M).hom h (b.dual.basis A a j)
  rw [BundleFrame.compat] at hh
  exact hh.symm

omit [M.IsLocallyFree] [M.IsFiniteType] in
theorem coframe_change (c : BundleFrame M V (Fin r)) (d : A ≤ V) (j : Fin r) :
    coframe b a j = ∑ l, (b.basis A a).toMatrix (c.basis A d) j l • coframe c d l := by
  have h := (c.restrict d).covector_expansion ((b.restrict a).covector j)
  have hh : (b.restrict a).covector j =
      ∑ l, (b.basis A a).toMatrix (c.basis A d) j l • (c.restrict d).covector l := by
    simpa only [BundleFrame.coordinate, BundleFrame.restrict, Basis.toMatrix_apply] using h.symm
  simpa only [coframe, Basis.map_apply, BundleFrame.dual, BundleFrame.dualBasis_apply,
    map_sum, _root_.map_smul] using congrArg (Ambient.dualLinear M A) hh

def polys : (algebra M k).sectionsRing A ≃+* MvPolynomial (Fin k × Fin r) Γ(Y,A) :=
  (Ambient.polys (fun _ : Fin k => M) ha (fun _ => coframe b a)).trans
    (MvPolynomial.renameEquiv _ (Equiv.sigmaEquivProd (Fin k) (Fin r))).toRingEquiv

theorem polys_weight (m : ℕ) (z : (algebra M k).sectionsRing A) :
    z ∈ (algebra M k).sectionsGrading A m ↔
      (polys k b a ha z).IsWeightedHomogeneous (fun x => x.1.val+1) m := by
  let e := Equiv.sigmaEquivProd (Fin k) (Fin r)
  refine (Ambient.polys_weight (fun _ : Fin k => M) ha (fun _ => coframe b a) m z).trans ?_
  change _ ↔ IsWeightedHomogeneous (fun x => x.1.val+1)
    (rename e (Ambient.polys (fun _ : Fin k => M) ha (fun _ => coframe b a) z)) m
  constructor
  · exact fun p => p.rename_of e.injective (fun _ => rfl)
  · intro p
    have p' := p.rename_of e.symm.injective (w' := fun x => x.1.val+1) (fun _ => rfl)
    rwa [rename_rename, Equiv.symm_comp_self, rename_id] at p'

theorem polys_scalar (x : Γ(Y,A)) :
    polys k b a ha ((algebra M k).sectionsUnitHom A x) = MvPolynomial.C x := by
  change rename (Equiv.sigmaEquivProd (Fin k) (Fin r))
    (Ambient.polys (fun _ : Fin k => M) ha (fun _ => coframe b a)
      ((algebra M k).sectionsUnitHom A x)) = _
  rw [Ambient.polys_scalar, rename_C]

def variableSection (q : Fin k) (j : Fin r) : (algebra M k).sectionsRing A :=
  genSections (fun _ : Fin k => M) A q (coframe b a j)

theorem polys_generator (q : Fin k) (j : Fin r) :
    polys k b a ha (variableSection k b a q j) = X (q,j) := by
  change rename (Equiv.sigmaEquivProd (Fin k) (Fin r))
    (Ambient.polys (fun _ : Fin k => M) ha (fun _ => coframe b a)
      (genSections (fun _ : Fin k => M) A q (coframe b a j))) = _
  rw [Ambient.polys_generator, rename_X]
  rfl

theorem variableSection_res (h : B ≤ A) (q : Fin k) (j : Fin r) :
    (algebra M k).sectionsRestrictHom h (variableSection k b a q j) =
      variableSection k b (h.trans a) q j := by
  unfold variableSection genSections
  rw [Scheme.GradedQCAlgebra.sectionsRestrictHom_ofPiece]
  apply congrArg
  change ((algebra M k).part (q.val+1)).res h
    ((genIncl (fun _ : Fin k => M) q).app A (coframe b a j)) = _
  rw [← Pfaffian.res_apply]
  exact congrArg ((genIncl (fun _ : Fin k => M) q).app B) (coframe_res b a h j)

theorem polys_symm_C (x : Γ(Y,A)) :
    (polys k b a ha).symm (MvPolynomial.C x) = (algebra M k).sectionsUnitHom A x :=
  (polys k b a ha).symm_apply_eq.mpr (polys_scalar k b a ha x).symm

theorem polys_symm_X (q : Fin k) (j : Fin r) :
    (polys k b a ha).symm (X (q,j)) = variableSection k b a q j :=
  (polys k b a ha).symm_apply_eq.mpr (polys_generator k b a ha q j).symm

theorem polys_res (hb : IsAffineOpen B) (h : B ≤ A) (z : (algebra M k).sectionsRing A) :
    polys k b (h.trans a) hb ((algebra M k).sectionsRestrictHom h z) =
      MvPolynomial.map (restriction h) (polys k b a ha z) := by
  let f := polys k b a ha
  have ee : (polys k b (h.trans a) hb).toRingHom.comp
      (((algebra M k).sectionsRestrictHom h).comp f.symm.toRingHom) =
      MvPolynomial.map (restriction h) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        polys_symm_C, Scheme.GradedQCAlgebra.sectionsUnitHom_naturality, polys_scalar, map_C]
      rfl
    · rintro ⟨q,j⟩
      simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        polys_symm_X, variableSection_res, polys_generator, map_X]
  have hh := DFunLike.congr_fun ee (f z)
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] using hh

theorem variableSection_change (c : BundleFrame M V (Fin r)) (d : A ≤ V)
    (q : Fin k) (j : Fin r) :
    variableSection k b a q j =
      ∑ l, (b.basis A a).toMatrix (c.basis A d) j l • variableSection k c d q l := by
  change genLinear (fun _ : Fin k => M) A q (coframe b a j) = _
  rw [coframe_change b a c d, map_sum]
  exact Finset.sum_congr rfl (fun l _ => (genLinear _ _ q).map_smul _ _)

theorem polys_change (c : BundleFrame M V (Fin r)) (d : A ≤ V)
    (z : (algebra M k).sectionsRing A) :
    polys k c d ha z =
      Weights.substitute k ((b.basis A a).toMatrix (c.basis A d)) (polys k b a ha z) := by
  let f := polys k b a ha
  have ee : (polys k c d ha).toRingHom.comp f.symm.toRingHom =
      (Weights.substitute k ((b.basis A a).toMatrix (c.basis A d))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        polys_symm_C, polys_scalar, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Weights.substitute_C]
    · rintro ⟨q,j⟩
      simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        polys_symm_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Weights.substitute_X]
      rw [variableSection_change k b a c d, map_sum]
      simp only [smul_def', map_mul, polys_scalar, polys_generator,
        Weights.linearForm]
  have hh := DFunLike.congr_fun ee (f z)
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hh

end
end RationalCurves.JetAlgebra.Symmetric
