import FanoThreefolds.PanelEPointProjAtlasCoefficients
import FanoThreefolds.PanelEPointProjSurjectivity
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

open AlgebraicGeometry
open Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped TensorProduct

noncomputable section
namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ)
  (F : ∀ a, polyGrading k n (d a)) (K : Type v) [Field K] [Algebra k K]

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

section ScalarComparison

universe uE uL uA uB
variable {E : Type uE} {L : Type uL} {A : Type uA} {B : Type uB} [Field E] [Field L] [Algebra E L]
  [CommRing A] [CommRing B] [Algebra E A] [Algebra L B]

private def fromScalarExtension (e : L ⊗[E] A ≃ₐ[L] B) : A →+* B :=
  e.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[E] L ⊗[E] A).toRingHom

private theorem fromScalarExtension_surjective (e : L ⊗[E] A ≃ₐ[L] B) :
    Function.Surjective (PrimeSpectrum.comap (fromScalarExtension e)) := by
  let w := (Algebra.TensorProduct.comm E A L).toRingEquiv.trans e.toRingEquiv
  have h : fromScalarExtension e = w.toRingHom.comp (algebraMap A (A ⊗[E] L)) := by
    apply RingHom.ext
    intro a
    change e ((1 : L) ⊗ₜ[E] a) = e (Algebra.TensorProduct.comm E A L (a ⊗ₜ[E] (1 : L)))
    rw [Algebra.TensorProduct.comm_tmul]
  rw [h, PrimeSpectrum.comap_comp]
  exact (PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := A ⊗[E] L)).comp
    (PrimeSpectrum.comapEquiv w).symm.surjective

end ScalarComparison

/-- The homogeneous coordinate ring for the finite list of specified equations. -/
abbrev equationRing := (MvPolynomial (Fin (n+1)) k) ⧸ (equationsIdeal d F).toIdeal

/-- The coefficient extension on homogeneous coordinate rings. The scalar
on the left of the tensor product is the original quotient ring. -/
def coefficientConeEquiv :
    equationRing d F ⊗[k] K ≃+* equationRing d (extendForms d F (algebraMap k K)) :=
  (Algebra.TensorProduct.comm k (equationRing d F) K).toRingEquiv.trans
    (pointBase_presentedChartEquiv K (fun a => (F a).val)).toRingEquiv

def coefficientConeRingHom :
    equationRing d F →+* equationRing d (extendForms d F (algebraMap k K)) :=
  fromScalarExtension (E := k) (L := K) (A := equationRing d F)
    (B := equationRing d (extendForms d F (algebraMap k K)))
    (pointBase_presentedChartEquiv K (fun a => (F a).val))

theorem coefficientConeRingHom_mk (p : MvPolynomial (Fin (n+1)) k) :
    coefficientConeRingHom d F K (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k K) p) := by
  exact (pointBase_presentedChartEquiv_tmul_mk K (fun a => (F a).val) (1 : K) p).trans
    (congrArg (Ideal.Quotient.mk _) (one_smul K _))

/-- The ring homomorphism on the two graded quotients sends each equation
and variable to its actual image under coefficient change. -/
def coefficientGradedHom : quotientGrading (equationsIdeal d F) →+*ᵍ
    quotientGrading (equationsIdeal d (extendForms d F (algebraMap k K))) where
  __ := coefficientConeRingHom d F K
  map_mem := by
    intro i a ha
    obtain ⟨p,hp,rfl⟩ := (mem_quotientGrading_iff (equationsIdeal d F) a).1 ha
    rw [coefficientConeRingHom_mk]
    exact mk_mem_quotientGrading _ (hp.map (algebraMap k K))

private theorem irrelevant_le_quotient_variables {L : Type*} [Field L] {q : ℕ}
    (I : HomogeneousIdeal (polyGrading L q)) :
    (HomogeneousIdeal.irrelevant (quotientGrading I)).toIdeal ≤
      Ideal.span (Set.range fun i : Fin (q+1) => quotientMk I (MvPolynomial.X i)) := by
  have cover := Proj.irrelevant_le_map_of_surjective (quotientMk I) (surjective_quotientMk I)
  refine (toIdeal_le_toIdeal_iff.mpr cover).trans ?_
  rw [HomogeneousIdeal.toIdeal_map]
  refine (Ideal.map_mono (Stacks.AlgebraicGeometry.ProjPolyChart.irrelevant_le_span_X L q)).trans ?_
  rw [Ideal.map_span, ← Set.range_comp]
  exact le_rfl

/-- The homogeneous coordinate map carries the whole irrelevant ideal to
the irrelevant ideal of the extended quotient, including for empty Proj. -/
theorem coefficientGradedHom_irrelevant :
    (HomogeneousIdeal.irrelevant (quotientGrading (equationsIdeal d F))).map
        (coefficientGradedHom d F K) =
      HomogeneousIdeal.irrelevant (quotientGrading (equationsIdeal d (extendForms d F (algebraMap k K)))) := by
  let I := equationsIdeal d F
  let J := equationsIdeal d (extendForms d F (algebraMap k K))
  let f := coefficientGradedHom d F K
  apply le_antisymm
  · apply (HomogeneousIdeal.map_le_iff_le_comap f).2
    apply toIdeal_le_toIdeal_iff.mp
    apply (HomogeneousIdeal.toIdeal_irrelevant_le (quotientGrading I)).2
    intro i hi x hx
    exact HomogeneousIdeal.mem_irrelevant_of_mem (quotientGrading J) hi (f.map_mem hx)
  · apply toIdeal_le_toIdeal_iff.mp
    refine (irrelevant_le_quotient_variables J).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    have hx : quotientMk I (MvPolynomial.X i) ∈
        (HomogeneousIdeal.irrelevant (quotientGrading I)).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem (quotientGrading I) Nat.one_pos
        (mk_mem_quotientGrading I (MvPolynomial.isHomogeneous_X k i))
    have raw : coefficientConeRingHom d F K (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) =
        Ideal.Quotient.mk J.toIdeal (MvPolynomial.X i) :=
      (coefficientConeRingHom_mk d F K (MvPolynomial.X i)).trans
        (congrArg (Ideal.Quotient.mk J.toIdeal) (MvPolynomial.map_X (algebraMap k K) i))
    have eqn : f (quotientMk I (MvPolynomial.X i)) = quotientMk J (MvPolynomial.X i) := by
      change coefficientConeRingHom d F K (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) =
        Ideal.Quotient.mk J.toIdeal (MvPolynomial.X i)
      exact raw
    let T : Ideal (MvPolynomial (Fin (n+1)) K ⧸ J.toIdeal) :=
      (HomogeneousIdeal.irrelevant (quotientGrading I)).toIdeal.map f
    change quotientMk J (MvPolynomial.X i) ∈ T
    exact (congrArg (fun z => z ∈ T) eqn).mp (Ideal.mem_map_of_mem f hx)

/-- Lying over for the coefficient map on the original homogeneous
cones, by faithful flatness of the field extension and its base change. -/
theorem coefficientCone_comap_surjective :
    Function.Surjective (PrimeSpectrum.comap (coefficientGradedHom d F K).toRingHom) :=
  fromScalarExtension_surjective (E := k) (L := K) (A := equationRing d F)
    (B := equationRing d (extendForms d F (algebraMap k K)))
    (pointBase_presentedChartEquiv K (fun a => (F a).val))

/-- The continuous map of the actual projective quotients over independently
universed fields, obtained by contraction of homogeneous primes. -/
def coefficientProjMap : ContinuousMap
    (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d (extendForms d F (algebraMap k K)))))
    (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))) :=
  ProjectiveSpectrum.comap (coefficientGradedHom d F K) (coefficientGradedHom_irrelevant d F K).ge

theorem coefficientProjMap_surjective : Function.Surjective (coefficientProjMap d F K) :=
  pointBase_proj_comap_surjective _ (coefficientGradedHom_irrelevant d F K)
    (coefficientCone_comap_surjective d F K)

/-- Irreducibility descends in the actual projective equation presentation,
without an identification of the two underlying topological spaces. -/
theorem irreducible_of_coefficientExtension
    [IrreducibleSpace (AlgebraicGeometry.Proj (quotientGrading
      (equationsIdeal d (extendForms d F (algebraMap k K)))))] :
    IrreducibleSpace (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))) :=
  Function.Surjective.irreducibleSpace (coefficientProjMap d F K).continuous
    (coefficientProjMap_surjective d F K)

end FanoThreefolds.PanelE.PointProjAtlas
