import FanoThreefolds.PanelEQuartic
import FanoThreefolds.PanelBRemainingProposals

section
/-! The incidence family of bidegree (4,1) and its polynomial coefficient points. -/
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules.TensorStalkRingedSpace (toTensorSheafSection)
open scoped TensorProduct

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible
noncomputable section

abbrev Exponents := Stacks.UniversalForms.Exponents 4 4
abbrev CoefficientIndex := Stacks.UniversalForms.CoeffIndex 4 1 4

variable (k : Type u) [Field k]

abbrev coefficientGrading := MvPolynomial.homogeneousSubmodule CoefficientIndex k
abbrev coefficientProjectiveSpace : Scheme.{u} := Proj (coefficientGrading k)
abbrev ambientProjectiveSpace : Scheme.{u} := Proj (polyGrading k 4)

def coefficientStructure : coefficientProjectiveSpace k ⟶ Spec (.of k) :=
  Proj.toSpecZero (coefficientGrading k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k ↥(coefficientGrading k 0)))

abbrev productScheme : Scheme.{u} :=
  pullback (projToSpecCoeff k 4) (coefficientStructure k)

abbrev firstProjection : productScheme k ⟶ ambientProjectiveSpace k :=
  pullback.fst (projToSpecCoeff k 4) (coefficientStructure k)

abbrev secondProjection : productScheme k ⟶ coefficientProjectiveSpace k :=
  pullback.snd (projToSpecCoeff k 4) (coefficientStructure k)

abbrev ambientQuarticLine : (ambientProjectiveSpace k).Modules :=
  twistingSheaf (polyGrading k 4) (4 : ℤ)

abbrev coefficientLine : (coefficientProjectiveSpace k).Modules :=
  twistingSheaf (coefficientGrading k) (1 : ℤ)

abbrev pulledAmbientLine : (productScheme k).Modules :=
  (Scheme.Modules.pullback (firstProjection k)).obj (ambientQuarticLine k)

abbrev pulledCoefficientLine : (productScheme k).Modules :=
  (Scheme.Modules.pullback (secondProjection k)).obj (coefficientLine k)

/-- The literal sheaf tensor product pr1*O(4) tensor pr2*O(1), without an unchosen
monoidal instance. This is the same spelling consumed by toTensorSheafSection. -/
abbrev universalLine : (productScheme k).Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨(productScheme k).toRingedSpace.presheaf, (productScheme k).toRingedSpace.IsSheaf⟩).obj
      (pulledAmbientLine k)).obj (pulledCoefficientLine k)

instance ambientQuarticLine_isInvertible :
    Stacks.Ample.IsInvertibleModule (Proj (polyGrading k 4)) (ambientQuarticLine k) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) 4

instance coefficientLine_isInvertible :
    Stacks.Ample.IsInvertibleModule (coefficientProjectiveSpace k) (coefficientLine k) := by
  apply Stacks.AlgebraicGeometry.Tag0B5QAmpleRoute.isInvertibleModule_twistingSheaf_of_adjoin_degree_one
  have range_one : Set.range (fun f : coefficientGrading k 1 => (f : MvPolynomial CoefficientIndex k)) =
      (coefficientGrading k 1 : Set (MvPolynomial CoefficientIndex k)) := Subtype.range_coe
  rw [range_one]
  exact MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top CoefficientIndex k

instance pulledAmbientLine_isInvertible :
    Stacks.Ample.IsInvertibleModule (productScheme k) (pulledAmbientLine k) :=
  Stacks.Divisors.pullback_isInvertible _ _

instance pulledCoefficientLine_isInvertible :
    Stacks.Ample.IsInvertibleModule (productScheme k) (pulledCoefficientLine k) :=
  Stacks.Divisors.pullback_isInvertible _ _

instance universalLine_isInvertible :
    Stacks.Ample.IsInvertibleModule (productScheme k) (universalLine k) := by
  let W := productScheme k
  let L := pulledAmbientLine k
  let M := pulledCoefficientLine k
  letI : Stacks.SheafOfModules.IsInvertible W.presheaf W.ringCatIsSheaf L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
  letI : Stacks.SheafOfModules.IsInvertible W.presheaf W.ringCatIsSheaf M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
    (Stacks.SheafOfModules.isInvertible_tensorSheaf W.presheaf W.ringCatIsSheaf L M)

def quarticMonomial (e : Exponents) : polyGrading k 4 4 :=
  ⟨MvPolynomial.monomial e.1 1, (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (MvPolynomial.isHomogeneous_monomial _
      (Stacks.UniversalForms.degree_of_mem_exponents 4 4 e.2))⟩

def coefficientLinearForm (e : Exponents) : coefficientGrading k 1 :=
  ⟨MvPolynomial.X (0, e), (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (MvPolynomial.isHomogeneous_X k (0, e))⟩

/-- The actual universal section is the sum of the tensor products a_e times x^e.
The a_e are sections of O(1), not global functions on coefficient projective space. -/
def universalSection : Γ(universalLine k, ⊤) :=
  ∑ e : Exponents,
    toTensorSheafSection (productScheme k).toRingedSpace
      (pulledAmbientLine k) (pulledCoefficientLine k) (op ⊤)
      ((pullbackGlobalSections (firstProjection k) (ambientQuarticLine k)
          (degreeSection (polyGrading k 4) 4 (quarticMonomial k e))) ⊗ₜ[Γ(productScheme k, ⊤)]
        (pullbackGlobalSections (secondProjection k) (coefficientLine k)
          (degreeSection (coefficientGrading k) 1 (coefficientLinearForm k e))))

def universalIdeal : (productScheme k).IdealSheafData :=
  zeroScheme (productScheme k) (universalLine k) (universalSection k)

theorem universalIdeal_isLocallyPrincipal :
    Stacks.Divisors.IsLocallyPrincipal (universalIdeal k) :=
  AlgebraicGeometry.isLocallyPrincipal_zeroScheme _ _ _

abbrev universalScheme : Scheme.{u} := (universalIdeal k).subscheme
abbrev universalInclusion : universalScheme k ⟶ productScheme k :=
  (universalIdeal k).subschemeι

def universalProjection : universalScheme k ⟶ coefficientProjectiveSpace k :=
  universalInclusion k ≫ secondProjection k


end
end FanoThreefolds.PanelE.QuarticFamily
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily.Points
noncomputable section

abbrev CoefficientIndex := Stacks.UniversalForms.CoeffIndex 4 1 4

variable (k : Type u) [Field k]

abbrev coefficientGrading := MvPolynomial.homogeneousSubmodule CoefficientIndex k

/-- Send a_e to c_e t, so the source coefficient degree becomes the usual degree in t. -/
def coefficientLineHom (c : CoefficientIndex → k) : coefficientGrading k →+*ᵍ polyGrading k 0 where
  __ := MvPolynomial.eval₂Hom MvPolynomial.C (fun e => C (c e) * X (0 : Fin 1))
  map_mem hp := (MvPolynomial.mem_homogeneousSubmodule _ _).2 (by
    have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hp).aeval
      (fun e => C (c e) * X (0 : Fin 1))
      (fun e => (MvPolynomial.isHomogeneous_X k (0 : Fin 1)).C_mul (c e))
    simpa [one_mul] using h)

theorem coefficientLineHom_surjective (c : CoefficientIndex → k)
    (a : CoefficientIndex) (ha : c a ≠ 0) :
    Function.Surjective (coefficientLineHom k c) := by
  have hx : coefficientLineHom k c (C ((c a)⁻¹) * X a) = X (0 : Fin 1) := by
    rw [map_mul]
    change MvPolynomial.eval₂Hom C (fun e => C (c e) * X (0 : Fin 1)) (C ((c a)⁻¹)) *
      MvPolynomial.eval₂Hom C (fun e => C (c e) * X (0 : Fin 1)) (X a) = X (0 : Fin 1)
    rw [eval₂Hom_C,eval₂Hom_X']
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  intro q
  induction q using MvPolynomial.induction_on with
  | C r => exact ⟨C r, by simp [coefficientLineHom]⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by rw [map_add, hp', hq']⟩
  | mul_X p i hp =>
    obtain ⟨p', hp'⟩ := hp
    refine ⟨p' * (C ((c a)⁻¹) * X a), ?_⟩
    have hi : i = (0 : Fin (0 + 1)) := Fin.ext (by omega)
    rw [map_mul,hp',hx,hi]

/-- The point of homogeneous one-variable Proj is independent of the hypersurface degree. -/
abbrev zeroSpacePoint := FanoThreefolds.PanelB.CubicFamily.Points.zeroSpacePoint

def coefficientPoint (c : CoefficientIndex → k) (a : CoefficientIndex) (ha : c a ≠ 0) :
    Spec (.of k) ⟶ Proj (coefficientGrading k) :=
  zeroSpacePoint k ≫ Proj.map (coefficientLineHom k c)
    (Proj.irrelevant_le_map_of_surjective _ (coefficientLineHom_surjective k c a ha))


end
end FanoThreefolds.PanelE.QuarticFamily.Points
end
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff coeffGradedHom
  irrelevant_le_map_coeffGradedHom mem_span_X_of_mem_homogeneousSubmodule)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.SheafOfModules (schemeTensorPower)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily
noncomputable section

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

def coefficientScalarHom : coefficientGrading k →+*ᵍ coefficientGrading K where
  toRingHom := MvPolynomial.map (algebraMap k K)
  map_mem hx := MvPolynomial.IsHomogeneous.map hx _

theorem coefficientScalar_irrelevant :
    HomogeneousIdeal.irrelevant (coefficientGrading K) ≤
      (HomogeneousIdeal.irrelevant (coefficientGrading k)).map (coefficientScalarHom k K) := by
  refine Stacks.AlgebraicGeometry.ProjShared.irrelevant_le_map_of_mem_span _ _ _ (fun d hd g hg => ?_)
  refine Ideal.span_mono ?_ (mem_span_X_of_mem_homogeneousSubmodule hd hg)
  rintro _ ⟨i,rfl⟩
  exact ⟨X i, Set.mem_biUnion (Set.mem_Ioi.mpr Nat.zero_lt_one)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _)), by
      exact MvPolynomial.map_X (algebraMap k K) i⟩

def coefficientScalarMap : coefficientProjectiveSpace K ⟶ coefficientProjectiveSpace k :=
  Proj.map (coefficientScalarHom k K) (coefficientScalar_irrelevant k K)

def ambientScalarMap : ambientProjectiveSpace K ⟶ ambientProjectiveSpace k :=
  Proj.map (coeffGradedHom k 4 (algebraMap k K)) (irrelevant_le_map_coeffGradedHom k 4 _)

def scalarStructure : Spec (.of K) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

def coefficientTuple (F : polyGrading K 4 4) (a : CoefficientIndex) : K :=
  F.val.coeff a.2.val

def parameterPoint (F : polyGrading K 4 4) (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0) :
    Spec (.of K) ⟶ coefficientProjectiveSpace k :=
  Points.coefficientPoint K (coefficientTuple K F) a ha ≫ coefficientScalarMap k K

abbrev polarization (k : Type u) [Field k] : (universalScheme k).Modules :=
  (Scheme.Modules.pullback (universalInclusion k ≫ firstProjection k)).obj
    (twistingSheaf (polyGrading k 4) (1 : ℤ))

/-- Actual Cartesian fibers, required over every extension in the original universe.
The displayed two triangles and line-bundle isomorphism fix the ambient embedding and polarization. -/
def HasQuarticFiber (F : polyGrading K 4 4) (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0) : Prop :=
  let j := (quarticAuxiliaryIdeal F).subschemeι
  let p := parameterPoint k K F a ha
  p ≫ coefficientStructure k = scalarStructure k K ∧
    ∃ f : (quarticAuxiliaryIdeal F).subscheme ⟶ universalScheme k,
      IsPullback f (j ≫ projToSpecCoeff K 4) (universalProjection k) p ∧
      f ≫ universalInclusion k ≫ firstProjection k = j ≫ ambientScalarMap k K ∧
      Nonempty ((Scheme.Modules.pullback f).obj (polarization k) ≅ restrictedTwist j 1)

/-- The complete projective quartic-parameter locus over the original field.
The specified member is the Fermat equation, and each point carries its
actual Cartesian polarized equation fibre. -/
def QuarticParameterFamilyStatement : Prop :=
  Fintype.card CoefficientIndex = 70 ∧
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
      ∃ U : (coefficientProjectiveSpace k).Opens,
        (∃ (a : CoefficientIndex) (ha : coefficientTuple k (fermatQuarticEquation k) a ≠ 0),
          parameterPoint k k (fermatQuarticEquation k) a ha (IsLocalRing.closedPoint k) ∈ U) ∧
        SmoothOfRelativeDimension 3 (universalProjection k ∣_ U) ∧
        IsProper (universalProjection k ∣_ U) ∧
        ∀ (K : Type u) [Field K] [Algebra k K] (F : polyGrading K 4 4),
          F.val ≠ 0 → (∃ a : CoefficientIndex, coefficientTuple K F a ≠ 0) ∧
          ∀ (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0),
            HasQuarticFiber k K F a ha ∧
            (parameterPoint k K F a ha (IsLocalRing.closedPoint K) ∈ U ↔
              Smooth ((quarticAuxiliaryIdeal F).subschemeι ≫ projToSpecCoeff K 4)) ∧
            (∀ [IsAlgClosed K], parameterPoint k K F a ha (IsLocalRing.closedPoint K) ∈ U →
              QuarticThreefoldConclusion (quarticAuxiliaryIdeal F).subschemeι) ∧
            ∀ (G : polyGrading K 4 4) (b : CoefficientIndex) (hb : coefficientTuple K G b ≠ 0)
              (c : Kˣ), G.val = (c : K) • F.val → parameterPoint k K G b hb = parameterPoint k K F a ha

/-- The same contract using the literal five-variable quartic coefficient
index, fibre arrows, zero scheme, and the restricted projective twisting sheaf. -/
def ExpandedQuarticParameterFamily : Prop :=
  Fintype.card (Stacks.UniversalForms.CoeffIndex 4 1 4) = 70 ∧
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
      ∃ U : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule
        (Fin 1 × Stacks.UniversalForms.Exponents 4 4) k)).Opens,
        (∃ (j : CoefficientIndex) (hj : (fermatQuarticEquation k).val.coeff j.2.val ≠ 0),
          ((Points.coefficientPoint k (fun i => (fermatQuarticEquation k).val.coeff i.2.val) j hj) ≫
            coefficientScalarMap k k) (IsLocalRing.closedPoint k) ∈ U) ∧
        SmoothOfRelativeDimension 3 (((universalIdeal k).subschemeι ≫ secondProjection k) ∣_ U) ∧
        IsProper (((universalIdeal k).subschemeι ≫ secondProjection k) ∣_ U) ∧
        ∀ (K : Type u) [Field K] [Algebra k K] (G : polyGrading K 4 4),
          (G : MvPolynomial (Fin 5) K) ≠ 0 → (∃ i : CoefficientIndex, G.val.coeff i.2.val ≠ 0) ∧
          ∀ (i : CoefficientIndex) (hi : G.val.coeff i.2.val ≠ 0),
            let q := Points.coefficientPoint K (fun m => G.val.coeff m.2.val) i hi ≫ coefficientScalarMap k K
            let j := (quarticAuxiliaryIdeal G).subschemeι
            let s := j ≫ projToSpecCoeff K 4
            (q ≫ coefficientStructure k = Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧
              ∃ f : (quarticAuxiliaryIdeal G).subscheme ⟶ (universalIdeal k).subscheme,
                IsPullback f s ((universalIdeal k).subschemeι ≫ secondProjection k) q ∧
                f ≫ (universalIdeal k).subschemeι ≫ firstProjection k = j ≫ ambientScalarMap k K ∧
                Nonempty ((Scheme.Modules.pullback f).obj
                  ((Scheme.Modules.pullback ((universalIdeal k).subschemeι ≫ firstProjection k)).obj
                    (twistingSheaf (polyGrading k 4) 1)) ≅
                  (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading K 4) 1))) ∧
            (q (IsLocalRing.closedPoint K) ∈ U ↔ Smooth s) ∧
            (∀ [IsAlgClosed K], q (IsLocalRing.closedPoint K) ∈ U → QuarticThreefoldConclusion j) ∧
            ∀ (G' : polyGrading K 4 4) (a' : CoefficientIndex) (ha' : G'.val.coeff a'.2.val ≠ 0)
              (v : Kˣ), (G' : MvPolynomial (Fin 5) K) = (v : K) • G.val →
                Points.coefficientPoint K (fun m => G'.val.coeff m.2.val) a' ha' ≫ coefficientScalarMap k K = q

set_option maxRecDepth 8000 in
example : QuarticParameterFamilyStatement.{u} = ExpandedQuarticParameterFamily.{u} := rfl

end
end FanoThreefolds.PanelE.QuarticFamily
end
