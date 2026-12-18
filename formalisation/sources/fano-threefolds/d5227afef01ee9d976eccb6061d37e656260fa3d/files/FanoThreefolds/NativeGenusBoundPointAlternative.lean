import FanoThreefolds.NativeGenusBoundSmallProjection
import FanoThreefolds.NativeGenusBoundCurveAlternative
import FanoThreefolds.NativeGenusBoundContractedDegree

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (divisorSheaf)
open ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Mori (degreeOn)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance pointAlternativeTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y T : Scheme.{u}} {n m : ℕ}

/-- A closed integral curve in a closed fibre, including its image under
the blowdown and the exact intersection with the exceptional divisor. -/
def ContractedPointCurve (s : Y ⟶ Spec (.of k)) [IsProper s] (I : Y.IdealSheafData)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (j : blowUp I ⟶ T) : Prop :=
  let f := blowUpToBase I
  let E := exceptionalIdeal I
  letI := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI := Stacks.Divisors.isInvertible_divisorSheaf E
  ∃ (D : (blowUp I).IdealSheafData) (t : T) (d : topologicalKrullDim D.subscheme = 1)
    (proper : IsProper (D.subschemeι ≫ f ≫ s)),
    letI := proper
    let φ := D.subschemeι ≫ f
    let b := degreeOn k (f ≫ s) D.subschemeι d.le (divisorSheaf E)
    IsIntegral D.subscheme ∧ IsClosed ({t} : Set T) ∧ Set.range (D.subschemeι ≫ j) = {t} ∧
      IsIntegral φ.image ∧ IsFinite φ.toImage ∧ (∃ c : D.subscheme, φ c ∈ I.support) ∧
      0 < b ∧ ∃ d' : topologicalKrullDim φ.image = 1, degreeOn k s φ.imageι d'.le H = 2 * b

set_option maxHeartbeats 500000 in
theorem point_alternative [IsLocallyNoetherian Y] (s : Y ⟶ Spec (.of k)) [IsProper s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (amp : Scheme.Modules.IsAmple Y H)
    (A : (blowUp p.ker).Modules) [Stacks.Ample.IsInvertibleModule _ A]
    (e : A ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj H)
    [IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] (d : topologicalKrullDim (blowUp p.ker) = 3)
    (j : blowUp p.ker ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = blowUpToBase p.ker ≫ s)
    (pol : PanelG.RegularCut.cutTwist j 1 ≅ A) (small : SmallFactorization (blowUpToBase p.ker ≫ s) j) :
    (IsFinite j ∧ Scheme.Modules.IsAmple _ A) ∨ ContractedPointCurve s p.ker H j := by
  obtain ⟨Z,ν,g,vz,nz,_,fin,_,proper,bir,_,fac,_⟩ := small
  letI : IsIntegral Z := vz.toIsVariety.toIsIntegral
  letI := nz
  letI := fin
  letI := proper
  let v := ν ≫ j.imageι
  letI : IsFinite v := inferInstanceAs (IsFinite (ν ≫ j.imageι))
  let L : (AlgebraicGeometry.Proj (polyGrading k m)).Modules := twistingSheaf (polyGrading k m) 1
  letI : Stacks.Ample.IsInvertibleModule _ L := PanelG.RegularCut.cutBaseInvertible k m 1
  have ample : Scheme.Modules.IsAmple _ L := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k m)
  rcases ample_or_contracted (blowUpToBase p.ker ≫ s) d (projToSpecCoeff k m) j tri L ample
      A pol g v bir fac with ⟨iso,a⟩ | ⟨D,z,dim,int,cl,range,zero⟩
  · letI := iso
    exact Or.inl ⟨by rw [← fac]; infer_instance,a⟩
  · letI := int
    have point : ∃ y : Y, (p.ker.support : Set Y) = {y} := by
      let t := Classical.arbitrary (Spec (.of k))
      refine ⟨p t,?_⟩
      rw [Scheme.Hom.support_ker,p.isClosedEmbedding.isClosed_range.closure_eq]
      exact Set.range_eq_singleton (fun y => congrArg (fun w => p w) (Subsingleton.elim y t))
    have closed : IsClosed ({v z} : Set (AlgebraicGeometry.Proj (polyGrading k m))) := by
      simpa only [Set.image_singleton] using v.isClosedMap ({z} : Set Z) cl
    have rng : Set.range (D.subschemeι ≫ j) = {v z} := by
      rw [← fac,← Category.assoc]
      change Set.range (v ∘ (D.subschemeι ≫ g)) = _
      rw [Set.range_comp,range,Set.image_singleton]
    exact Or.inr ⟨D,v z,dim,inferInstance,int,closed,rng,
      contracted_image_degree s p.ker point H amp A e D.subschemeι dim zero⟩

set_option maxHeartbeats 500000 in
/-- The intrinsic point construction either has ample anticanonical class
on the blowup or supplies a curve through the point of degree twice its
exceptional intersection. Both alternatives refer to the same projection. -/
theorem exists_point_alternative [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n) :
    let H := sheafDual (canonicalBundle s)
    letI : IsProper s := isProper_of_isProjectiveMorphism s variety.isProjective
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    ∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧ p.ker ≠ ⊥ ∧
      let f := blowUpToBase p.ker
      let q := f ≫ s
      ∃ (proj : IsProjectiveVariety k q) (sm : Smooth q) (d : topologicalKrullDim (blowUp p.ker) = 3),
        letI := proj
        letI := sm
        letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
        let A := sheafDual (canonicalBundle q)
        letI := PanelG.threefoldAnticanonicalInvertible q d
        Nonempty (A ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅ (Scheme.Modules.pullback f).obj H) ∧
        Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) ∧
        selfIntersectionNumber k q (𝟙 _) 3 d.le A = 2 * (n : ℤ) ∧
        ∃ (m : ℕ) (j : blowUp p.ker ⟶ AlgebraicGeometry.Proj (polyGrading k (m+6))) (proper : IsProper j),
          letI := proper
          n ≤ m + 4 ∧ Module.finrank k (globalSectionsOverField k q A) = m + 7 ∧
          j ≫ projToSpecCoeff k (m + 6) = q ∧ Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ A) ∧
          Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+6)) 1)) ∧
          NoTwoProducts j ∧ topologicalKrullDim j.image = 3 ∧ IsBirational j.toImage ∧
          NoSurfaceDrop j ∧ SmallFactorization q j ∧
          ((IsFinite j ∧ Scheme.Modules.IsAmple _ A) ∨ ContractedPointCurve s p.ker H j) := by
  obtain ⟨p,hp,cl,nz,proj,sm,d,⟨e⟩,gen,vol,m,j,proper,bound,rank,tri,⟨pol⟩,full,no,dy,bi,nd⟩ :=
    exists_surface_preserving_projection s dim v large
  letI := cl
  letI := proj
  letI := sm
  letI := proper
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  let q := blowUpToBase p.ker ≫ s
  let A := sheafDual (canonicalBundle q)
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule _ H := PanelG.threefoldAnticanonicalInvertible s dim
  letI : Stacks.Ample.IsInvertibleModule _ A := PanelG.threefoldAnticanonicalInvertible q d
  have small := small_factorization q d j tri dy bi nd
  exact ⟨p,hp,cl,nz,proj,sm,d,⟨e⟩,gen,vol,m,j,proper,bound,rank,tri,⟨pol⟩,full,no,dy,bi,nd,small,
    point_alternative s p H v.1 A e d j tri pol small⟩

end FanoThreefolds.PanelE.GenusBound.Point
