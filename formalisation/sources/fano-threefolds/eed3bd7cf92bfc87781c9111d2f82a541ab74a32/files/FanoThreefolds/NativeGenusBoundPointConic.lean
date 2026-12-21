import FanoThreefolds.NativeGenusBoundPointAlternative
import FanoThreefolds.NativeGenusBoundPlaneImmersion
import FanoThreefolds.NativeGenusBoundIntersectionLength

/-! The intrinsic point projection gives either ampleness or an integral conic. -/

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
@[instance_reducible] noncomputable local instance pointConicTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y T : Scheme.{u}} {n m : ℕ}

/-- An integral closed subscheme passing through the given rational point and
having degree two in the supplied polarization. -/
def ThroughConic (s : Y ⟶ Spec (.of k)) [IsProper s]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (p : Spec (.of k) ⟶ Y) : Prop :=
  ∃ (B : Y.IdealSheafData) (d : topologicalKrullDim B.subscheme = 1),
    IsIntegral B.subscheme ∧ p (IsLocalRing.closedPoint k) ∈ B.support ∧
      degreeOn k s B.subschemeι d.le H = 2

private theorem image_quasiCompact (g : T ⟶ Y) [IsProper g] : QuasiCompact g :=
  inferInstance

/-- Recover the original image as an integral conic through the marked point. -/
theorem contracted_conic [IsAlgClosed k] (s : Y ⟶ Spec (.of k)) [IsProper s]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] [IsProper (blowUpToBase p.ker ≫ s)]
    (r : T ⟶ Spec (.of k)) [IsProper r] (j : blowUp p.ker ⟶ T)
    (tr : j ≫ r = blowUpToBase p.ker ≫ s)
    (emb : IsClosedImmersion ((exceptionalIdeal p.ker).subschemeι ≫ j))
    (curve : ContractedPointCurve s p.ker H j) : ThroughConic s H p := by
  let E := exceptionalIdeal p.ker
  let f := blowUpToBase p.ker
  let q := f ≫ s
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase p.ker ≫ s))
  letI := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI := Stacks.Divisors.isInvertible_divisorSheaf E
  letI : IsClosedImmersion (E.subschemeι ≫ j) := emb
  obtain ⟨D,t,d,proper,intD,cl,pt,intB,_,⟨x,hx⟩,pos,d',degree⟩ := curve
  letI := proper
  letI : IsIntegral D.subscheme := intD
  let φ := D.subschemeι ≫ f
  letI : IsProper (φ ≫ s) := by
    unfold φ
    rw [Category.assoc]
    exact proper
  letI pr : IsProper φ := IsProper.of_comp φ s
  letI : QuasiCompact φ := image_quasiCompact (Y := Y) (T := D.subscheme) φ
  have one := contracted_intersection_one q r j tr D.subschemeι d t cl pt E pos
  have two : degreeOn k s φ.imageι d'.le H = 2 :=
    degree.trans ((congrArg (fun a : ℤ => 2 * a) one).trans (mul_one _))
  refine ⟨φ.ker,d',intB,?_,two⟩
  have inside : φ x ∈ (p.ker.support : Set Y) := hx
  rw [Scheme.Hom.support_ker,p.isClosedEmbedding.isClosed_range.closure_eq] at inside
  obtain ⟨z,hz⟩ := inside
  change p (IsLocalRing.closedPoint k) ∈ (φ.ker.support : Set Y)
  rw [Scheme.Hom.support_ker φ]
  exact subset_closure ⟨x,hz.symm.trans (congrArg (fun a => p a) (Subsingleton.elim _ _))⟩

private theorem remove_source_iso {W Z : Scheme.{u}} (e : W ≅ Y) (a : Y ⟶ Z) (j : Z ⟶ T)
    (h : IsClosedImmersion ((e.hom ≫ a) ≫ j)) : IsClosedImmersion (a ≫ j) := by
  letI := h
  have h' : IsClosedImmersion (e.inv ≫ (e.hom ≫ a) ≫ j) := inferInstance
  rw [Category.assoc e.hom,e.inv_hom_id_assoc] at h'
  exact h'

set_option maxHeartbeats 750000 in
/-- On the original threefold, with no supplied curve, the point construction
either gives an ample anticanonical class on the blowup or gives an integral
anticanonical conic passing through the chosen centre. -/
theorem exists_point_conic_alternative [IsAlgClosed k] [CharZero k]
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
          IsClosedImmersion ((exceptionalIdeal p.ker).subschemeι ≫ j) ∧
          ((IsFinite j ∧ Scheme.Modules.IsAmple _ A) ∨
            (ContractedPointCurve s p.ker H j ∧ ThroughConic s H p)) := by
  obtain ⟨p,hp,cl,nz,proj,sm,d,⟨e⟩,gen,vol,m,j,proper,bound,rank,tri,⟨pol⟩,full,no,dy,
      bi,nd,small,alt⟩ := exists_point_alternative s dim v large
  letI := cl
  letI := proj
  letI := sm
  letI := proper
  letI : MMP.Mori.IsVariety k s := variety.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : IsProper s := isProper_of_isProjectiveMorphism s variety.isProjective
  let f := blowUpToBase p.ker
  let q := f ≫ s
  letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
  let H := sheafDual (canonicalBundle s)
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule _ H := PanelG.threefoldAnticanonicalInvertible s dim
  letI : Stacks.Ample.IsInvertibleModule _ A := PanelG.threefoldAnticanonicalInvertible q d
  obtain ⟨u,face,⟨twist⟩⟩ := exceptional_restriction s p hp H A e
  let E := exceptionalIdeal p.ker
  let i := u.hom ≫ E.subschemeι
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (u.hom ≫ E.subschemeι))
  have lower : n + 3 ≤ Module.finrank k (globalSectionsOverField k q A) :=
    le_trans (show n + 3 ≤ m + 7 by omega) rank.ge
  have plane := projection_on_plane (n := n) (m := m) q d A (Iso.refl _) gen vol lower j tri
    pol full dy bi nd small i face twist
  have emb := remove_source_iso u E.subschemeι j plane
  refine ⟨p,hp,cl,nz,proj,sm,d,⟨e⟩,gen,vol,m,j,proper,bound,rank,tri,⟨pol⟩,full,no,dy,bi,nd,
    small,emb,alt.imp_right fun c => ⟨c,?_⟩⟩
  exact contracted_conic s H p (projToSpecCoeff k (m+6)) j tri emb c

end FanoThreefolds.PanelE.GenusBound.Point
