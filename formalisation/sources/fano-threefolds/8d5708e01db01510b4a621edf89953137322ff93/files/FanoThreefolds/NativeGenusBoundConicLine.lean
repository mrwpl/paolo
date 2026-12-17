import FanoThreefolds.NativeGenusBoundConicImmersion
import FanoThreefolds.NativeGenusBoundCurveAlternative
import FanoThreefolds.NativeGenusBoundIntersectionLength

/-! A positive-dimensional fibre of the complete conic projection gives a
curve of degree one on the original threefold. The complementary case is
ampleness of the anticanonical sheaf on the same smooth conic blowup. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (divisorSheaf)
open MMP.Mori (degreeOn)
open MMP.Threefold.Bridges (twistOne)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericNormal Point LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance conicLineTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {C X Y T : Scheme.{u}} {m n : ℕ}

/-- No auxiliary extension or covering degree is used in the definition. -/
def HasLine (s : Y ⟶ Spec (.of k)) [IsProper s] (H : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y H] : Prop :=
  ∃ (D : Y.IdealSheafData) (d : topologicalKrullDim D.subscheme = 1),
    IsIntegral D.subscheme ∧ degreeOn k s D.subschemeι d.le H = 1

private theorem two_points [IsIntegral C] (d : topologicalKrullDim C = 1) :
    ∃ x y : C, x ≠ y := by
  by_contra! all
  letI : Subsingleton C := ⟨all⟩
  have dz : topologicalKrullDim C = 0 := topologicalKrullDim_eq_zero_of_subsingleton
  exact (by decide : (1 : WithBot ℕ∞) ≠ 0) (d.symm.trans dz)

private theorem leaves_exceptional [IsIntegral C] (I : Y.IdealSheafData)
    (j : blowUp I ⟶ T) [IsClosedImmersion ((exceptionalIdeal I).subschemeι ≫ j)]
    (i : C ⟶ blowUp I) [IsClosedImmersion i] (d : topologicalKrullDim C = 1)
    (t : T) (pt : Set.range (i ≫ j) = {t}) :
    ∃ c : C, (i ≫ blowUpToBase I) c ∉ I.support := by
  let E := exceptionalIdeal I
  by_contra! all
  have hit (x : C) : i x ∈ E.support := by
    change i x ∈ (I.comap (blowUpToBase I)).support
    rw [Scheme.IdealSheafData.support_comap]
    exact all x
  let a (x : C) : E.subscheme := ⟨i x,hit x⟩
  have eq (x : C) : j (i x) = t := by
    have mem : (i ≫ j) x ∈ Set.range (i ≫ j) := ⟨x,rfl⟩
    rw [pt,Set.mem_singleton_iff] at mem
    exact mem
  obtain ⟨x,y,ne⟩ := two_points d
  have xy : a x = a y :=
    (E.subschemeι ≫ j).isClosedEmbedding.injective ((eq x).trans (eq y).symm)
  exact ne (i.isClosedEmbedding.injective (congrArg (fun z : E.subscheme => E.subschemeι z) xy))

private theorem nonconstant_on_open [IsIntegral C] (g : C ⟶ Y)
    (d : topologicalKrullDim C = 1) (U : Y.Opens) [IsClosedImmersion (g ∣_ U)]
    (meet : ∃ x : C, g x ∈ U) : ¬ ∃ y : Y, Set.range g = {y} := by
  rintro ⟨y,hy⟩
  obtain ⟨x,hx⟩ := meet
  have same (c : C) : g c = y := by
    have mem : g c ∈ Set.range g := ⟨c,rfl⟩
    rwa [hy,Set.mem_singleton_iff] at mem
  rw [same x] at hx
  let a (c : C) : (g ⁻¹ᵁ U).toScheme := ⟨c,show g c ∈ U by rw [same]; exact hx⟩
  obtain ⟨c,b,ne⟩ := two_points d
  have eq : (g ∣_ U) (a c) = (g ∣_ U) (a b) := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe g U (a c)).trans
      (((same c).trans (same b).symm).trans (morphismRestrict_base_coe g U (a b)).symm)
  exact ne (congrArg (fun z : (g ⁻¹ᵁ U).toScheme => (g ⁻¹ᵁ U).ι z)
    ((g ∣_ U).isClosedEmbedding.injective eq))

set_option maxHeartbeats 550000 in
theorem contracted_line [IsAlgClosed k] [IsIntegral C]
    (s : Y ⟶ Spec (.of k)) [IsProper s] (I : Y.IdealSheafData)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (amp : Scheme.Modules.IsAmple Y H)
    (A : (blowUp I).Modules) [Stacks.Ample.IsInvertibleModule (blowUp I) A]
    (e : A ⊗ divisorSheaf (exceptionalIdeal I) ≅ (Scheme.Modules.pullback (blowUpToBase I)).obj H)
    [IsProper (blowUpToBase I ≫ s)]
    (r : T ⟶ Spec (.of k)) [IsProper r] (j : blowUp I ⟶ T)
    (tr : j ≫ r = blowUpToBase I ≫ s) [IsClosedImmersion ((exceptionalIdeal I).subschemeι ≫ j)]
    (i : C ⟶ blowUp I) [IsClosedImmersion i] (d : topologicalKrullDim C = 1)
    (t : T) (cl : IsClosed ({t} : Set T)) (pt : Set.range (i ≫ j) = {t})
    (zero : degreeOn k (blowUpToBase I ≫ s) i d.le A = 0) : HasLine s H := by
  let f := blowUpToBase I
  let q := f ≫ s
  let E := exceptionalIdeal I
  let φ := i ≫ f
  let B := (Scheme.Modules.pullback f).obj H
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase I ≫ s))
  letI : IsProper (i ≫ q) := inferInstance
  letI cp : IsProper (φ ≫ s) := by
    dsimp only [φ]
    rw [Category.assoc]
    exact inferInstanceAs (IsProper (i ≫ q))
  letI : UniversallyClosed (φ ≫ s) := cp.toUniversallyClosed
  letI : IsProper φ := IsProper.of_comp φ s
  letI : IsProper (φ.imageι ≫ s) := isProper_imageι_comp φ s
  letI := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI := Stacks.Divisors.isInvertible_divisorSheaf E
  letI : Stacks.Ample.IsInvertibleModule (blowUp I) B := isInvertible_pullbackObj f H
  let U : Y.Opens := ⟨I.supportᶜ,I.support.isClosed.isOpen_compl⟩
  letI : IsIso (f ∣_ U) := isIso_blowUp_restrict_compl_support I
  letI emb : IsClosedImmersion (φ ∣_ U) := by
    dsimp only [φ]
    rw [morphismRestrict_comp]
    infer_instance
  have meet : ∃ c : C, φ c ∈ U := leaves_exceptional I j i d t pt
  have nc := nonconstant_on_open φ d U meet
  obtain ⟨intB,_,pos,d',deg⟩ := degree_image_eq s φ d nc U emb meet H amp
  have rel := residual_degree_tensor_add q i d.le A (divisorSheaf E) B e
  have pull : degreeOn k q i d.le B = degreeOn k s φ d.le H :=
    MMP.Mori.degreeOn_pullback_eq_degreeOn_comp q s f i rfl d.le H
  change degreeOn k q i d.le A = 0 at zero
  rw [zero,zero_add,pull] at rel
  have posE : 0 < degreeOn k q i d.le (divisorSheaf E) := lt_of_lt_of_eq pos rel.symm
  have one := contracted_intersection_one q r j tr i d t cl pt E posE
  exact ⟨φ.ker,d',intB,deg.trans (rel.symm.trans one)⟩

set_option maxHeartbeats 550000 in
theorem conic_alternative [IsAlgClosed k]
    (s : Y ⟶ Spec (.of k)) [IsProper s] (I : Y.IdealSheafData)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (amp : Scheme.Modules.IsAmple Y H)
    (A : (blowUp I).Modules) [Stacks.Ample.IsInvertibleModule (blowUp I) A]
    (e : A ⊗ divisorSheaf (exceptionalIdeal I) ≅ (Scheme.Modules.pullback (blowUpToBase I)).obj H)
    [vx : IsProjectiveVariety k (blowUpToBase I ≫ s)] (d : topologicalKrullDim (blowUp I) = 3)
    (j : blowUp I ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = blowUpToBase I ≫ s)
    (pol : cutTwist j 1 ≅ A) (small : SmallFactorization (blowUpToBase I ≫ s) j)
    (emb : IsClosedImmersion ((exceptionalIdeal I).subschemeι ≫ j)) :
    (IsFinite j ∧ Scheme.Modules.IsAmple (blowUp I) A) ∨ HasLine s H := by
  obtain ⟨Z,ν,g,vz,nz,_,fin,_,proper,bir,_,fac,_⟩ := small
  letI : IsIntegral Z := vz.toIsVariety.toIsIntegral
  letI := nz
  letI := fin
  letI := proper
  letI := emb
  letI : IsProper (blowUpToBase I ≫ s) :=
    isProper_of_isProjectiveMorphism (blowUpToBase I ≫ s) vx.isProjective
  let v := ν ≫ j.imageι
  letI : IsFinite v := inferInstanceAs (IsFinite (ν ≫ j.imageι))
  let L := twistOne k m
  have ample : Scheme.Modules.IsAmple _ L := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k m)
  rcases ample_or_contracted (blowUpToBase I ≫ s) d (projToSpecCoeff k m) j tri L ample
      A pol g v bir fac with ⟨iso,a⟩ | ⟨D,z,dim,int,cl,range,zero⟩
  · letI := iso
    exact Or.inl ⟨by rw [← fac]; infer_instance,a⟩
  · letI := int
    have closed : IsClosed ({v z} : Set (AlgebraicGeometry.Proj (polyGrading k m))) := by
      simpa only [Set.image_singleton] using v.isClosedMap ({z} : Set Z) cl
    have rng : Set.range (D.subschemeι ≫ j) = {v z} := by
      rw [← fac,← Category.assoc]
      change Set.range (v ∘ (D.subschemeι ≫ g)) = _
      rw [Set.range_comp,range,Set.image_singleton]
    exact Or.inr (contracted_line s I H amp A e (projToSpecCoeff k m) j tri
      D.subschemeι dim (v z) closed rng zero)

set_option maxHeartbeats 800000 in
/-- The original high-volume input either contains a line or gives a
free conic whose blowup has ample anticanonical sheaf. The polarization
and conormal frame are retained for numerical computations on the scroll. -/
theorem exists_conic_line_alternative [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n) :
    letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := sheafDual (canonicalBundle s)
    HasLine s H ∨ ∃ (i : (standard k).subscheme ⟶ Y) (hi : IsClosedImmersion i),
      letI : IsClosedImmersion i := hi
      i ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2 ∧
      Nonempty ((Scheme.Modules.pullback i).obj H ≅ cutTwist (standard k).subschemeι 1) ∧
      Nonempty (bundle i ≅ functions (standard k).subscheme ⊞ functions (standard k).subscheme) ∧
      ConicProjection s dy i.ker n ∧
      (let A := sheafDual (canonicalBundle (blowUpToBase i.ker ≫ s))
       ∃ inv : Stacks.Ample.IsInvertibleModule (blowUp i.ker) A,
         letI := inv
         Scheme.Modules.IsAmple (blowUp i.ker) A) := by
  obtain ⟨a,_,comp,i,hi,base,⟨pol⟩,⟨fr⟩,_,r,B,_,ker⟩ := exists_free_conic s dy v large
  letI := hi
  have h := projection_at_conic s dy v large a comp i base pol fr B ker
  have original := h
  obtain ⟨_,vx,sm,dx,_,⟨e⟩,_,_,_,_,_,_,m,j,hj,_,_,tri,⟨pj⟩,full,_,d,bi⟩ := h
  let H := sheafDual (canonicalBundle s)
  let q := blowUpToBase i.ker ≫ s
  let A := sheafDual (canonicalBundle q)
  letI := hj
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI invA : Stacks.Ample.IsInvertibleModule (blowUp i.ker) A :=
    PanelG.threefoldAnticanonicalInvertible q dx
  let p : (Scheme.Modules.pullback i).obj H ≅ cutTwist (standard k).subschemeι 1 :=
    (Scheme.Modules.pullback i).mapIso comp.2.1.some.symm ≪≫ pol
  let L := twistOne k (m+6)
  have amp : Scheme.Modules.IsAmple _ L := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k (m+6))
  have nd := ConicProjection.no_surface_drop s dy v large i.ker original
    (projToSpecCoeff k (m+6)) j tri L amp pj
  have emb := ConicProjection.exceptional_immersion s dy v large i base fr p original
    j (projToSpecCoeff k (m+6)) tri L pj full.2
  have small := small_factorization q dx j tri d bi nd
  rcases conic_alternative s i.ker H v.1 A e dx j tri pj small emb with ⟨_,positive⟩ | line
  · exact Or.inr ⟨i,hi,base,⟨p⟩,⟨fr⟩,original,⟨invA,positive⟩⟩
  · exact Or.inl line

end FanoThreefolds.PanelE.GenusBound.Conic
