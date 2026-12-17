import FanoThreefolds.NativeConnectedFamiliesParameters
import FanoThreefolds.NativeGenusSevenExistenceProof
import FanoThreefolds.ClaudeGenusEightExistenceProof
import FanoThreefolds.NativeGenusNineExistenceProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra
open FanoThreefolds.PanelF.SpecialFamilyComparison
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Locus
noncomputable section

variable {k : Type u} [Field k]

section Opens
variable {B Y : Scheme.{u}}

/-- Local relative smoothness along the entire marked fibre. -/
def NearThree (f : Y ⟶ B) (p : Spec (.of k) ⟶ B) : Prop :=
  ∀ x : Y, f x = p (IsLocalRing.closedPoint k) →
    ∃ V : Y.Opens, x ∈ V ∧ SmoothOfRelativeDimension 3 (V.ι ≫ f)

def GoodMark (b : B ⟶ Spec (.of k)) (f : Y ⟶ B) (U : B.Opens) (W : SchemeOverField k) : Prop :=
  ∃ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ ∧ p (IsLocalRing.closedPoint k) ∈ U ∧
    Presented f p W ∧ topologicalKrullDim W.obj = 3 ∧ NearThree f p

variable (f : Y ⟶ B) [IsProper f] [LocallyOfFinitePresentation f]

private theorem open_of_smooth {A C : Scheme.{u}} (g : A ⟶ C) [Smooth g] :
    IsOpenMap g := by
  have flat : Flat g := by
    constructor
    intro U hU V hV e
    exact (g.smooth_appLE hU hV e).flat
  have fp : LocallyOfFinitePresentation g := by
    constructor
    intro U hU V hV e
    exact (g.smooth_appLE hU hV e).finitePresentation
  exact @Scheme.Hom.isOpenMap A C g (@UniversallyOpen.of_flat A C g flat fp)

private def hit : B.Opens := by
  letI := smoothOfRelativeDimension_goodOpen f 3
  letI : Smooth ((goodOpen f 3).ι ≫ f) := SmoothOfRelativeDimension.smooth 3 _
  exact ⟨Set.range ((goodOpen f 3).ι ≫ f), (open_of_smooth ((goodOpen f 3).ι ≫ f)).isOpen_range⟩

private def goodBase (U : B.Opens) : B.Opens :=
  U ⊓ avoidOpen f (goodOpen f 3) ⊓ hit f

variable {f} {b : B ⟶ Spec (.of k)} {U : B.Opens}

private theorem GoodMark.marked {W : SchemeOverField k} (m : GoodMark b f U W) :
    Marked b f (goodBase f U) W := by
  obtain ⟨p,hp,mem,⟨g,sq⟩,dim,near⟩ := m
  have above : ∀ x, f x = p (IsLocalRing.closedPoint k) → x ∈ goodOpen f 3 := by
    intro x hx
    obtain ⟨V,inside,sm⟩ := near x hx
    exact mem_goodOpen f 3 sm inside
  have ne : Nonempty W.obj := not_isEmpty_iff.mp fun empty => by
    have bot := (topologicalKrullDim_eq_bot_iff_isEmpty W.obj).mpr empty
    rw [dim] at bot
    exact WithBot.coe_ne_bot bot
  obtain ⟨w⟩ := ne
  have eqn : f (g w) = p (IsLocalRing.closedPoint k) := by
    have h := congrArg (fun m => m w) sq.w
    simp only [Scheme.Hom.comp_apply] at h
    exact h.trans (congrArg p (Subsingleton.elim _ _))
  exact ⟨p,hp,⟨⟨mem,(mem_avoidOpen_iff f _ _).mpr above⟩,
    ⟨⟨g w,above _ eqn⟩,eqn⟩⟩,g,sq⟩

/-- Remove all parameters meeting the bad locus, then retain the image of
the smooth locus. This ensures a nonempty threefold at every parameter. -/
theorem compare_marked [IrreducibleSpace B] [IsLocallyNoetherian B]
    [LocallyOfFiniteType b] [QuasiCompact b] [IsSeparated b]
    (models : ∀ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 _ → p (IsLocalRing.closedPoint k) ∈ U →
      ∃ W : SchemeOverField k, Presented f p W ∧
        (Smooth W.map → topologicalKrullDim W.obj = 3 → FanoMember W))
    {X Z : SchemeOverField k} (mx : GoodMark b f U X) (mz : GoodMark b f U Z) :
    DeformationEquivalent X Z := by
  let D := goodOpen f 3
  let V := goodBase f U
  letI := smoothOfRelativeDimension_goodOpen f 3
  have sm : SmoothOfRelativeDimension 3 (f ∣_ V) :=
    smoothOfRelativeDimension_of_isPullback_avoid f D 3 V.ι (fun z => z.2.1.2)
      (f ⁻¹ᵁ V).ι (f ∣_ V) (isPullback_morphismRestrict f V).flip
  refine connect sm ?_ mx.marked mz.marked
  intro p hp mem
  obtain ⟨W,⟨g,sq⟩,good⟩ := models p hp mem.1.1
  refine ⟨W,⟨g,sq⟩,?_⟩
  intro rel
  obtain ⟨y,hy⟩ := mem.2
  letI : Nonempty W.obj :=
    nonempty_of_isPullback_image f D p g W.map sq ⟨D.ι y,y.2,hy⟩
  letI := rel
  exact good (@SmoothOfRelativeDimension.smooth 3 _ _ _ rel)
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3 W.map)

end Opens

namespace Coefficients
open MvPolynomial
variable {ι : Type}

abbrev space (K : Type u) [Field K] (I : Type) := Spec (.of (MvPolynomial I K))
abbrev baseMap (K : Type u) [Field K] (I : Type) : space K I ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial I K)))
abbrev value (c : ι → k) : Spec (.of k) ⟶ space k ι :=
  Spec.map (CommRingCat.ofHom (eval₂Hom (algebraMap k k) c))

theorem finiteType (K : Type u) [Field K] (I : Type) [Finite I] :
    LocallyOfFiniteType (baseMap K I) := by
  rw [baseMap,HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType K (MvPolynomial I K))

theorem value_base (c : ι → k) : value c ≫ baseMap k ι = 𝟙 _ := by
  rw [value,baseMap,← Spec.map_comp,← Spec.map_id,Spec.map_inj]
  ext a
  exact eval₂Hom_C (algebraMap k k) c a

theorem rational (p : Spec (.of k) ⟶ space k ι) (hp : p ≫ baseMap k ι = 𝟙 _) :
    ∃ c : ι → k, value c = p := by
  let φ := (Spec.preimage p).hom
  have eqn : Spec.map (CommRingCat.ofHom φ) = p := Spec.map_preimage _
  rw [← eqn,baseMap,← Spec.map_comp,← Spec.map_id,Spec.map_inj] at hp
  let c : ι → k := fun i => φ (X i)
  have e : eval₂Hom (algebraMap k k) c = φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eval₂Hom_C]
      exact (ConcreteCategory.congr_hom hp a).symm
    · intro i
      exact eval₂Hom_X' _ _ _
  refine ⟨c,?_⟩
  rw [value,e,eqn]

variable {m n : ℕ}
abbrev Rows (K : Type u) [Field K] (m n : ℕ) := Fin m → polyGrading K n 1
abbrev Index (m n : ℕ) := Fin m × Fin (n+1)
abbrev point (L : Rows k m n) := value (fun t : Index m n => (L t.1).val.coeff (Finsupp.single t.2 1))

def row (c : Fin (n+1) → k) : polyGrading k n 1 :=
  ⟨∑ j : Fin (n+1), C (c j) * X j,
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j⟩

theorem row_coeff (c : Fin (n+1) → k) (j : Fin (n+1)) :
    (row c).val.coeff (Finsupp.single j 1) = c j := by
  classical
  change (∑ a : Fin (n+1), C (c a) * X a).coeff _ = _
  rw [coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X]
  · intro a _ ne
    simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), ne, Ne.symm ne]
  · simp

theorem rational_rows (p : Spec (.of k) ⟶ space k (Index m n))
    (hp : p ≫ baseMap k (Index m n) = 𝟙 _) : ∃ L : Rows k m n, point L = p := by
  obtain ⟨c,rfl⟩ := rational p hp
  refine ⟨fun i => row (fun j => c (i,j)),?_⟩
  apply congrArg (value (k := k) (ι := Index m n))
  funext t
  exact row_coeff (fun j => c (t.1,j)) t.2

/-- The common argument on the affine space of all ordered linear equations.
Different parameters may be witnessed by different nonzero minors. -/
theorem compare_rows {Y : Scheme.{u}} (f : Y ⟶ space k (Index m n))
    [IsProper f] [LocallyOfFinitePresentation f]
    (cut : Rows k m n → (AlgebraicGeometry.Proj (polyGrading k n)).IdealSheafData)
    (U : (space k (Index m n)).Opens)
    (rank : ∀ L : Rows k m n, point L (IsLocalRing.closedPoint k) ∈ U ↔ LinearIndependent k L)
    (pres : ∀ L : Rows k m n, Presented f (point L) (model (cut L)))
    (near : ∀ L : Rows k m n, Smooth (model (cut L)).map → topologicalKrullDim (model (cut L)).obj = 3 →
      NearThree f (point L))
    (good : ∀ L : Rows k m n, LinearIndependent k L → Smooth (model (cut L)).map →
      topologicalKrullDim (model (cut L)).obj = 3 → FanoMember (model (cut L)))
    (X Z : SchemeOverField k) {L M : Rows k m n}
    (il : LinearIndependent k L) (el : Embedded X n (cut L)) (dl : topologicalKrullDim X.obj = 3)
    (im : LinearIndependent k M) (em : Embedded Z n (cut M)) (dm : topologicalKrullDim Z.obj = 3) :
    DeformationEquivalent X Z := by
  obtain ⟨a,sx,dx⟩ := el.canonical
  obtain ⟨b,sz,dz⟩ := em.canonical
  apply (deformation_iso_compatibility _ _ _ _ a b).2
  let s := baseMap k (Index m n)
  letI : LocallyOfFiniteType s := finiteType k (Index m n)
  letI : QuasiCompact s := inferInstanceAs (QuasiCompact (Spec.map _))
  letI : IsSeparated s := inferInstanceAs (IsSeparated (Spec.map _))
  have mk (A : Rows k m n) (ind : LinearIndependent k A) (sm : Smooth (model (cut A)).map)
      (dim : topologicalKrullDim (model (cut A)).obj = 3) :
      GoodMark s f U (model (cut A)) :=
    ⟨point A,value_base _,(rank A).mpr ind,pres A,dim,near A sm dim⟩
  refine compare_marked ?_ (mk L il sx (dx.trans dl)) (mk M im sz (dz.trans dm))
  intro p hp mem
  obtain ⟨A,rfl⟩ := rational_rows p hp
  exact ⟨model (cut A),pres A,good A ((rank A).mp mem)⟩

end Coefficients

variable [IsAlgClosed k] [CharZero k]

namespace Spinor
open FanoThreefolds.PanelE.GenusSeven
open FanoThreefolds.PanelE.GenusSeven.Existence

theorem compare (X Z : SchemeOverField k) (hx : GenusSeven X) (hz : GenusSeven Z) :
    DeformationEquivalent X Z := by
  obtain ⟨L,il,el,dl⟩ := hx
  obtain ⟨M,im,em,dm⟩ := hz
  refine Coefficients.compare_rows (m := 7) (n := 15) (project k) sectionIdeal (independentOpen k)
    (fun A => coefficientPoint_mem_independentOpen k A)
    (fun A => fibre_cartesian k A) ?_ ?_ X Z il el dl im em dm
  · intro A sm dim
    let I := sectionIdeal A
    have reg := Flag.regularRows_of_smooth A I.subschemeι I.ker_subschemeι
      (d := 3) rfl sm dim.le
    exact smooth_near_regular_tuple k A reg
  · intro A ind sm dim
    let I := sectionIdeal A
    obtain ⟨v,s,_,d,_,_,_,_,_,_,_,amp,_⟩ :=
      genusSevenConstructionStatement_proved k _ I.subschemeι A ind I.ker_subschemeι sm dim
    exact ⟨v,s,d,amp⟩

end Spinor

namespace Grassmann
open FanoThreefolds.PanelE.Claude20261209.GenusEight
open FanoThreefolds.PanelE.API20261208.GenusEight (genusEightConstructionStatement_proved)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame
  (cutIdeal_eq_sectionIdeal chartRegular_of_expected)

private theorem rank_iff (L : Fin 5 → Lin k) :
    point k L (IsLocalRing.closedPoint k) ∈ indepOpen k ↔ LinearIndependent k L := by
  constructor
  · intro mem
    obtain ⟨s,hs⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
    have nz := (mem_basicOpen_point k L (minorPoly k s)).mp hs
    rw [specialize_minor] at nz
    exact linearIndependent_of_minor L s nz
  · intro h
    obtain ⟨s,hs⟩ := exists_minor_of_independent L h
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨s,(mem_basicOpen_point k L (minorPoly k s)).mpr hs⟩

theorem compare (X Z : SchemeOverField k) (hx : GenusEight X) (hz : GenusEight Z) :
    DeformationEquivalent X Z := by
  obtain ⟨L,il,el,dl⟩ := hx
  obtain ⟨M,im,em,dm⟩ := hz
  refine Coefficients.compare_rows (m := 5) (n := 14) (Ring.project k) cutIdeal (indepOpen k)
    rank_iff (fun A => Ring.fibre_cartesian k A) ?_ ?_ X Z il el dl im em dm
  · intro A sm dim
    let I := cutIdeal A
    have reg := chartRegular_of_expected I.subschemeι A
      (I.ker_subschemeι.trans (cutIdeal_eq_sectionIdeal A).symm) (d := 3) rfl sm dim.le
    exact RChart.local_smooth_of_full k A reg
  · intro A ind sm dim
    let I := cutIdeal A
    obtain ⟨v,s,_,d,_,_,_,_,_,_,_,amp,_⟩ :=
      genusEightConstructionStatement_proved k _ I.subschemeι A ind I.ker_subschemeι sm dim
    exact ⟨v,s,d,amp⟩

end Grassmann

namespace Lagrangian
open FanoThreefolds.PanelE.GenusNine
open FanoThreefolds.PanelE.GenusNine.Existence
open FanoThreefolds.PanelE.GenusNine.LinearAmbient

/-- Lifting a hyperplane to the redundant Plücker coordinate system and then
restricting it recovers the primitive row on each chart. -/
private theorem regular (A : Fin 3 → Form k)
    (sm : Smooth ((sectionIdeal k A).subschemeι ≫ projToSpecCoeff k 13))
    (dim : topologicalKrullDim (sectionIdeal k A).subscheme = 3) : regularTuple A := by
  let I := sectionIdeal k A
  have reg := regularRows_of_smooth (liftForm ∘ A) I.subschemeι
    (I.ker_subschemeι.trans (cutFamily_lift A).symm) (d := 3) rfl sm dim.le
  intro t
  have eq : primitiveRow t ∘ A = evaluateRow t ∘ (liftForm ∘ A) := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,evaluateRow_eq]
    have row : PanelB.LinearSection.linearPart (coordinates k) (liftForm (A i)) = A i :=
      restrict_liftForm (A i)
    rw [row] <;> rfl
  rw [eq]
  exact reg t

theorem compare (X Z : SchemeOverField k) (hx : GenusNine X) (hz : GenusNine Z) :
    DeformationEquivalent X Z := by
  obtain ⟨L,il,el,dl⟩ := hx
  obtain ⟨M,im,em,dm⟩ := hz
  refine Coefficients.compare_rows (m := 3) (n := 13) (project k) (sectionIdeal k)
    (independentOpen k) (fun A => coefficientPoint_mem_independentOpen k A)
    (fun A => fibre_cartesian k A) ?_ ?_ X Z il el dl im em dm
  · intro A sm dim
    exact smooth_near_regular_tuple k A (regular A sm dim)
  · intro A ind sm dim
    let I := sectionIdeal k A
    obtain ⟨v,s,_,d,_,_,_,_,_,_,_,amp,_⟩ :=
      genusNineConstructionStatement_proved k _ I.subschemeι A ind I.ker_subschemeι sm dim
    exact ⟨v,s,d,amp⟩

end Lagrangian
end
end FanoThreefolds.PanelF.ConnectedFamilies
