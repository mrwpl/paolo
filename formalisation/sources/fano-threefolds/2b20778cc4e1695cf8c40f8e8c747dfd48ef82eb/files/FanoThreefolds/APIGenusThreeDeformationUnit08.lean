import FanoThreefolds.APIGenusThreeDeformationUnit01
import FanoThreefolds.PanelEGenusTwoSexticExistence
import FanoThreefolds.PanelEConstructionProof
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.API20261208
noncomputable section
variable {k : Type u} [Field k]

private theorem parameterValue_exhausts (p : Spec (.of k) ⟶ parameterLine k)
    (h : p ≫ lineToField k = 𝟙 _) : ∃ a : k, p = parameterValue a := by
  let φ := (Spec.preimage p).hom
  have hp : Spec.map (CommRingCat.ofHom φ) = p := Spec.map_preimage _
  rw [← hp,lineToField,← Spec.map_comp,← Spec.map_id,Spec.map_inj] at h
  refine ⟨φ Polynomial.X, hp.symm.trans ?_⟩
  apply congrArg (fun f : Polynomial k →+* k => Spec.map (CommRingCat.ofHom f))
  apply Polynomial.ringHom_ext
  · intro c
    exact (ConcreteCategory.congr_hom h c).trans Polynomial.eval_C.symm
  · simp [Polynomial.evalRingHom]

private theorem second_parameter [Infinite k] (U : (parameterLine k).Opens)
    (h : parameterValue (0 : k) (IsLocalRing.closedPoint k) ∈ U) :
    ∃ a : k, a ≠ 0 ∧ parameterValue a (IsLocalRing.closedPoint k) ∈ U := by
  obtain ⟨_,⟨g,rfl⟩,h₀,sub⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := Polynomial k)).exists_subset_of_mem_open h U.isOpen
  have mem (a : k) : parameterValue a (IsLocalRing.closedPoint k) ∈ PrimeSpectrum.basicOpen g ↔ g.eval a ≠ 0 := by
    change g.eval a ∉ IsLocalRing.maximalIdeal k ↔ _
    simp [IsLocalRing.maximalIdeal_eq_bot]
  have ng : g ≠ 0 := by intro eq; simpa [eq] using (mem 0).mp h₀
  by_contra! bad
  apply mul_ne_zero (Polynomial.X_ne_zero (R := k)) ng
  apply Polynomial.funext
  intro a
  by_cases ha : a = 0
  · simp [ha]
  · have hg : g.eval a = 0 := by by_contra n; exact bad a ha (sub ((mem a).mpr n))
    simp [hg]

/-- Pull the finite flat cover and its sheaf of algebras across the isomorphism
with the special fibre. The double-quadric theorem computes its intrinsic invariants. -/
theorem genusThree_of_double_iso [IsAlgClosed k] [CharZero k] {X Z : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (cover : LowGenus.DoubleQuadricImage j)
    (e : Z ≅ X) : GenusThreeMember (e.hom ≫ j ≫ projToSpecCoeff k 4) := by
  obtain ⟨Q,nq,ki,sm,_,_,π,finite,_,tri,_,_,flat,b,nb,sb,⟨alg⟩,_⟩ := cover
  let i := j.ker.subschemeι
  let π' := e.hom ≫ π
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
  letI : IsFinite π := finite
  letI : Flat π := flat
  letI : IsFinite π' := inferInstanceAs (IsFinite (e.hom ≫ π))
  letI : Flat π' := inferInstanceAs (Flat (e.hom ≫ π))
  let coverIso : Over.mk π' ≅ Over.mk π := Over.isoMk e rfl
  have alg' : HasDoubleQuadricAlgebra i π' b :=
    ⟨((Stacks.AffineAlgebraEquivalence.pushforwardAlgebraFunctor j.ker.subscheme).mapIso coverIso.op).symm ≪≫ alg⟩
  have all := smoothDoubleQuadricStatement_proved k _ i Q nq (j.ker.ker_subschemeι.trans ki) sm b nb sb Z π' alg'
  obtain ⟨v,smooth,_,d,_,_,_,_,_,_,_,ample,_,cube,_,_,rho,idx⟩ := all
  have out : GenusThreeMember (π' ≫ i ≫ projToSpecCoeff k 4) := ⟨v,smooth,d,ample,rho,idx,cube⟩
  have eq : π' ≫ i ≫ projToSpecCoeff k 4 = e.hom ≫ j ≫ projToSpecCoeff k 4 := by
    rw [show π' = e.hom ≫ π from rfl, Category.assoc, ← Category.assoc π i, tri]
  exact eq ▸ out

/-- Restrict a proper flat pencil to the open on which all points of the fibre are
smooth, retaining the original point and choosing a distinct rational point. -/
theorem family_of_flat_pencil [IsAlgClosed k] [CharZero k] {X T : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (f : T ⟶ parameterLine k) [IsProper f] [Flat f]
    (m : X ⟶ T) (special : IsPullback m s f (parameterValue 0))
    (original : ∀ {Z : Scheme.{u}} (e : Z ≅ X), GenusThreeMember (e.hom ≫ s))
    (general : ∀ a : k, a ≠ 0 → ∃ (Z : Scheme.{u}) (t : Z ⟶ Spec (.of k)) (j : Z ⟶ T),
      IsPullback j t f (parameterValue a) ∧ QuarticMember t) : HasQuarticDeformation s := by
  let U := SexticParameters.fullSmoothOpen f
  let b := U.ι ≫ lineToField k
  let g := f ∣_ U
  let x := IsLocalRing.closedPoint k
  have h₀ : parameterValue (0:k) x ∈ U := (SexticParameters.smoothOpen_field_fibre f _ m s special).mpr inferInstance
  obtain ⟨a,na,ha⟩ := second_parameter U h₀
  have liftPoint (a : k) (hm : parameterValue a x ∈ U) : ∃ p : Spec (.of k) ⟶ U.toScheme, p ≫ U.ι = parameterValue a := by
    have inc : Set.range (parameterValue a) ⊆ Set.range U.ι := by
      rintro _ ⟨z,rfl⟩
      have hz : parameterValue a z ∈ U := (Subsingleton.elim z x).symm ▸ hm
      exact ⟨⟨_,hz⟩,rfl⟩
    exact ⟨IsOpenImmersion.lift U.ι _ inc,IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨p₀,e₀⟩ := liftPoint 0 h₀
  obtain ⟨p₁,e₁⟩ := liftPoint a ha
  letI : Nonempty U := ⟨⟨_,h₀⟩⟩
  letI : Smooth (lineToField k) := lineToField_smooth
  letI : IsSeparated (lineToField k) := inferInstanceAs (IsSeparated (Spec.map _))
  letI : QuasiCompact (lineToField k) := inferInstanceAs (QuasiCompact (Spec.map _))
  letI : Smooth g := by
    have loc := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback (isPullback_morphismRestrict f U).flip
      (Or.inr (inferInstance : Flat U.ι))
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,loc]
    apply top_le_iff.mp
    intro z _
    change z.1 ∈ f.smoothLocus
    by_contra no
    exact z.2 ⟨z.1,no,rfl⟩
  have cmp {p : Spec (.of k) ⟶ U.toScheme} {r : k} (eq : p ≫ U.ι = parameterValue r)
      {Z : Scheme.{u}} {j : Z ⟶ T} {t : Z ⟶ Spec (.of k)} (sq : IsPullback j t f (parameterValue r)) :
      ∃ e : FamilyFiber g p ≅ Z, e.hom ≫ t = FamilyFiberMap g p := by
    have outer := (IsPullback.of_hasPullback g p).paste_horiz (isPullback_morphismRestrict f U).flip
    rw [eq] at outer
    exact ⟨outer.isoIsPullback _ _ sq,outer.isoIsPullback_hom_snd _ _ sq⟩
  have quartic {p : Spec (.of k) ⟶ U.toScheme} {r : k} (eq : p ≫ U.ι = parameterValue r) (nr : r ≠ 0) : QuarticMember (FamilyFiberMap g p) := by
    obtain ⟨Z,t,j,sq,h⟩ := general r nr
    obtain ⟨e,he⟩ := cmp eq sq
    exact quarticMember_of_iso e he h
  refine ⟨U.toScheme,_,b,g,p₀,p₁,inferInstance,inferInstance,inferInstanceAs (Smooth (U.ι ≫ lineToField k)),
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ lineToField k)),inferInstanceAs (QuasiCompact (U.ι ≫ lineToField k)),
    inferInstanceAs (IsSeparated (U.ι ≫ lineToField k)),?_,inferInstance,inferInstanceAs (IsProper (f ∣_ U)),?_,?_,?_,
    cmp e₀ special,quartic e₁ na,?_⟩
  · exact (topologicalKrullDim_eq_of_isOpen k (parameterLine k) (lineToField k) U U.isOpen ⟨_,h₀⟩).symm.trans (topologicalKrullDim_specPolynomial k)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun p => p ≫ lineToField k) e₀).trans (parameterValue_over _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun p => p ≫ lineToField k) e₁).trans (parameterValue_over _))
  · intro h
    exact na (parameterValue_injective
      (e₁.symm.trans ((congrArg (fun p => p ≫ U.ι) h.symm).trans e₀)))
  · intro p hp
    obtain ⟨r,eq⟩ := parameterValue_exhausts (p ≫ U.ι) ((Category.assoc _ _ _).trans hp)
    by_cases nr : r = 0
    · subst r
      obtain ⟨e,he⟩ := cmp eq special
      exact he ▸ original e
    · letI : Smooth (FamilyFiberMap g p) := inferInstanceAs (Smooth (pullback.snd g p))
      exact genusThreeMember_of_quartic _ (quartic eq nr)

end
end FanoThreefolds.PanelE.API20261208
