module

public import MMP.AlgebraicGeometry.Bertini.GeneralHyperplane
import all MMP.AlgebraicGeometry.Bertini.GeneralHyperplane
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)
open MMP.Threefold.Bridges

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule MvPolynomial.gradedAlgebra

/-- Bertini integrality and a proper cut of a chosen constructible image hold for
the *same* hyperplane with coefficients in the original field. This version works
on an open variety and uses no properness or smoothness of its source. -/
public theorem exists_projected_integral_hyperplane
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {U : Scheme.{u}} [U.Over (Spec (.of k))] [IsVariety k (U ↘ Spec (.of k))] {n : ℕ}
    (g : U ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (triangle : g ≫ Stacks.ProjectiveCohomology.projModelToSpec k n = U ↘ Spec (.of k))
    (dim : 2 ≤ topologicalKrullDim (closure (Set.range g)))
    (W : Set (AlgebraicGeometry.Proj (polyGrading k n)))
    (constr : Topology.IsConstructible W) (pos : 1 ≤ topologicalKrullDim W) :
    ∃ a : Fin (n + 1) → k, a ≠ 0 ∧ IsIntegral (hyperplaneSection g a).subscheme ∧
      (W ∩ ((Stacks.ProjectiveSpace.hyperplane (linearForm a)).support :
        Set (AlgebraicGeometry.Proj (polyGrading k n)))).Nonempty ∧
      topologicalKrullDim (W ∩ (Stacks.ProjectiveSpace.hyperplane (linearForm a)).support :
        Set (AlgebraicGeometry.Proj (polyGrading k n))) + 1 = topologicalKrullDim W := by
  classical
  haveI : Nonempty (coefficientSpace k n) := ⟨coefficientPoint 0⟩
  have free := iSup_nonvanishingOpen_pulledSystem triangle
  have lower := dim.trans
    (MMP.Threefold.Bridges.topologicalKrullDim_closure_range_le_range_morphismOfGeneratingSections triangle)
  obtain ⟨O, dense, good⟩ := (exists_dense_open_geometricallyIntegral_zeroScheme
    (pulledSystem g) free lower).1
  obtain ⟨x, hx⟩ := dense.nonempty
  obtain ⟨_, ⟨Q, rfl⟩, hxQ, le⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx O.isOpen
  have hnQ : Q ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen 0 x).mp hxQ (Ideal.zero_mem _)
  obtain ⟨P, hnP, cut⟩ := exists_polynomial_inter_hyperplanes
    (fun _ : Unit => W) (fun _ => constr) 1
  let P' := MvPolynomial.rename (Prod.snd : Fin 1 × Fin (n+1) → Fin (n+1)) P
  have inject : Function.Injective (Prod.snd : Fin 1 × Fin (n+1) → Fin (n+1)) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    exact Prod.ext (Subsingleton.elim i i') h
  have hnP' : P' ≠ 0 := fun h => hnP (MvPolynomial.rename_injective _ inject
    (h.trans (map_zero _).symm))
  let B := Q * P' * MvPolynomial.X (0 : Fin (n+1))
  have hnB : B ≠ 0 := mul_ne_zero (mul_ne_zero hnQ hnP') (MvPolynomial.X_ne_zero _)
  obtain ⟨a, ha⟩ : ∃ a : Fin (n+1) → k, MvPolynomial.eval a B ≠ 0 := by
    by_contra! h
    exact hnB (MvPolynomial.funext fun z => by simpa only [map_zero] using h z)
  change MvPolynomial.eval a (Q * P' * MvPolynomial.X (0 : Fin (n+1))) ≠ 0 at ha
  simp only [map_mul, MvPolynomial.eval_X] at ha
  have nz : a ≠ 0 := fun h => (right_ne_zero_of_mul ha) (congrFun h 0)
  have key : MvPolynomial.eval (fun p : Fin 1 × Fin (n+1) => a p.2) P ≠ 0 := by
    have he : MvPolynomial.eval a P' =
        MvPolynomial.eval (fun p : Fin 1 × Fin (n+1) => a p.2) P :=
      MvPolynomial.eval_rename _ _ _
    exact he ▸ right_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have hQ : coefficientPoint a ∈ O := by
    apply le
    change Q ∉ RingHom.ker (MvPolynomial.eval a)
    exact fun h => left_ne_zero_of_mul (left_ne_zero_of_mul ha) (RingHom.mem_ker.mp h)
  have integral := (good a hQ).2
  rw [zeroScheme_pulledSystem triangle] at integral
  refine ⟨a, nz, integral, ?_⟩
  let H : Set (AlgebraicGeometry.Proj (polyGrading k n)) :=
    (Stacks.ProjectiveSpace.hyperplane (linearForm a)).support
  have eqH : (⋂ _ : Fin 1, H) = H := Set.iInter_const H
  obtain ⟨ne,dt⟩ := (cut (fun _ : Fin 1 => a) key ()).2 (by simpa using pos)
  have nonempty : (W ∩ ⋂ _ : Fin 1, H).Nonempty := ne
  have cutDim : topologicalKrullDim (W ∩ (⋂ _ : Fin 1, H) : Set _) + 1 = topologicalKrullDim W := by
    simpa only [Nat.cast_one] using dt
  refine ⟨by rwa [eqH] at nonempty,?_⟩
  exact (congrArg (fun E : Set (AlgebraicGeometry.Proj (polyGrading k n)) =>
    topologicalKrullDim (W ∩ E : Set _) + 1) eqH.symm).trans cutDim

/-- The image of the actual Cartier pullback on a slice agrees set-theoretically
with intersecting the image with the actual projective hyperplane. -/
public theorem projected_image_hyperplaneSection
    {k : Type u} [Field k] {n : ℕ} {U : Scheme.{u}}
    (g : U ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (a : Fin (n+1) → k) (V : Set U) :
    (fun z : (hyperplaneSection g a).subscheme => g ((hyperplaneSection g a).subschemeι z)) ''
      (((hyperplaneSection g a).subschemeι) ⁻¹' V) =
      g '' V ∩ ((Stacks.ProjectiveSpace.hyperplane (linearForm a)).support :
        Set (AlgebraicGeometry.Proj (polyGrading k n))) := by
  letI : U.Over (Spec (.of k)) := ⟨g ≫ Stacks.ProjectiveCohomology.projModelToSpec k n⟩
  let D := hyperplaneSection g a
  have range : Set.range D.subschemeι =
      g ⁻¹' ((Stacks.ProjectiveSpace.hyperplane (linearForm a)).support :
        Set (AlgebraicGeometry.Proj (polyGrading k n))) :=
    D.range_subschemeι.trans (coe_support_hyperplaneSection (φ := g) a)
  apply Set.Subset.antisymm
  · rintro y ⟨z, hz, rfl⟩
    have mem : D.subschemeι z ∈ Set.range D.subschemeι := ⟨z,rfl⟩
    rw [range] at mem
    exact ⟨⟨D.subschemeι z, hz, rfl⟩, mem⟩
  · rintro y ⟨⟨x,hx,rfl⟩,hxH⟩
    have hxR : x ∈ Set.range D.subschemeι := by rw [range]; exact hxH
    obtain ⟨z,hz⟩ := hxR
    exact ⟨z,show D.subschemeι z ∈ V by rw [hz]; exact hx,congrArg g hz⟩

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open MMP.Threefold.Bridges

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma two_of_add_one_eq_three {d : WithBot ℕ∞} (h : d + 1 = 3) : d = 2 := by
  have hb : d ≠ ⊥ := by rintro rfl; simpa using h
  lift d to ℕ∞ using hb with e
  have he : e + 1 = 3 := WithBot.coe_injective h
  have ht : e ≠ ⊤ := by rintro rfl; simp at he
  lift e to ℕ using ht with j
  have hj : j + 1 = 3 := ENat.coe_inj.mp he
  norm_num [show j = 2 by omega]

private lemma hyperplane_ne_bot_of_image_dimension_drop
    {k : Type u} [Field k] {V : Scheme.{u}} {n : ℕ}
    (g : V ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (a : Fin (n+1) → k)
    {W : Set (AlgebraicGeometry.Proj (polyGrading k n))} (sub : W ⊆ Set.range g)
    (d : ℕ) (dim : topologicalKrullDim W = d)
    (drop : topologicalKrullDim (W ∩ (Stacks.ProjectiveSpace.hyperplane (linearForm a)).support :
      Set (AlgebraicGeometry.Proj (polyGrading k n))) + 1 = topologicalKrullDim W) :
    hyperplaneSection g a ≠ ⊥ := by
  intro eq
  letI : V.Over (Spec (.of k)) := ⟨g ≫ Stacks.ProjectiveCohomology.projModelToSpec k n⟩
  have cover := coe_support_hyperplaneSection (φ := g) a
  rw [eq,Scheme.IdealSheafData.support_bot] at cover
  have hw : W ⊆ ((Stacks.ProjectiveSpace.hyperplane (linearForm a)).support : Set _) := by
    intro y hy
    obtain ⟨x,rfl⟩ := sub hy
    have mem : x ∈ ((⊤ : Closeds V) : Set V) := trivial
    rw [cover] at mem
    exact mem
  rw [Set.inter_eq_left.mpr hw,dim] at drop
  have bad : d + 1 = d := by exact_mod_cast drop
  omega

/-- Over the original algebraically closed field, two successive actual
hyperplanes have integral pullbacks under a morphism of a variety with
three-dimensional projective image. The resulting intersection meets any chosen
nonempty open of the source. The sections here live on the free locus; the
source need not be complete and the morphism need not be an immersion. -/
public theorem exists_proper_integral_projected_pair_meeting_open
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {U : Scheme.{u}} [U.Over (Spec (.of k))] [IsVariety k (U ↘ Spec (.of k))] {n : ℕ}
    (g : U ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (triangle : g ≫ Stacks.ProjectiveCohomology.projModelToSpec k n = U ↘ Spec (.of k))
    (dim : topologicalKrullDim (closure (Set.range g)) = 3)
    (V : U.Opens) (nonempty : (V : Set U).Nonempty) :
    ∃ a b : Fin (n+1) → k, a ≠ 0 ∧ b ≠ 0 ∧
      let D := hyperplaneSection g a
      let C := hyperplaneSection (D.subschemeι ≫ g) b
      IsIntegral D.subscheme ∧ IsIntegral C.subscheme ∧ D ≠ ⊥ ∧ C ≠ ⊥ ∧
      ∃ z : C.subscheme, D.subschemeι (C.subschemeι z) ∈ V := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  let p := Stacks.ProjectiveCohomology.projModelToSpec k n
  letI : IsIntegral U := (inferInstance : IsVariety k (U ↘ Spec (.of k))).toIsIntegral
  letI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of k))
  letI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace (U ↘ Spec (.of k))
  letI : IsNoetherian U := {}
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian P := {}
  letI : LocallyOfFiniteType g := MMP.Threefold.Bridges.locallyOfFiniteType_of_comp_eq triangle
  let W : Set P := g '' (V : Set U)
  have constr : Topology.IsConstructible W := g.isConstructible_image
    ((NoetherianSpace.isCompact _).isConstructible V.isOpen)
  have closureW : closure W = closure (Set.range g) := by
    apply Set.Subset.antisymm (closure_mono (Set.image_subset_range ..))
    apply closure_minimal _ isClosed_closure
    have h := image_closure_subset_closure_image (s := (V : Set U)) g.continuous
    rwa [(V.isOpen.dense nonempty).closure_eq,Set.image_univ] at h
  let m := V.ι ≫ g
  have rangem : Set.range m = W := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.1,x.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  letI : Nonempty V.toScheme := ⟨⟨nonempty.choose,nonempty.choose_spec⟩⟩
  letI : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have dimW : topologicalKrullDim W = 3 := by
    calc
      _ = topologicalKrullDim (closure W) := le_antisymm
        (topologicalKrullDim_le_of_subset subset_closure) (by
          rw [← rangem]
          exact MMP.Threefold.Bridges.topologicalKrullDim_closure_range_le_range p m)
      _ = 3 := closureW ▸ dim
  obtain ⟨a, ha, intD, _, drop⟩ :=
    exists_projected_integral_hyperplane g triangle (by rw [dim]; norm_num)
      W constr (by rw [dimW]; norm_num)
  let D := hyperplaneSection g a
  let g' := D.subschemeι ≫ g
  let V' : Set D.subscheme := D.subschemeι ⁻¹' (V : Set U)
  let W' : Set P := g' '' V'
  have firstImage : W' = W ∩ ((Stacks.ProjectiveSpace.hyperplane (linearForm a)).support :
      Set P) := projected_image_hyperplaneSection g a V
  have dimW' : topologicalKrullDim W' = 2 := by
    apply two_of_add_one_eq_three
    rw [firstImage, drop, dimW]
  have properD : D ≠ ⊥ :=
    hyperplane_ne_bot_of_image_dimension_drop g a (Set.image_subset_range ..) 3 dimW drop
  have constr' : Topology.IsConstructible W' := by
    rw [firstImage]
    apply constr.inter
    exact Topology.isConstructible_compl.mp ((NoetherianSpace.isCompact _).isConstructible
      (Stacks.ProjectiveSpace.hyperplane (linearForm a)).support.isClosed.isOpen_compl)
  letI : IsIntegral D.subscheme := intD
  letI : D.subscheme.Over (Spec (.of k)) := ⟨D.subschemeι ≫ U ↘ Spec (.of k)⟩
  letI : IsVariety k (D.subscheme ↘ Spec (.of k)) :=
    (show IsVariety k (D.subschemeι ≫ U ↘ Spec (.of k)) from { toIsIntegral := intD })
  have triangle' : g' ≫ p = D.subscheme ↘ Spec (.of k) := by
    change (D.subschemeι ≫ g) ≫ _ = D.subschemeι ≫ _
    rw [Category.assoc,triangle]
  have dim' : 2 ≤ topologicalKrullDim (closure (Set.range g')) := by
    rw [← dimW']
    exact topologicalKrullDim_le_of_subset
      (Set.Subset.trans (Set.image_subset_range ..) subset_closure)
  obtain ⟨b, hb, intC, hit, drop'⟩ :=
    exists_projected_integral_hyperplane g' triangle' dim' W' constr' (by rw [dimW']; norm_num)
  have properC := hyperplane_ne_bot_of_image_dimension_drop g' b
    (show W' ⊆ Set.range g' from Set.image_subset_range ..) 2 dimW' drop'
  obtain ⟨y,hy⟩ := hit
  rw [← projected_image_hyperplaneSection g' b V'] at hy
  obtain ⟨z, hz, _⟩ := hy
  exact ⟨a,b,ha,hb,intD,intC,properD,properC,z,hz⟩

public theorem exists_integral_projected_pair_meeting_open
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {U : Scheme.{u}} [U.Over (Spec (.of k))] [IsVariety k (U ↘ Spec (.of k))] {n : ℕ}
    (g : U ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (triangle : g ≫ Stacks.ProjectiveCohomology.projModelToSpec k n = U ↘ Spec (.of k))
    (dim : topologicalKrullDim (closure (Set.range g)) = 3)
    (V : U.Opens) (nonempty : (V : Set U).Nonempty) :
    ∃ a b : Fin (n+1) → k, a ≠ 0 ∧ b ≠ 0 ∧
      let D := hyperplaneSection g a
      let C := hyperplaneSection (D.subschemeι ≫ g) b
      IsIntegral D.subscheme ∧ IsIntegral C.subscheme ∧
      ∃ z : C.subscheme, D.subschemeι (C.subschemeι z) ∈ V := by
  obtain ⟨a,b,ha,hb,hD,hC,_,_,hz⟩ :=
    exists_proper_integral_projected_pair_meeting_open g triangle dim V nonempty
  exact ⟨a,b,ha,hb,hD,hC,hz⟩

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MMP.Threefold.Bridges.isInvertible_of_isInvertibleModule

/-- Choose a tuple spanning the *entire* vector space of hyperplanes through
the specified closed point. Their common support consists of this point
even when tested at nonclosed points. -/
public theorem exists_projected_point_coordinates
    {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    (y : AlgebraicGeometry.Proj (polyGrading k n)) (hy : IsClosed ({y} : Set _)) :
    ∃ h : Fin (n+1) → (Fin (n+1) → k),
      (∀ v, v ∈ Submodule.span k (Set.range h) ↔
        (linearForm v : MvPolynomial (Fin (n+1)) k) ∈ y.asHomogeneousIdeal) ∧
      ∀ z : AlgebraicGeometry.Proj (polyGrading k n),
        (∀ i, (linearForm (h i) : MvPolynomial (Fin (n+1)) k) ∈ z.asHomogeneousIdeal) ↔ z = y := by
  classical
  let V := Fin (n+1) → k
  let b := Pi.basisFun k (Fin (n+1))
  let e := MMP.Threefold.Bridges.projHomeomorph b
  let S := fun z => ProjectiveSpaceOfModule.pointSubmodule k V (e z)
  have mem (z) (v : V) : v ∈ S z ↔
      (linearForm v : MvPolynomial (Fin (n+1)) k) ∈ z.asHomogeneousIdeal := by
    have h := MMP.Threefold.Bridges.ι_mem_projHomeomorph_iff b z v
    have coeff : ⇑(b.repr v) = v := funext fun j => by simp [b]
    rw [coeff] at h
    exact (ProjectiveSpaceOfModule.mem_pointSubmodule_iff k V (e z) v).trans h
  let W := S y
  obtain ⟨r,hr⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let q : V →ₗ[k] V := W.subtype.comp r
  let h := fun i => q (b i)
  let M := Submodule.span k (Set.range h)
  have spanEq : M = W := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact (r (b i)).property
    · intro w hw
      have fixed : q w = w := congrArg Subtype.val (LinearMap.congr_fun hr (⟨w,hw⟩ : W))
      have decomposed : q w = ∑ i, b.repr w i • q (b i) := by
        conv_lhs => rw [← b.sum_repr w]
        simp only [map_sum,map_smul]
      rw [← fixed,decomposed]
      exact M.sum_mem fun i _ => M.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have ey : IsClosed ({e y} : Set _) := by
    rw [← Set.image_singleton]
    exact e.isClosedMap _ hy
  refine ⟨h,fun v => (show v ∈ M ↔ v ∈ W by rw [spanEq]).trans (mem y v),?_⟩
  intro z
  have cut : W ≤ S z ↔ z = y := by
    rw [← ProjectiveSpaceOfModule.mem_linearSubspace_iff k V W (e z)]
    change e z ∈ ProjectiveSpaceOfModule.linearSubspace k V
      (ProjectiveSpaceOfModule.pointSubmodule k V (e y)) ↔ _
    rw [ProjectiveSpaceOfModule.linearSubspace_pointSubmodule k V _ ey,Set.mem_singleton_iff]
    exact e.injective.eq_iff
  rw [← cut, ← spanEq]
  change (∀ i, _ ∈ z.asHomogeneousIdeal) ↔ Submodule.span k (Set.range h) ≤ S z
  rw [Submodule.span_le, Set.range_subset_iff]
  exact forall_congr' fun i => (mem z (h i)).symm

/-- A section vanishing at the support of a residue-field point pulls back to
the zero section on its actual residue-field scheme. -/
public theorem projected_vanishes_on_residue_point
    {X : Scheme.{u}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (v : Γ(L,⊤)) (y : X) (hy : y ∈ (zeroScheme X L v).support) :
    pullbackGlobalSections (X.fromSpecResidueField y) L v = 0 := by
  let I := zeroScheme X L v
  let t := X.fromSpecResidueField y
  have full : (I.comap t).support = ⊤ := by
    apply top_le_iff.mp
    intro x _
    rw [Scheme.IdealSheafData.support_comap]
    change X.fromSpecResidueField y x ∈ I.support
    simpa only [Scheme.fromSpecResidueField_apply] using hy
  have trivialIdeal := Scheme.IdealSheafData.support_eq_top_iff.mp full
  apply (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X L v t).2
  apply (factorsThrough_ideal_iff_ideal_le_ker I t).2
  rw [← Scheme.IdealSheafData.map_bot,Scheme.IdealSheafData.le_map_iff_comap_le]
  exact trivialIdeal.le

/-- The marked linear coordinates are free off the fibre; each vanishes
scheme-theoretically on every test that factors over a residue-field point. -/
public theorem exists_projected_coordinates_of_map
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {n : ℕ}
    (f : X ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (y : AlgebraicGeometry.Proj (polyGrading k n)) (hy : IsClosed ({y} : Set _)) :
    ∃ h : Fin (n+1) → (Fin (n+1) → k),
      (∀ v, v ∈ Submodule.span k (Set.range h) ↔
        (linearForm v : MvPolynomial (Fin (n+1)) k) ∈ y.asHomogeneousIdeal) ∧
      let L := twistOne k n
      let G := (Scheme.Modules.pullback f).obj L
      let v := fun i => pullbackGlobalSections f L (formSection (linearForm (h i)))
      (∀ x : X, (∃ i, x ∈ nonvanishingOpen X G (v i)) ↔ f x ≠ y) ∧
      ∀ {T : Scheme.{u}} (r : T ⟶ X) (a : T ⟶ Spec ((AlgebraicGeometry.Proj
          (polyGrading k n)).residueField y)),
        r ≫ f = a ≫ (AlgebraicGeometry.Proj (polyGrading k n)).fromSpecResidueField y →
        ∀ i, pullbackGlobalSections r G (v i) = 0 := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  let L := twistOne k n
  let G := (Scheme.Modules.pullback f).obj L
  letI : Stacks.Ample.IsInvertibleModule X G :=
    Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback f L
  obtain ⟨h,span,cut⟩ := exists_projected_point_coordinates y hy
  refine ⟨h,span,?_,?_⟩
  · intro x
    simp only [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    change (∃ i, f x ∈ nonvanishingOpen P L (formSection (linearForm (h i)))) ↔ f x ≠ y
    have offPoint := not_congr (cut (f x))
    simp only [not_forall] at offPoint
    exact (exists_congr fun i => mem_nonvanishingOpen_formSection_iff (linearForm (h i)) (f x)).trans offPoint
  · intro T r a triangle i
    let u := formSection (linearForm (h i))
    let I := zeroScheme P L u
    let point := P.fromSpecResidueField y
    have mem : y ∈ I.support :=
      (MMP.Threefold.Bridges.mem_support_hyperplane_iff (linearForm (h i)) y).2 ((cut y).2 rfl i)
    apply (Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff r f L u).1
    rw [triangle]
    exact Stacks.Divisors.pullbackGlobalSections_comp_eq_zero a point L u
      (projected_vanishes_on_residue_point L u y mem)

end FanoThreefolds.PanelE
end
