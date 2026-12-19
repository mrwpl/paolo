import FanoThreefolds.NativeGenusBoundSurfaceContraction
import FanoThreefolds.NativeGenusBoundSectionCost
import FanoThreefolds.PanelEProjectedBertini

/-! A hyperplane on an integral surface with two-dimensional image.
Only the threefold will need to be smooth in the adjunction argument. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DelPezzo
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (hyperplaneSection linearForm twistOne formSection)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag Point

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {S X : Scheme.{u}} {n : ℕ}

private theorem cut_proper (g : S ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (a : Fin (n+1) → k) (d : topologicalKrullDim (Set.range g) = 2)
    (drop : topologicalKrullDim (Set.range g ∩
        (Stacks.ProjectiveSpace.hyperplane (linearForm a)).support :
        Set (AlgebraicGeometry.Proj (polyGrading k n))) + 1 = topologicalKrullDim (Set.range g)) :
    hyperplaneSection g a ≠ ⊥ := by
  intro eq
  letI : S.Over (Spec (.of k)) := ⟨g ≫ projToSpecCoeff k n⟩
  have cover := MMP.Threefold.Bridges.coe_support_hyperplaneSection (φ := g) a
  rw [eq,Scheme.IdealSheafData.support_bot] at cover
  have hw : Set.range g ⊆ ((Stacks.ProjectiveSpace.hyperplane (linearForm a)).support : Set _) := by
    rintro _ ⟨x,rfl⟩
    have mem : x ∈ ((⊤ : Closeds S) : Set S) := trivial
    rw [cover] at mem
    exact mem
  rw [Set.inter_eq_left.mpr hw,d] at drop
  exact (by decide : ¬ (2 : WithBot ℕ∞) + 1 = 2) drop

set_option maxHeartbeats 500000 in
theorem integral_surface_cut [IsAlgClosed k] [CharZero k] [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [IsProper s] (ds : topologicalKrullDim S = 2)
    (g : S ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsProper g]
    (tri : g ≫ projToSpecCoeff k n = s) (image : topologicalKrullDim g.image = 2) :
    ∃ (C : S.IdealSheafData) (cart : IsEffectiveCartierDivisor C),
      letI := cart
      IsIntegral C.subscheme ∧ topologicalKrullDim C.subscheme = 1 ∧
      picardClass C = schemePullbackClassHom g (pointLineClass (twistOne k n)) := by
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  let p := projToSpecCoeff k n
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k n
  letI : S.Over (Spec (.of k)) := ⟨s⟩
  letI : IsVariety k (S ↘ Spec (.of k)) := (show IsVariety k s from {})
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian P := {}
  letI : NoetherianSpace P := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := P)
  have tr : g ≫ Stacks.ProjectiveCohomology.projModelToSpec k n = S ↘ Spec (.of k) := by
    rw [← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    exact tri
  have dh : topologicalKrullDim (closure (Set.range g)) = 2 := by
    have fg : Set.range g.imageι = closure (Set.range g) := g.ker.range_subschemeι.trans g.support_ker
    rw [← fg,topologicalKrullDim_range_eq g.imageι]
    exact image
  have dr : topologicalKrullDim (Set.range g) = 2 := by
    rw [← g.isClosedMap.isClosed_range.closure_eq]
    exact dh
  have constr : Topology.IsConstructible (Set.range g) :=
    Topology.isConstructible_compl.mp ((NoetherianSpace.isCompact _).isConstructible
      g.isClosedMap.isClosed_range.isOpen_compl)
  obtain ⟨a,_,intC,_,drop⟩ := exists_projected_integral_hyperplane g tr dh.ge
    (Set.range g) constr ((by decide : (1 : WithBot ℕ∞) ≤ 2).trans dr.ge)
  let T := twistOne k n
  let M := (Scheme.Modules.pullback g).obj T
  letI : Stacks.Ample.IsInvertibleModule S M := isInvertible_pullbackObj g T
  let v := pullbackGlobalSections g T (formSection (linearForm a))
  let t := Stacks.SheafOfModules.sectionsOfTop M v
  let C := zeroScheme S M (t.eval (op ⊤))
  have eq : C = hyperplaneSection g a := by
    unfold C t
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top]
    exact Stacks.Divisors.zeroScheme_pullback g T (formSection (linearForm a))
  have nz : t.eval (op ⊤) ≠ 0 := by
    intro z
    apply cut_proper g a dr drop
    rw [← eq]
    unfold C
    rw [z,zeroScheme_zero]
  have reg := isRegularSection_of_eval_top_ne_zero M t nz
  letI cart : IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection S M t).mpr reg
  letI : IsIntegral C.subscheme := by rw [eq]; exact intC
  have dim := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s C cart (d := 1) ds
  refine ⟨C,cart,inferInstance,dim,?_⟩
  have cls : schemePullbackClassHom g (pointLineClass T) = pointLineClass M :=
    CubicPicard.pullbackClass_of_iso g T M _ _ (Iso.refl _)
  refine Eq.trans ?_ cls.symm
  exact (S.picardClass_eq_iff (divisorSheaf C) M _ _).2
    ⟨(invertibleSheafIsoZeroSchemeOfIsRegularSection M t reg).symm⟩

private theorem cut_modules (s : X ⟶ Spec (.of k)) [IsProper s]
    (hd : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (dim : topologicalKrullDim D.subscheme ≤ 2)
    (U V : X.Modules) [u : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 U]
    [v : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 V] :
    letI := DelPezzo.invertible_pair U V
    picardIntersection k s (𝟙 X) 3 hd.le
      ![picardClass D,X.picardClass U u,X.picardClass V v] =
      intersectionNumber k s D.subschemeι 2 dim ![U,V] := by
  letI := DelPezzo.invertible_pair U V
  let L : Fin 3 → X.Modules := ![Stacks.Divisors.divisorSheaf D,U,V]
  letI hL (j : Fin 3) : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j) := by
    fin_cases j <;> dsimp [L] <;> infer_instance
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 hd.le L D dim
    ((Scheme.Modules.pullbackId X).app (Stacks.Divisors.divisorSheaf D))
  have eq : (fun j => X.picardClass (L j) (hL j)) =
      ![picardClass D,X.picardClass U u,X.picardClass V v] := by funext j; fin_cases j <;> rfl
  rw [← eq]
  refine (picardIntersection_picardClass k s (𝟙 X) 3 hd.le L).trans ?_
  refine Eq.trans (b := intersectionNumber k s D.subschemeι 2 dim
    (fun j => L j.succ)) (by simpa only [Category.comp_id] using cut) ?_
  exact intersectionNumber_congr_family k s D.subschemeι 2 dim
    (M := ![U,V]) (funext fun j => by fin_cases j <;> rfl)

private theorem restrict_modules (s : X ⟶ Spec (.of k)) [IsProper s]
    [IsIntegral S] (j : S ⟶ X) [IsClosedImmersion j] (dim : topologicalKrullDim S = 2)
    (U V : X.Modules) [u : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 U]
    [v : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 V] :
    letI := DelPezzo.invertible_pair U V
    intersectionNumber k s j.ker.subschemeι 2 (Section.surface_image_dim j dim).le ![U,V] =
      surfacePicardForm (j ≫ s) dim.le
        (schemePullbackClassHom j (X.picardClass U u))
        (schemePullbackClassHom j (X.picardClass V v)) := by
  letI := DelPezzo.invertible_pair U V
  let L := (Scheme.Modules.pullback j).obj U
  let M := (Scheme.Modules.pullback j).obj V
  letI := DelPezzo.invertible_pair L M
  have eu := CubicPicard.pullbackClass_of_iso j U L u inferInstance (Iso.refl _)
  have ev := CubicPicard.pullbackClass_of_iso j V M v inferInstance (Iso.refl _)
  rw [eu,ev]
  refine (intersectionNumber_subschemeι_ker_eq k s j 2 dim
    (Section.surface_image_dim j dim).le ![U,V]).symm.trans ?_
  refine Eq.trans ?_ (surfacePicardForm_picardClass (j ≫ s) dim.le L M).symm
  exact intersectionNumber_congr_family k (j ≫ s) (𝟙 S) 2 dim.le
    (M := ![L,M]) (funext fun i => by fin_cases i <;> rfl)


/-- The mixed product can be read on any integral Cartier surface. -/
theorem integral_cartier_pair (s : X ⟶ Spec (.of k)) [IsProper s]
    (hd : topologicalKrullDim X = 3)
    [IsIntegral S] (j : S ⟶ X) [IsClosedImmersion j] (dim : topologicalKrullDim S = 2)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (image : j.ker = D)
    (a b : X.picardGroup) :
    picardIntersection k s (𝟙 X) 3 hd.le ![picardClass D,a,b] =
      surfacePicardForm (j ≫ s) dim.le (schemePullbackClassHom j a)
        (schemePullbackClassHom j b) := by
  subst D
  obtain ⟨U,u,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf a
  obtain ⟨V,v,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf b
  letI := u.toAlgebraicGeometry
  letI := v.toAlgebraicGeometry
  exact (cut_modules s hd j.ker (Section.surface_image_dim j dim).le U V).trans
    (restrict_modules s j dim U V)

/-- Restrict the surface pairing to the curve itself. -/
theorem surface_pair_degree (s : S ⟶ Spec (.of k)) [IsProper s]
    (ds : topologicalKrullDim S = 2)
    (E : S.IdealSheafData) [IsEffectiveCartierDivisor E]
    (hd : topologicalKrullDim E.subscheme ≤ 1) (N : S.Modules)
    [n : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 N] :
    surfacePicardForm s ds.le (S.picardClass N n) (picardClass E) =
      invertibleCurveDegree k (E.subschemeι ≫ s) hd ((Scheme.Modules.pullback E.subschemeι).obj N) := by
  let T : S.Modules := divisorSheaf E
  letI hT : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 T :=
    Stacks.Divisors.isInvertible_invertibleSheaf_picard E
  letI := DelPezzo.invertible_pair T N
  change surfacePicardForm s ds.le (S.picardClass N n) (S.picardClass T hT) = _
  refine (surfacePicardForm_comm s ds.le (S.picardClass N n) (S.picardClass T hT)).trans
    ((surfacePicardForm_picardClass s ds.le T N).trans ?_)
  unfold surfacePair
  rw [intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 S) 1 ds.le
    ![T,N] E hd ((Scheme.Modules.pullbackId S).app T)]
  simp only [Category.comp_id]
  rw [intersectionNumber_congr_family k s E.subschemeι 1 hd
    (show (fun i : Fin 1 => ![T,N] i.succ) = fun _ => N from funext fun i => by fin_cases i; rfl)]
  exact intersectionNumber_one_eq_invertibleCurveDegree k s E.subschemeι hd N

/-- Negativity against a pullback from the image rules out sections.
No ampleness of the pullback on the source is required. -/
theorem negative_sections [IsIntegral S] (s : S ⟶ Spec (.of k)) [IsProper s]
    (dim : topologicalKrullDim S = 2) (a : S.picardGroup)
    (p : X ⟶ Spec (.of k)) [IsProper p] (g : S ⟶ X) (tri : g ≫ p = s)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (amp : Scheme.Modules.IsAmple X L)
    (neg : surfacePicardForm s dim.le a (schemePullbackClassHom g (pointLineClass L)) < 0) :
    sections s a ≤ 0 := by
  by_contra! pos
  let M := picardRep a
  letI im : Stacks.Ample.IsInvertibleModule S M := isInvertible_picardRep a
  have eq : sections s a = (Module.finrank k (globalSectionsOverField k s M) : ℤ) :=
    (congrArg (sections s) (picardClass_picardRep a).symm).trans (sections_global s M im)
  rw [eq] at pos
  letI : Nontrivial (globalSectionsOverField k s M) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : globalSectionsOverField k s M)
  have ha : pointLineClass M = a := picardClass_picardRep a
  have b := effective_pullback_nonneg s dim M x hx p g tri L amp
  rw [ha] at b
  exact (not_le.mpr neg) b

end FanoThreefolds.PanelE.GenusBound.Conic
