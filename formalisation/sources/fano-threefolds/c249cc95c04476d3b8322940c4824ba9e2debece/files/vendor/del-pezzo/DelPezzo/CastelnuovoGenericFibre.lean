import DelPezzo.CastelnuovoPlaneReconstruction
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueField
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.IrreducibleOfDominant
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ResidueFieldSquare

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart

universe u

namespace DelPezzo

noncomputable section

/-- Two integral schemes locally of finite type over a field are birational over that field
if its scalar maps agree on a common preimmersion through their two generic points. -/
theorem birationalOver_of_commonGenericPreimmersion {k : Type u} [Field k]
    {X Y T : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    (a : T ⟶ X) (b : T ⟶ Y) [IsPreimmersion a] [IsPreimmersion b]
    (t : T) (ha : a t = genericPoint X) (hb : b t = genericPoint Y)
    (hab : a ≫ sX = b ≫ sY) : Scheme.BirationalOver sX sY := by
  letI : IsIso (a.residueFieldMap t) := isIso_residueFieldMap_of_isPreimmersion a t
  letI : IsIso (b.residueFieldMap t) := isIso_residueFieldMap_of_isPreimmersion b t
  let eX := (X.residueFieldCongr ha).symm ≪≫ asIso (a.residueFieldMap t)
  let eY := (Y.residueFieldCongr hb).symm ≪≫ asIso (b.residueFieldMap t)
  have hX : sX.appTop ≫ X.Γevaluation (genericPoint X) ≫ eX.hom =
      (a ≫ sX).appTop ≫ T.Γevaluation t := by
    dsimp only [eX, Iso.trans_hom, Iso.symm_hom, asIso_hom]
    rw [Γevaluation_residueFieldCongr_inv_assoc, Scheme.Γevaluation_naturality,
      Scheme.Hom.comp_appTop, Category.assoc]
  have hY : sY.appTop ≫ Y.Γevaluation (genericPoint Y) ≫ eY.hom =
      (b ≫ sY).appTop ≫ T.Γevaluation t := by
    dsimp only [eY, Iso.trans_hom, Iso.symm_hom, asIso_hom]
    rw [Γevaluation_residueFieldCongr_inv_assoc, Scheme.Γevaluation_naturality,
      Scheme.Hom.comp_appTop, Category.assoc]
  let e := eX ≪≫ eY.symm
  have hglobal : sX.appTop ≫ X.Γevaluation (genericPoint X) ≫ e.hom =
      sY.appTop ≫ Y.Γevaluation (genericPoint Y) := by
    apply (cancel_mono eY.hom).1
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hX, hY, hab]
  exact birationalOver_of_residueFieldIso sX sY (Subsingleton.elim _ _) e
    (residueFieldMap_comp_eq_of_appTop sX sY (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      e.hom hglobal)

private theorem dominant_genericFibreInclusion {X B : Scheme.{u}}
    [IrreducibleSpace X] [IrreducibleSpace B] (f : X ⟶ B) [IsDominant f] :
    IsDominant (f.fiberι (genericPoint B)) := by
  have hmem : genericPoint X ∈ Set.range (f.fiberι (genericPoint B)) := by
    rw [f.range_fiberι]
    exact f.base_genericPoint_eq_of_denseRange f.denseRange (genericPoint_spec B)
  exact ⟨Dense.mono (Set.singleton_subset_iff.mpr hmem)
    (dense_iff_closure_eq.mpr (genericPoint_closure X))⟩

/-- An isomorphism of dense opens of the generic fibres over the residue field induces an
isomorphism of dense opens of the total spaces over the original field. -/
theorem birationalOver_of_birationalGenericFibres {k : Type u} [Field k]
    {B X Y : Scheme.{u}} [IrreducibleSpace B] [IsIntegral X] [IsIntegral Y]
    (q : B ⟶ Spec (.of k)) (f : X ⟶ B) (g : Y ⟶ B) [IsDominant f] [IsDominant g]
    [LocallyOfFiniteType (f ≫ q)] [LocallyOfFiniteType (g ≫ q)]
    (h : Scheme.BirationalOver (f.fiberToSpecResidueField (genericPoint B))
      (g.fiberToSpecResidueField (genericPoint B))) : Scheme.BirationalOver (f ≫ q) (g ≫ q) := by
  let η := genericPoint B
  obtain ⟨p, hp⟩ := h
  letI : IrreducibleSpace (f.fiber η) :=
    f.irreducibleSpace_fiber_of_denseRange f.denseRange (genericPoint_spec B)
  letI : Nonempty p.source.toScheme := p.dense_source.nonempty.to_subtype
  letI : IrreducibleSpace p.source.toScheme := p.source.ι.isOpenEmbedding.irreducibleSpace
  letI : IsDominant p.source.ι := ⟨by
    change Dense (Set.range p.source.ι)
    simpa only [Scheme.Opens.range_ι] using p.dense_source⟩
  letI : IsDominant p.target.ι := ⟨by
    change Dense (Set.range p.target.ι)
    simpa only [Scheme.Opens.range_ι] using p.dense_target⟩
  letI : IsDominant (f.fiberι η) := dominant_genericFibreInclusion f
  letI : IsDominant (g.fiberι η) := dominant_genericFibreInclusion g
  let a := p.source.ι ≫ f.fiberι η
  let b := p.iso.hom ≫ p.target.ι ≫ g.fiberι η
  refine birationalOver_of_commonGenericPreimmersion (f ≫ q) (g ≫ q) a b
    (genericPoint p.source.toScheme)
    (a.base_genericPoint_eq_of_denseRange a.denseRange (genericPoint_spec X))
    (b.base_genericPoint_eq_of_denseRange b.denseRange (genericPoint_spec Y)) ?_
  have he : p.iso.hom ≫ p.target.ι ≫ g.fiberToSpecResidueField η =
      p.source.ι ≫ f.fiberToSpecResidueField η := hp
  simpa only [a, b, Category.assoc, Scheme.Hom.fiber_fac_assoc] using
    congrArg (fun m => m ≫ B.fromSpecResidueField η ≫ q) he.symm

/-- The affine line over an integral curve with an affine-line chart has a dense
affine-plane chart, compatibly with the structure maps to the field. -/
theorem birationalOver_affineLineOverCurve_projectivePlane {k : Type u} [Field k]
    {B : Scheme.{u}} [IsIntegral B] (q : B ⟶ Spec (.of k))
    (c : AffineSpace (ULift.{u} (Fin 1)) (Spec (.of k)) ⟶ B) [IsOpenImmersion c]
    (hc : c ≫ q = (AffineSpace (ULift.{u} (Fin 1)) (Spec (.of k)) ↘ Spec (.of k))) :
    Scheme.BirationalOver ((AffineSpace (ULift.{u} (Fin 1)) B ↘ B) ≫ q)
      (projToSpecCoeff k 2) := by
  let I := ULift.{u} (Fin 1)
  let S := Spec (.of k)
  let m := AffineSpace.map I c
  letI : IsOpenImmersion m := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (AffineSpace.isPullback_map (n := I) c).flip inferInstance
  letI : IsDominant m :=
    ⟨m.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let t := Stacks.Chow.affineSpaceSumIso I I S
  let d := t.hom ≫ m
  have hd : d ≫ (AffineSpace I B ↘ B) ≫ q = (AffineSpace (I ⊕ I) S ↘ S) := by
    change (t.hom ≫ AffineSpace.map I c) ≫ (AffineSpace I B ↘ B) ≫ q = _
    rw [Category.assoc, AffineSpace.map_over_assoc, hc,
      ← Category.assoc t.hom, Stacks.Chow.affineSpaceSumIso_hom_over, AffineSpace.reindex_over]
  let e : I ⊕ I ≃ Fin 2 := (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans finSumFinEquiv
  exact (d.birationalOver _ _ hd).symm.trans
    (birationalOver_affineSpace_polynomialProjectiveSpace k 2 e)

/-- A dominant integral finite-type surface over a rational base is birational to
the actual projective plane when the generic fibre is birational to the actual
projective line over the residue field of the generic point. -/
theorem birationalOver_projectivePlane_of_rationalGenericFibre {k : Type u} [Field k]
    {B X : Scheme.{u}} [IsIntegral B] [IsIntegral X] (q : B ⟶ Spec (.of k))
    [LocallyOfFiniteType q] (f : X ⟶ B) [IsDominant f] [LocallyOfFiniteType (f ≫ q)]
    (c : AffineSpace (ULift.{u} (Fin 1)) (Spec (.of k)) ⟶ B) [IsOpenImmersion c]
    (hc : c ≫ q = (AffineSpace (ULift.{u} (Fin 1)) (Spec (.of k)) ↘ Spec (.of k)))
    (h : Scheme.BirationalOver (f.fiberToSpecResidueField (genericPoint B))
      (projToSpecCoeff (B.residueField (genericPoint B)) 1)) :
    Scheme.BirationalOver (f ≫ q) (projToSpecCoeff k 2) := by
  let I := ULift.{u} (Fin 1)
  let η := genericPoint B
  let K := B.residueField η
  let g : AffineSpace I B ⟶ B := AffineSpace I B ↘ B
  let t := AffineSpace.isPullback_map (n := I) (B.fromSpecResidueField η)
  have he : Scheme.BirationalOver (AffineSpace I (Spec K) ↘ Spec K)
      (g.fiberToSpecResidueField η) :=
    t.isoPullback.hom.birationalOver _ _ t.isoPullback_hom_snd
  have hη : Scheme.BirationalOver (f.fiberToSpecResidueField η) (g.fiberToSpecResidueField η) :=
    h.trans ((birationalOver_affineSpace_polynomialProjectiveSpace K 1
      (Equiv.ulift : I ≃ Fin 1)).symm.trans he)
  exact (birationalOver_of_birationalGenericFibres q f g hη).trans
    (birationalOver_affineLineOverCurve_projectivePlane q c hc)

/-- A pencil over the polynomial projective line whose generic fibre is rational over
its own field of definition exhibits the total space as birational over `k` to `ℙ²`. -/
theorem birationalOver_projectivePlane_of_rationalPencil (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Proj (polyGrading k 1))
    [IsDominant f] [LocallyOfFiniteType (f ≫ projToSpecCoeff k 1)]
    (h : Scheme.BirationalOver (f.fiberToSpecResidueField (genericPoint _))
      (projToSpecCoeff ((AlgebraicGeometry.Proj (polyGrading k 1)).residueField (genericPoint _)) 1)) :
    Scheme.BirationalOver (f ≫ projToSpecCoeff k 1) (projToSpecCoeff k 2) := by
  letI : Smooth (projToSpecCoeff k 1) := smooth_projToSpecCoeff k 1
  let S := Spec (.of k)
  let e := (Equiv.ulift : ULift.{u} (Fin 1) ≃ Fin 1).trans (finSuccAboveEquiv (0 : Fin 2))
  let t := Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k 1
  let c := projectiveSpaceOver.affineChart 1 0 e S ≫ t.iso.hom
  have ht : t.iso.hom ≫ projToSpecCoeff k 1 = (projectiveSpaceOver 1 S ↘ S) := t.toBase
  refine birationalOver_projectivePlane_of_rationalGenericFibre (projToSpecCoeff k 1) f c ?_ h
  exact (Category.assoc _ _ _).trans
    ((congrArg (projectiveSpaceOver.affineChart 1 0 e S ≫ ·) ht).trans
      (projectiveSpaceOver.affineChart_over _ _ _ _))

end

end DelPezzo
