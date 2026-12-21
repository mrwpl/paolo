import FanoThreefolds.NativeGenusBoundNoSurfaceDrop
import FanoThreefolds.NativeGenusBoundCurveAlternative
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyPrincipal
import StacksFrontier.Topology.Dimension.DimensionLEOne

/-! A finite fibre on any noncontracted curve in a surface-preserving projection. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

variable {k : Type u} [Field k] {X Y C : Scheme.{u}}

private theorem dim_range (j : X ⟶ Y) [IsProper j] :
    topologicalKrullDim (Set.range j) = topologicalKrullDim j.image := by
  have range : (j.ker.support : Set Y) = Set.range j := by
    rw [j.support_ker,j.isClosedMap.isClosed_range.closure_eq]
  rw [← range]
  exact topologicalKrullDim_support_eq j.ker

/-- No component of the inverse image of the chosen curve can be a surface. -/
private theorem small_component [IsIntegral X] (j : X ⟶ Y) [IsProper j]
    (dx : topologicalKrullDim X = 3) (dy : topologicalKrullDim j.image = 3)
    (nd : NoSurfaceDrop j) {V : Set Y} (small : topologicalKrullDim V ≤ 1)
    (B : Set X) (cl : IsClosed B) (irr : IsIrreducible B) (inc : B ⊆ j ⁻¹' V) :
    topologicalKrullDim B ≤ 1 := by
  have proper : B ⊂ Set.univ := by
    refine ⟨Set.subset_univ B,?_⟩
    intro all
    have sub : Set.range j ⊆ V := by
      rintro _ ⟨x,rfl⟩
      exact inc (all (Set.mem_univ x))
    have h := (topologicalKrullDim_le_of_subset sub).trans small
    rw [dim_range j,dy] at h
    exact (by decide : ¬ (3 : WithBot ℕ∞) ≤ 1) h
  have ub : topologicalKrullDim B ≤ 2 :=
    topologicalKrullDim_le_pred_of_ssubset (n := 3) cl (IrreducibleSpace.isIrreducible_univ X) proper
      (by rw [topologicalKrullDim_univ,dx]; exact le_rfl)
  have ne : topologicalKrullDim B ≠ 2 := by
    intro eq
    let W : Closeds X := ⟨B,cl⟩
    let I := Scheme.IdealSheafData.vanishingIdeal W
    letI : IsReduced I.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
    letI : IrreducibleSpace I.subscheme := Subtype.irreducibleSpace irr
    letI : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
    have d : topologicalKrullDim I.subscheme = 2 := eq
    have two := nd I.subscheme I.subschemeι d
    have sub : Set.range (I.subschemeι ≫ j) ⊆ V := by
      rintro _ ⟨x,rfl⟩
      exact inc x.2
    have h := (topologicalKrullDim_le_of_subset sub).trans small
    rw [dim_range,two] at h
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) h
  exact ENat.WithBot.lt_add_one_iff.mp (lt_of_le_of_ne ub ne)

private theorem finite_piece [NoetherianSpace X] {B : Set X} (irr : IsIrreducible B)
    (dim : topologicalKrullDim B ≤ 1) {S : Set X} (cl : IsClosed S)
    (inc : S ⊆ B) (miss : ¬ B ⊆ S) : S.Finite := by
  letI : QuasiSober S := cl.isClosedEmbedding_subtypeVal.quasiSober
  have d : topologicalKrullDim S ≤ 0 :=
    topologicalKrullDim_le_pred_of_ssubset (n := 1) cl irr ⟨inc,miss⟩ dim
  have cover : (Subtype.val : S → X) '' Set.univ = S := by simp
  exact cover ▸ (Stacks.Topology.Dimension.finite_of_topologicalKrullDim_le_zero d).image Subtype.val

/-- Only finitely many closed points on a given closed subset of dimension
at most one can have infinite fibres. -/
theorem finite_bad_above [NoetherianSpace X] [IsIntegral X]
    (j : X ⟶ Y) [IsProper j] (dx : topologicalKrullDim X = 3)
    (dy : topologicalKrullDim j.image = 3) (nd : NoSurfaceDrop j)
    (V : Set Y) (cl : IsClosed V) (small : topologicalKrullDim V ≤ 1) :
    ∃ F : Set Y, F.Finite ∧ IsClosed F ∧ F ⊆ closedPoints Y ∧
      ∀ y ∈ V, IsClosed ({y} : Set Y) → y ∉ F → (j ⁻¹' {y}).Finite := by
  classical
  obtain ⟨S,fin,closed,irr,cov⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (cl.preimage j.continuous)
  letI : Finite S := fin.to_subtype
  choose rep mem using fun B : S => (irr B.1 B.2).nonempty
  let F := Set.range (fun B : S => j (rep B)) ∩ closedPoints Y
  have smallF : F.Finite := (Set.finite_range (fun B : S => j (rep B))).subset Set.inter_subset_left
  have closedF : IsClosed F := by
    have h : IsClosed (⋃ y ∈ F, ({y} : Set Y)) :=
      smallF.isClosed_biUnion fun _ hy => mem_closedPoints_iff.mp hy.2
    simpa only [Set.biUnion_of_singleton] using h
  refine ⟨F,smallF,closedF,Set.inter_subset_right,?_⟩
  intro y hy cy good
  have pieces (B : S) : (B.1 ∩ j ⁻¹' {y}).Finite := by
    have inc : B.1 ⊆ j ⁻¹' V := by rw [cov]; exact Set.subset_sUnion_of_mem B.2
    have d := small_component j dx dy nd small B.1 (closed _ B.2) (irr _ B.2) inc
    refine finite_piece (irr _ B.2) d ((closed _ B.2).inter (cy.preimage j.continuous))
      Set.inter_subset_left ?_
    intro all
    exact good ⟨⟨B,(all (mem B)).2⟩,mem_closedPoints_iff.mpr cy⟩
  refine (Set.finite_iUnion pieces).subset ?_
  intro x hx
  have inV : x ∈ j ⁻¹' V := by
    change j x ∈ V
    rw [show j x = y from hx]
    exact hy
  rw [cov] at inV
  obtain ⟨B,hB,bx⟩ := Set.mem_sUnion.mp inV
  exact Set.mem_iUnion.mpr ⟨⟨B,hB⟩,bx,hx⟩

/-- The generic image cannot be one of finitely many closed points when
the curve is nonconstant. A Jacobson specialization avoids all of them. -/
private theorem avoid_finite [IsIntegral C] [JacobsonSpace C]
    (h : C ⟶ Y) (nc : ¬ ∃ y : Y, Set.range h = {y})
    (F : Set Y) (cl : IsClosed F) (points : F ⊆ closedPoints Y) :
    ∃ x : C, IsClosed ({x} : Set C) ∧ h x ∉ F := by
  have good : ((h ⁻¹' F)ᶜ).Nonempty := by
    refine ⟨genericPoint C,?_⟩
    intro bad
    have closed : IsClosed ({h (genericPoint C)} : Set Y) :=
      mem_closedPoints_iff.mp (points bad)
    have full : Set.univ ⊆ h ⁻¹' {h (genericPoint C)} := by
      rw [← genericPoint_spec C]
      exact closure_minimal (Set.singleton_subset_iff.mpr rfl) (closed.preimage h.continuous)
    exact nc ⟨_,Set.range_eq_singleton fun x => full (Set.mem_univ x)⟩
  obtain ⟨x,avoid,cx⟩ := nonempty_inter_closedPoints good
    (cl.preimage h.continuous).isOpen_compl.isLocallyClosed
  exact ⟨x,mem_closedPoints_iff.mp cx,avoid⟩

/-- On each integral closed curve of positive pullback degree there is a
closed point with finite fibre for the ambient projection. -/
theorem exists_finite_on_curve [IsIntegral X]
    (q : X ⟶ Spec (.of k)) [IsProper q] (dx : topologicalKrullDim X = 3)
    (r : Y ⟶ Spec (.of k)) [IsProper r] (j : X ⟶ Y) [IsProper j] (tr : j ≫ r = q)
    (dy : topologicalKrullDim j.image = 3) (nd : NoSurfaceDrop j)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (pol : (Scheme.Modules.pullback j).obj L ≅ A)
    [IsIntegral C] (i : C ⟶ X) [IsClosedImmersion i] (d : topologicalKrullDim C = 1)
    (pos : 0 < MMP.Mori.degreeOn k q i d.le A) :
    ∃ x : C, IsClosed ({x} : Set C) ∧ (j ⁻¹' {j (i x)}).Finite := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  letI : IsNoetherian X := ⟨⟩
  letI : NoetherianSpace X := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := X)
  letI : IsCurve k ((i ≫ j) ≫ r) :=
    { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := d }
  letI : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace ((i ≫ j) ≫ r)
  have nc : ¬ ∃ y : Y, Set.range (i ≫ j) = {y} := fun pt =>
    pos.ne' (contracted_degree_zero q r j tr L A pol i d pt)
  have small := (dim_range (i ≫ j)).le.trans (MMP.Mori.topologicalKrullDim_image_le_one r (i ≫ j))
  obtain ⟨F,_,cl,pts,good⟩ := finite_bad_above j dx dy nd _
    (i ≫ j).isClosedMap.isClosed_range small
  obtain ⟨x,cx,out⟩ := avoid_finite (i ≫ j) nc F cl pts
  refine ⟨x,cx,good ((i ≫ j) x) ⟨x,rfl⟩ ?_ out⟩
  simpa only [Set.image_singleton] using (i ≫ j).isClosedMap _ cx

end FanoThreefolds.PanelE.GenusBound.Point
