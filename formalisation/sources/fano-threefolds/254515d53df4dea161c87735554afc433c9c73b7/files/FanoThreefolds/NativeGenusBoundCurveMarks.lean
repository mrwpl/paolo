import FanoThreefolds.NativeGenusBoundMovingMarks
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyPrincipal
import StacksFrontier.Topology.Dimension.DimensionLEOne

/-! Local scalar equations at distinct closed points of a curve component. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

variable {X C : Scheme.{u}} {W B Z : Set X}

theorem curve_equal (cl : IsClosed W) (d : topologicalKrullDim W = 1)
    (irr : IsIrreducible Z) (ub : topologicalKrullDim Z ≤ 1) (inc : W ⊆ Z) : W = Z := by
  refine Set.Subset.antisymm inc ?_
  by_contra ne
  have h : topologicalKrullDim W ≤ 0 :=
    topologicalKrullDim_le_pred_of_ssubset (n := 1) cl irr ⟨inc,ne⟩ ub
  rw [d] at h
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) h

/-- A nonempty open of a curve component avoids the other components. -/
theorem only_curve [NoetherianSpace X] (cb : IsClosed B) (db : topologicalKrullDim B ≤ 1)
    (cl : IsClosed W) (irr : IsIrreducible W) (d : topologicalKrullDim W = 1) (inc : W ⊆ B) :
    ∃ V : X.Opens, (W ∩ (V : Set X)).Nonempty ∧ B ∩ (V : Set X) ⊆ W := by
  classical
  obtain ⟨S,fin,closed,irred,cov⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible cb
  let F := S \ {W}
  have bad : IsClosed (⋃ Z ∈ F, Z) :=
    (fin.sdiff (t := {W})).isClosed_biUnion fun Z h => closed Z h.1
  let V : X.Opens := ⟨_,bad.isOpen_compl⟩
  refine ⟨V,⟨irr.genericPoint,(irr.isGenericPoint_genericPoint cl).mem,?_⟩,?_⟩
  · intro h
    obtain ⟨Z,hZ,gen⟩ := Set.mem_iUnion₂.mp (show irr.genericPoint ∈ ⋃ Z ∈ F, Z from h)
    have sub : Z ⊆ B := by rw [cov]; exact Set.subset_sUnion_of_mem hZ.1
    have wz : W ⊆ Z := by
      rw [← irr.closure_genericPoint cl]
      exact closure_minimal (Set.singleton_subset_iff.mpr gen) (closed Z hZ.1)
    exact hZ.2 ((curve_equal cl d (irred Z hZ.1)
      ((topologicalKrullDim_le_of_subset sub).trans db) wz).symm)
  · rintro x ⟨xb,xv⟩
    rw [cov] at xb
    obtain ⟨Z,hZ,xz⟩ := Set.mem_sUnion.mp xb
    by_cases eq : Z = W
    · exact eq ▸ xz
    exact False.elim (xv (Set.mem_iUnion₂.mpr ⟨Z,⟨hZ,eq⟩,xz⟩))

private theorem zero_set_closed_away [NoetherianSpace X] (cl : IsClosed W)
    (irr : IsIrreducible W) (d : topologicalKrullDim W = 1) {V : X.Opens}
    (a : Γ(X, V)) (ha : irr.genericPoint ∈ X.basicOpen a) (x : X) :
    IsClosed ((W \ (X.basicOpen a : Set X)) \ {x}) := by
  let F := W \ (X.basicOpen a : Set X)
  have cf : IsClosed F := cl.sdiff (X.basicOpen a).isOpen
  letI : QuasiSober F := cf.isClosedEmbedding_subtypeVal.quasiSober
  have proper : F ⊂ W := ⟨Set.sdiff_subset,fun h =>
    (h (irr.isGenericPoint_genericPoint cl).mem).2 ha⟩
  have dz : topologicalKrullDim F ≤ 0 :=
    topologicalKrullDim_le_pred_of_ssubset (n := 1) cf irr proper d.le
  have ff : F.Finite := by
    have cover : (Subtype.val : F → X) '' Set.univ = F := by simp
    exact cover ▸ (Stacks.Topology.Dimension.finite_of_topologicalKrullDim_le_zero dz).image Subtype.val
  have single (y : X) (hy : y ∈ F) : IsClosed ({y} : Set X) := by
    have h := Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero dz (⟨y,hy⟩ : F)
    simpa only [Set.image_singleton] using cf.isClosedEmbedding_subtypeVal.isClosedMap _ h
  have all : IsClosed (⋃ y ∈ F \ {x}, ({y} : Set X)) :=
    ff.sdiff.isClosed_biUnion fun y h => single y h.1
  simpa only [Set.biUnion_of_singleton] using all

/-- One local function on the ambient scheme isolates each closed point
away from the other components of the carrier. -/
theorem isolated_on_curve [NoetherianSpace X]
    (cl : IsClosed W) (irr : IsIrreducible W) (d : topologicalKrullDim W = 1)
    (V : X.Opens) (only : B ∩ (V : Set X) ⊆ W)
    (x : X) (cx : IsClosed ({x} : Set X)) (xw : x ∈ W) (xv : x ∈ V) :
    IsolatedOn B x := by
  obtain ⟨_,⟨R,hr,rfl⟩,xr,rv⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open xv V.isOpen
  have gen : irr.genericPoint ∈ R :=
    ((irr.isGenericPoint_genericPoint cl).specializes xw).mem_open R.isOpen xr
  have ne : irr.genericPoint ≠ x := by
    intro e
    have eq : W = {x} := (irr.closure_genericPoint cl).symm.trans
      ((congrArg (fun z => closure ({z} : Set X)) e).trans cx.closure_eq)
    rw [eq,topologicalKrullDim_eq_zero_of_subsingleton] at d
    exact (by decide : (0 : WithBot ℕ∞) ≠ 1) d
  let O : X.Opens := ⟨_,cx.isOpen_compl⟩
  obtain ⟨a,ao,ha⟩ := hr.exists_basicOpen_le (V := O) ⟨irr.genericPoint,ne⟩ gen
  have closed := zero_set_closed_away cl irr d a ha x
  let U := R ⊓ (⟨_,closed.isOpen_compl⟩ : X.Opens)
  let res : U ≤ R := inf_le_left
  let b := X.presheaf.map (homOfLE res).op a
  have xb : x ∉ X.basicOpen a := fun h => ao h rfl
  have eq : X.basicOpen b = U ⊓ X.basicOpen a := X.basicOpen_res _ _
  refine ⟨U,b,⟨xr,fun h => h.2 rfl⟩,?_,?_⟩
  · rw [eq]
    exact fun h => xb h.2
  · intro y yb yu vanish
    rw [eq] at vanish
    by_contra h
    exact yu.2 ⟨⟨only ⟨yb,rv yu.1⟩,fun hy => vanish ⟨yu,hy⟩⟩,h⟩

/-- Three distinct closed points can be chosen in any nonempty open of the
integral parameter curve. -/
theorem three_closed [IsIntegral C] [JacobsonSpace C] (d : topologicalKrullDim C = 1)
    (V : C.Opens) (gen : genericPoint C ∈ V) :
    ∃ x : Fin 3 → C, Function.Injective x ∧ ∀ i, x i ∈ V ∧ IsClosed ({x i} : Set C) := by
  have ng : ¬ IsClosed ({genericPoint C} : Set C) := by
    intro h
    have all (x : C) : x = genericPoint C := (genericPoint_specializes x).mem_closed h rfl
    letI : Subsingleton C := ⟨fun a b => (all a).trans (all b).symm⟩
    have dz : topologicalKrullDim C = 0 := topologicalKrullDim_eq_zero_of_subsingleton
    exact (by decide : (1 : WithBot ℕ∞) ≠ 0) (d.symm.trans dz)
  have diff {x : C} (h : IsClosed ({x} : Set C)) : genericPoint C ∉ ({x} : Set C) :=
    fun e => ng ((show genericPoint C = x from e).symm ▸ h)
  obtain ⟨x,hx,cx⟩ := nonempty_inter_closedPoints (Z := (V : Set C)) ⟨_,gen⟩ V.isOpen.isLocallyClosed
  have xc := mem_closedPoints_iff.mp cx
  let W : Set C := (V : Set C) \ {x}
  have openW : IsOpen W := V.isOpen.sdiff xc
  have inW : genericPoint C ∈ W := ⟨gen,diff xc⟩
  obtain ⟨y,hy,cy⟩ := nonempty_inter_closedPoints (Z := W) ⟨_,inW⟩ openW.isLocallyClosed
  have yc := mem_closedPoints_iff.mp cy
  obtain ⟨z,hz,cz⟩ := nonempty_inter_closedPoints (Z := W \ {y}) ⟨_,inW,diff yc⟩
    (openW.sdiff yc).isLocallyClosed
  have yx : y ≠ x := hy.2
  have zx : z ≠ x := hz.1.2
  have zy : z ≠ y := hz.2
  refine ⟨![x,y,z],?_,?_⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (yx eq).elim
      | exact (zx eq).elim
      | exact (zy eq).elim
      | exact (yx eq.symm).elim
      | exact (zx eq.symm).elim
      | exact (zy eq.symm).elim
  · intro i
    fin_cases i
    · exact ⟨hx,xc⟩
    · exact ⟨hy.1,yc⟩
    · exact ⟨hz.1.1,mem_closedPoints_iff.mp cz⟩

/-- Pick marks in an isomorphism open. Every closed irreducible curve
inside the base locus through the first marked value has the same support. -/
theorem choose_curve_marks [IsIntegral C] [JacobsonSpace C] [NoetherianSpace X]
    (d : topologicalKrullDim C = 1) (f : C ⟶ X) [IsProper f]
    (dw : topologicalKrullDim (Set.range f) = 1)
    (cb : IsClosed B) (db : topologicalKrullDim B ≤ 1) (inc : Set.range f ⊆ B)
    (O : C.Opens) (good : genericPoint C ∈ O)
    (single : ∀ x ∈ O, ∀ y, f y = f x → y = x) :
    ∃ x : Fin 3 → C, Function.Injective x ∧ (∀ i, IsClosed ({x i} : Set C)) ∧
      (∀ i y, f y = f (x i) → y = x i) ∧ (∀ i, IsolatedOn B (f (x i))) ∧
      ∀ Z : Set X, IsClosed Z → IsIrreducible Z → topologicalKrullDim Z = 1 →
        Z ⊆ B → f (x 0) ∈ Z → Z = Set.range f := by
  have cw := f.isClosedMap.isClosed_range
  have irr : IsIrreducible (Set.range f) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ C).image f f.continuous.continuousOn
  obtain ⟨V,⟨_,⟨y,rfl⟩,yv⟩,only⟩ := only_curve cb db cw irr dw inc
  have gv : genericPoint C ∈ f ⁻¹ᵁ V :=
    (genericPoint_specializes y).mem_open (f ⁻¹ᵁ V).isOpen yv
  obtain ⟨x,inj,mem⟩ := three_closed d (O ⊓ f ⁻¹ᵁ V) ⟨good,gv⟩
  refine ⟨x,inj,fun i => (mem i).2,fun i => single _ (mem i).1.1,?_,?_⟩
  · intro i
    have cx : IsClosed ({f (x i)} : Set X) := by
      simpa only [Set.image_singleton] using f.isClosedMap _ (mem i).2
    exact isolated_on_curve cw irr dw V only _ cx ⟨x i,rfl⟩ (mem i).1.2
  · intro Z cz iz dz sub hit
    apply curve_equal cz dz irr dw.le
    exact (subset_closure_inter_of_isPreirreducible_of_isOpen iz.2 V.isOpen
      ⟨_,hit,(mem 0).1.2⟩).trans
      (closure_minimal (fun _ hz => only ⟨sub hz.1,hz.2⟩) cw)

end FanoThreefolds.PanelE.GenusBound.Movable
