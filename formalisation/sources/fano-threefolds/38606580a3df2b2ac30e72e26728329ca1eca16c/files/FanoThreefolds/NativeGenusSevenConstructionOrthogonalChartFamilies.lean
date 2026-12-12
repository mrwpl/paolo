import FanoThreefolds.NativeGenusSevenConstructionOrthogonalGraphs

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
noncomputable section

/-- Subsets labelling the even half-spin chart, in the scalar/lexicographic/signed
complementary ordering of the ten polynomial equations. -/
def evenMask : Fin 16 → Fin 5 → Bool :=
  ![![false,false,false,false,false],
    ![true,true,false,false,false],
    ![true,false,true,false,false],
    ![true,false,false,true,false],
    ![true,false,false,false,true],
    ![false,true,true,false,false],
    ![false,true,false,true,false],
    ![false,true,false,false,true],
    ![false,false,true,true,false],
    ![false,false,true,false,true],
    ![false,false,false,true,true],
    ![false,true,true,true,true],
    ![true,false,true,true,true],
    ![true,true,false,true,true],
    ![true,true,true,false,true],
    ![true,true,true,true,false]]

theorem evenMask_even (j : Fin 16) : Even ((Finset.univ.filter (fun i => evenMask j i = true)).card) := by
  fin_cases j <;> decide

theorem evenMask_exhausts (m : Fin 5 → Bool)
    (h : Even ((Finset.univ.filter (fun i => m i = true)).card)) : ∃ j, evenMask j = m := by
  have all : ∀ w : Fin 5 → Bool, Even ((Finset.univ.filter (fun i => w i = true)).card) →
      ∃ j, evenMask j = w := by decide
  exact all m h

abbrev QuotientChart (m : Fin 5 → Bool) : Scheme.{u} :=
  Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} (k := 5) (n := 10) (pivot m)) (ULift.{u} ℤ)))

def familyMatrix {T : Scheme.{u}} (m : Fin 5 → Bool) (p : T ⟶ QuotientChart m) :
    Matrix (Fin 5) (Fin 10) Γ(T,⊤) :=
  Grassmannian.chartMatrix (k := 5) (n := 10) (pivot m) (AffineSpace.toSpecMvPolyIntEquiv _ p)

def graphChart {T : Scheme.{u}} (m : Fin 5 → Bool) (a : Fin 10 → Γ(T,⊤)) :
    T ⟶ QuotientChart m :=
  (AffineSpace.toSpecMvPolyIntEquiv _).symm (fun c : Grassmannian.ChartIndex.{u} (k := 5) (n := 10)
    (pivot m) => graph m a c.down.2 c.down.1.val)

theorem graphChart_matrix {T : Scheme.{u}} (m : Fin 5 → Bool) (a : Fin 10 → Γ(T,⊤)) :
    familyMatrix m (graphChart m a) = graph m a := by
  classical
  unfold familyMatrix graphChart
  rw [Equiv.apply_symm_apply]
  funext i j
  by_cases h : j ∈ Set.range (pivot m)
  · obtain ⟨b,rfl⟩ := h
    exact (Grassmannian.chartMatrix_apply_self (k := 5) (n := 10) (pivot m) _ i b).trans
      (graph_chosen m a i b).symm
  · exact Grassmannian.chartMatrix_apply_of_notMem (k := 5) (n := 10) (pivot m) _ i h

theorem familyMatrix_injective {T : Scheme.{u}} (m : Fin 5 → Bool) : Function.Injective
    (familyMatrix (T := T) m) := by
  intro p q h
  apply (AffineSpace.toSpecMvPolyIntEquiv _).injective
  funext c
  rcases c with ⟨⟨⟨b,hb⟩,i⟩⟩
  exact (Grassmannian.chartMatrix_apply_of_notMem (k := 5) (n := 10) (pivot m)
    (AffineSpace.toSpecMvPolyIntEquiv _ p) i hb).symm.trans
      ((congrFun (congrFun h i) b).trans (Grassmannian.chartMatrix_apply_of_notMem
        (k := 5) (n := 10) (pivot m) (AffineSpace.toSpecMvPolyIntEquiv _ q) i hb))

theorem graphChart_injective {T : Scheme.{u}} (m : Fin 5 → Bool) :
    Function.Injective (graphChart (T := T) m) := by
  intro a b h
  have eq : graph m a = graph m b := (graphChart_matrix m a).symm.trans
    ((congrArg (familyMatrix m) h).trans (graphChart_matrix m b))
  have blocks : PanelB.Plucker.entries a = PanelB.Plucker.entries b := by
    funext i j
    exact (graph_other m a i j).symm.trans
      ((congrFun (congrFun eq i) (other m j)).trans (graph_other m b i j))
  exact (upper_entries a).symm.trans ((congrArg upper blocks).trans (upper_entries b))

/-- An isomorphism on families in the actual quotient Grassmannian chart. Its right-hand
side imposes precisely vanishing of the split quadratic form on the five-dimensional
row space of the universal quotient matrix. -/
def isotropicChartEquiv (T : Scheme.{u}) (m : Fin 5 → Bool) :
    (Fin 10 → Γ(T,⊤)) ≃ {q : T ⟶ QuotientChart m // TotallyIsotropic (familyMatrix m q)} where
  toFun a := ⟨graphChart m a, by rw [graphChart_matrix]; exact graph_isotropic m a⟩
  invFun q := upper (fun i j => familyMatrix m q.val i (other m j))
  left_inv a := by
    change upper (fun i j => familyMatrix m (graphChart m a) i (other m j)) = a
    rw [graphChart_matrix]
    simpa only [graph_other] using upper_entries a
  right_inv q := by
    apply Subtype.ext
    apply familyMatrix_injective m
    rw [graphChart_matrix]
    exact recover m (familyMatrix m q.val)
      (Grassmannian.chartMatrix_apply_self (k := 5) (n := 10) (pivot m)
        (AffineSpace.toSpecMvPolyIntEquiv _ q.val)) q.property

/-- The ten-Cartan-quadric chart is the maximal-isotropic chart on all test schemes.
The actual schemes over the field are retained by the over-base morphism below. -/
def spinorChartFamilies (T : Scheme.{u}) (j : Fin 16) :
    {z : Fin 16 → Γ(T,⊤) // z j = 1 ∧ cartanValue z = 0} ≃
      {q : T ⟶ QuotientChart (evenMask j) // TotallyIsotropic (familyMatrix (evenMask j) q)} :=
  Equiv.trans
    { toFun := fun z => alternatingPart (frame j z.val)
      invFun := fun a => ⟨chartVector j a, chartVector_pivot j a, chartVector_valid j a⟩
      left_inv := fun z => Subtype.ext (chartVector_recover j z.val z.property.1 z.property.2)
      right_inv := fun a => by
        change alternatingPart (frame j ((frame j).symm (graphVector a))) = a
        rw [Equiv.apply_symm_apply]
        exact alternatingPart_vector _ _ _ }
    (isotropicChartEquiv T (evenMask j))

def intoGrassmannianOver {k : Type u} [Field k] {T : Scheme.{u}} (s : T ⟶ Spec (.of k))
    (m : Fin 5 → Bool) (q : T ⟶ QuotientChart m) :
    T ⟶ Grassmannian.schemeOver 5 10 (Spec (.of k)) :=
  pullback.lift s (q ≫ Grassmannian.chart 5 10 (pivot m)) (terminal.hom_ext _ _)

theorem intoGrassmannianOver_base {k : Type u} [Field k] {T : Scheme.{u}} (s : T ⟶ Spec (.of k))
    (m : Fin 5 → Bool) (q : T ⟶ QuotientChart m) :
    intoGrassmannianOver s m q ≫ (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom = s :=
  pullback.lift_fst _ _ _

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
