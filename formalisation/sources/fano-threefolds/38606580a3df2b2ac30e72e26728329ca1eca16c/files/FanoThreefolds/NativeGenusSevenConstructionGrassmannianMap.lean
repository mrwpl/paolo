import FanoThreefolds.NativeGenusSevenConstructionOrthogonalOverlap
import FanoThreefolds.NativeGenusSevenConstructionAffineCharts
import FanoThreefolds.PanelEPointProjAtlasTransitions

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open Stacks.ProjectiveChart FanoThreefolds.PanelE.PointProjAtlas
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem graph_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : Fin 5 → Bool) (a : Fin 10 → R) :
    (graph m a).map φ = graph m (φ ∘ a) := by
  funext i j
  rcases partition m j with h | h
  · calc
      _ = φ (graph m a i (chosen m (pair j))) := congrArg (fun q => φ (graph m a i q)) h
      _ = graph m (φ ∘ a) i (chosen m (pair j)) := by
        simp only [graph_chosen]; split <;> simp
      _ = _ := congrArg (graph m (φ ∘ a) i) h.symm
  · calc
      _ = φ (graph m a i (other m (pair j))) := congrArg (fun q => φ (graph m a i q)) h
      _ = graph m (φ ∘ a) i (other m (pair j)) := by
        rw [graph_other,graph_other]
        generalize pair j = r
        fin_cases i <;> fin_cases r <;> simp [PanelB.Plucker.entries]
      _ = _ := congrArg (graph m (φ ∘ a) i) h.symm

private theorem chart_comp {V T : Scheme.{u}} (v : V ⟶ T) (m : Fin 5 → Bool)
    (a : Fin 10 → Γ(T,⊤)) : v ≫ graphChart m a = graphChart m (v.appTop.hom ∘ a) := by
  apply familyMatrix_injective m
  have coords : AffineSpace.toSpecMvPolyIntEquiv _ (v ≫ graphChart m a) =
      v.appTop.hom ∘ AffineSpace.toSpecMvPolyIntEquiv _ (graphChart m a) :=
    funext (AffineSpace.toSpecMvPolyIntEquiv_comp _ v (graphChart m a))
  have t : familyMatrix m (v ≫ graphChart m a) = (familyMatrix m (graphChart m a)).map v.appTop.hom := by
    unfold familyMatrix
    rw [coords]
    exact Grassmannian.chartMatrix_map (k := 5) (n := 10) (pivot m) v.appTop.hom
      (AffineSpace.toSpecMvPolyIntEquiv _ (graphChart m a))
  rw [t,graphChart_matrix,graphChart_matrix,graph_map]

variable {k : Type u} [Field k]
private abbrev G (k : Type u) [Field k] := (spinorIdeal k).subscheme
private abbrev emb (k : Type u) [Field k] := (spinorIdeal k).subschemeι
private abbrev U (k : Type u) [Field k] := subschemeChart (emb k)
private abbrev S (k : Type u) [Field k] := emb k ≫ projToSpecCoeff k 15

private def coefficients {T : Scheme.{u}} (g : T ⟶ G k) (j : Fin 16)
    (h : ⊤ ≤ g ⁻¹ᵁ U k j) : Fin 10 → Γ(T,⊤) :=
  (g.appLE (U k j) ⊤ h).hom ∘ parameters j (schemeCoordinates k j)

private theorem coefficients_graph {T : Scheme.{u}} (g : T ⟶ G k) (j : Fin 16)
    (h : ⊤ ≤ g ⁻¹ᵁ U k j) :
    chartVector j (coefficients g j h) = (g.appLE (U k j) ⊤ h).hom ∘ coordRatio (emb k) j := by
  let b := (g.appLE (U k j) ⊤ h).hom
  exact (chartVector_map b j (parameters j (schemeCoordinates k j))).symm.trans
    (congrArg (b ∘ ·) (chartVector_recover j (schemeCoordinates k j)
      (schemeCoordinates_pivot k j) (schemeCoordinates_valid k j)))

private def mapsToGr {T : Scheme.{u}} (g : T ⟶ G k) (j : Fin 16) (h : ⊤ ≤ g ⁻¹ᵁ U k j) :
    T ⟶ Grassmannian.schemeOver 5 10 (Spec (.of k)) :=
  intoGrassmannianOver (g ≫ S k) (evenMask j) (graphChart _ (coefficients g j h))

private theorem mapsToGr_comp {V T : Scheme.{u}} (v : V ⟶ T) (g : T ⟶ G k) (j : Fin 16)
    (h : ⊤ ≤ g ⁻¹ᵁ U k j) (h' : ⊤ ≤ (v ≫ g) ⁻¹ᵁ U k j) :
    v ≫ mapsToGr g j h = mapsToGr (v ≫ g) j h' := by
  have scal : v.appTop.hom ∘ coefficients g j h = coefficients (v ≫ g) j h' := by
    have top : ⊤ ≤ v ⁻¹ᵁ (⊤ : T.Opens) := by simp
    have onTop : v.appLE ⊤ ⊤ top = v.appTop := v.appLE_eq_app (U := ⊤)
    have comp : g.appLE (U k j) ⊤ h ≫ v.appTop = (v ≫ g).appLE (U k j) ⊤ h' :=
      (congrArg (g.appLE (U k j) ⊤ h ≫ ·) onTop.symm).trans
        (Scheme.Hom.appLE_comp_appLE v g (U k j) ⊤ ⊤ h top)
    funext i
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom comp) (parameters j (schemeCoordinates k j) i)
  apply pullback.hom_ext
  · simp [mapsToGr, intoGrassmannianOver, Category.assoc]
  · simp only [mapsToGr, intoGrassmannianOver, Category.assoc, pullback.lift_snd]
    rw [← Category.assoc,chart_comp,scal]

private theorem mapsToGr_agree {T : Scheme.{u}} {g g' : T ⟶ G k} (eqn : g = g') (j l : Fin 16)
    (hj : ⊤ ≤ g ⁻¹ᵁ U k j) (hl : ⊤ ≤ g' ⁻¹ᵁ U k l) :
    mapsToGr g j hj = mapsToGr g' l hl := by
  subst g'
  let W := intersectChart (emb k) j l
  have hW : ⊤ ≤ g ⁻¹ᵁ W := fun x hx => ⟨hj hx,hl hx⟩
  let φ := (g.appLE W ⊤ hW).hom
  let a := leftRes (emb k) j l
  let b := rightRes (emb k) j l
  let c := Units.map φ.toMonoidHom (ratio_isUnit (emb k) j l).unit
  have left (x : Γ(G k,U k j)) : φ (a x) = (g.appLE (U k j) ⊤ hj).hom x :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (g.map_appLE hW (homOfLE inf_le_left).op)) x
  have right (x : Γ(G k,U k l)) : φ (b x) = (g.appLE (U k l) ⊤ hl).hom x :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (g.map_appLE hW (homOfLE inf_le_right).op)) x
  apply charts_agree_over _ j l _ _ c
  rw [coefficients_graph,coefficients_graph]
  funext i
  have h := congrArg φ (ratio_transition (emb k) j l i)
  change (g.appLE (U k j) ⊤ hj).hom (coordRatio (emb k) j i) =
      φ (a (coordRatio (emb k) j l)) * (g.appLE (U k l) ⊤ hl).hom (coordRatio (emb k) l i)
  have transported :
      (g.appLE (U k l) ⊤ hl).hom (coordRatio (emb k) l i) *
        (g.appLE (U k j) ⊤ hj).hom (coordRatio (emb k) j l) =
        (g.appLE (U k j) ⊤ hj).hom (coordRatio (emb k) j i) := by
    change φ (b (coordRatio (emb k) l i) * a (coordRatio (emb k) j l)) =
      φ (a (coordRatio (emb k) j i)) at h
    simpa only [map_mul,left,right] using h
  rw [left]
  exact transported.symm.trans (mul_comm _ _)

private abbrev pieces (k : Type u) [Field k] :=
  (G k).openCoverOfIsOpenCover (U k) (iSup_subschemeChart_eq_top (emb k))

/-- The morphism from the literal half-spin equations to the native Grassmannian
over the original field, glued from the actual split-isotropic normalized charts. -/
def spinorToGrassmannian (k : Type u) [Field k] :
    (spinorIdeal k).subscheme ⟶ Grassmannian.schemeOver 5 10 (Spec (.of k)) :=
  (pieces k).glueMorphisms (fun j => mapsToGr (U k j).ι j (U k j).ι_preimage_self.ge) fun j l => by
    let v := pullback.fst (U k j).ι (U k l).ι
    let w := pullback.snd (U k j).ι (U k l).ι
    have hj : ⊤ ≤ (v ≫ (U k j).ι) ⁻¹ᵁ U k j := fun x _ => (v x).property
    have hl : ⊤ ≤ (w ≫ (U k l).ι) ⁻¹ᵁ U k l := fun x _ => (w x).property
    exact (mapsToGr_comp v _ j _ hj).trans
      ((mapsToGr_agree pullback.condition j l hj hl).trans (mapsToGr_comp w _ l _ hl).symm)

theorem spinorToGrassmannian_over (k : Type u) [Field k] :
    spinorToGrassmannian k ≫ (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom =
      (spinorIdeal k).subschemeι ≫ projToSpecCoeff k 15 := by
  apply (pieces k).hom_ext
  intro j
  have h : (U k j).ι ≫ spinorToGrassmannian k = mapsToGr (U k j).ι j _ :=
    (pieces k).ι_glueMorphisms _ _ j
  let b := (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom
  change (U k j).ι ≫ spinorToGrassmannian k ≫ b = (U k j).ι ≫ S k
  have base : mapsToGr (U k j).ι j (U k j).ι_preimage_self.ge ≫ b = (U k j).ι ≫ S k :=
    intoGrassmannianOver_base ((U k j).ι ≫ S k) (evenMask j)
      (graphChart (evenMask j) (coefficients (U k j).ι j (U k j).ι_preimage_self.ge))
  exact (Category.assoc (U k j).ι (spinorToGrassmannian k) b).symm.trans
    ((congrArg (· ≫ b) h).trans base)

/-- The glued morphism evaluates on an arbitrary family landing in one of the
sixteen affine opens as its actual normalized rank-five quotient. -/
theorem spinorToGrassmannian_on_chart {T : Scheme.{u}} (g : T ⟶ (spinorIdeal k).subscheme)
    (j : Fin 16) (h : ⊤ ≤ g ⁻¹ᵁ subschemeChart (spinorIdeal k).subschemeι j) :
    g ≫ spinorToGrassmannian k = intoGrassmannianOver (g ≫ (spinorIdeal k).subschemeι ≫ projToSpecCoeff k 15)
      (evenMask j) (graphChart (evenMask j)
        ((g.appLE _ ⊤ h).hom ∘ parameters j (schemeCoordinates k j))) := by
  have inside : Set.range g ⊆ Set.range (U k j).ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨g y,h (show y ∈ (⊤ : T.Opens) from trivial)⟩,rfl⟩
  let v := IsOpenImmersion.lift (U k j).ι g inside
  have hv : v ≫ (U k j).ι = g := IsOpenImmersion.lift_fac _ _ _
  have hj : ⊤ ≤ (v ≫ (U k j).ι) ⁻¹ᵁ U k j := fun x _ => (v x).property
  have glued : (U k j).ι ≫ spinorToGrassmannian k = mapsToGr (U k j).ι j _ :=
    (pieces k).ι_glueMorphisms _ _ j
  calc
    _ = v ≫ (U k j).ι ≫ spinorToGrassmannian k := by rw [←Category.assoc,hv]
    _ = v ≫ mapsToGr (U k j).ι j _ := congrArg (v ≫ ·) glued
    _ = mapsToGr (v ≫ (U k j).ι) j hj := mapsToGr_comp v _ j _ hj
    _ = mapsToGr g j h := mapsToGr_agree hv j j hj h

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
