import RationalCurves.JetAlgebra.ConeTupleProjectivization
import RationalCurves.JetAlgebra.ProjectiveScalarMinors

/-! Two actual cone vectors over the same affine base point and with
the same second projection have vanishing scalar minors. The actual
pulled-back tuple, its projectivization and its frame are compared. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {K : Type u} [Field K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] {N δ : ℕ}
  {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)

theorem cone_vector_minors_of_second_eq {R : Type u} [CommRing R]
    {U : X.Opens} (hU : IsAffineOpen U) {a : Γ(Cone.M e,U)} (ha : IsFrame (Cone.M e) U a)
    (α : Γ(X,U) →+* R) (x y : Fin (N+1) → R)
    (v w : AffinePoint.space R ⟶ Cone.punctured E)
    (hv : v ≫ Cone.embed E = (Cone.vector (Cone.M e) hU a α x).left)
    (hw : w ≫ Cone.embed E = (Cone.vector (Cone.M e) hU a α y).left)
    (he : v ≫ Cone.π₂ E = w ≫ Cone.π₂ E) (i j : Fin (N+1)) :
    x i * y j = x j * y i := by
  let g := AffinePoint.point hU α
  letI : (AffinePoint.space R).Over (Spec (CommRingCat.of K)) := ⟨g ≫ Cone.overField K X⟩
  have hvg : v ≫ Cone.parameter E = g := by
    rw [Cone.parameter_left,← Cone.embed_over E,← Category.assoc,hv,Cone.vector_over]
  have hwg : w ≫ Cone.parameter E = g := by
    rw [Cone.parameter_left,← Cone.embed_over E,← Category.assoc,hw,Cone.vector_over]
  obtain ⟨hP,hPv⟩ := cone_tuple_pullback_projectivizes E v
    (by change v ≫ Cone.parameter E ≫ Cone.overField K X = g ≫ Cone.overField K X
        rw [← Category.assoc,hvg])
  obtain ⟨hQ,hQw⟩ := cone_tuple_pullback_projectivizes E w
    (by change w ≫ Cone.parameter E ≫ Cone.overField K X = g ≫ Cone.overField K X
        rw [← Category.assoc,hwg])
  have hmV : conePullbackTotalMap E g v hvg = Cone.vector (Cone.M e) hU a α x :=
    Over.OverMorphism.ext hv
  have hmW : conePullbackTotalMap E g w hwg = Cone.vector (Cone.M e) hU a α y :=
    Over.OverMorphism.ext hw
  have hcoordV (l : Fin (N+1)) :
      (conePullbackLineIso E g v hvg).hom.app ⊤ (sectionPullbackAlong v (Cone.tupleSection E l)) =
        Cone.toGlobal (x l) • pullbackSectionsOn g (Cone.M e) U ⊤ (AffinePoint.lands hU α) a := by
    rw [conePullbackLineIso_coordinate,hmV,Cone.vector_entry]
  have hcoordW (l : Fin (N+1)) :
      (conePullbackLineIso E g w hwg).hom.app ⊤ (sectionPullbackAlong w (Cone.tupleSection E l)) =
        Cone.toGlobal (y l) • pullbackSectionsOn g (Cone.M e) U ⊤ (AffinePoint.lands hU α) a := by
    rw [conePullbackLineIso_coordinate,hmW,Cone.vector_entry]
  have hproj : projectivizationMorphism (k := K) ((Scheme.Modules.pullback v).obj (Cone.fibreLine E))
      (fun l => sectionPullbackAlong v (Cone.tupleSection E l)) hP =
      projectivizationMorphism (k := K) ((Scheme.Modules.pullback w).obj (Cone.fibreLine E))
        (fun l => sectionPullbackAlong w (Cone.tupleSection E l)) hQ := by
    rw [← hPv,← hQw,← Category.assoc,← Category.assoc,he]
  have hm := scalar_minors_of_projectivization_eq _ _ ((Scheme.Modules.pullback g).obj (Cone.M e))
    (Cone.frame_on (Cone.M e) (AffinePoint.lands hU α) ha)
    (fun l => sectionPullbackAlong v (Cone.tupleSection E l))
    (fun l => sectionPullbackAlong w (Cone.tupleSection E l)) hP hQ
    (conePullbackLineIso E g v hvg).hom (conePullbackLineIso E g w hwg).hom
    (Cone.toGlobal ∘ x) (Cone.toGlobal ∘ y) hcoordV hcoordW hproj i j
  apply Cone.toGlobal_inj
  rw [map_mul,map_mul]
  exact hm

end
end RationalCurves.JetAlgebra
