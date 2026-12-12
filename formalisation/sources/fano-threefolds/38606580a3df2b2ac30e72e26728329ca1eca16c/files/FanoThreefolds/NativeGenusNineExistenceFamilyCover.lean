import FanoThreefolds.NativeGenusNineExistenceFibres
import FanoThreefolds.NativeGenusNineConstructionAffineCover
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceChart

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveCohomology (projModelMap polyGradedMap irrelevant_le_map_polyGradedMap)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
open Transversal (chartIndex)
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

private theorem scalar_preimage {R S : Type u} [CommRing R] [CommRing S]
    (h : R →+* S) (t : Fin 14) :
    projModelMap 13 h ⁻¹ᵁ Proj.basicOpen (polyGrading R 13) (X t) =
      Proj.basicOpen (polyGrading S 13) (X t) :=
  (Proj.map_preimage_basicOpen (polyGradedMap (Fin 14) h)
    (irrelevant_le_map_polyGradedMap (Fin 14) h) (X t)).trans
    (congrArg (Proj.basicOpen (polyGrading S 13)) (MvPolynomial.map_X h t))

private def groundChange (k : Type u) [Field k] :
    AlgebraicGeometry.Proj (polyGrading (Coeff k) 13) ⟶ AlgebraicGeometry.Proj (polyGrading k 13) :=
  projModelMap 13 (C : k →+* Coeff k)

private theorem ambient_pull (k : Type u) [Field k] :
    (lagrangianIdeal k).comap (groundChange k) = ringAmbient (Coeff k) :=
  (congrArg (fun I : (AlgebraicGeometry.Proj (polyGrading k 13)).IdealSheafData => I.comap (groundChange k))
    (ringAmbient_field k).symm).trans (ringAmbient_comap (C : k →+* Coeff k))

private theorem ambient_le_family (k : Type u) [Field k] :
    ringAmbient (Coeff k) ≤ familyIdeal k := le_sup_left

private theorem incidence (k : Type u) [Field k] :
    lagrangianIdeal k ≤ (familyIdeal k).map (groundChange k) :=
  Scheme.IdealSheafData.le_map_iff_comap_le.mpr ((ambient_pull k).le.trans (ambient_le_family k))

private def familyToLagrangian (k : Type u) [Field k] :
    (familyIdeal k).subscheme ⟶ (lagrangianIdeal k).subscheme :=
  Scheme.IdealSheafData.subschemeMap (familyIdeal k) (lagrangianIdeal k) (groundChange k) (incidence k)

private theorem familyToLagrangian_fac (k : Type u) [Field k] :
    familyToLagrangian k ≫ (lagrangianIdeal k).subschemeι =
      (familyIdeal k).subschemeι ≫ groundChange k :=
  Scheme.IdealSheafData.subschemeMap_subschemeι (familyIdeal k) (lagrangianIdeal k)
    (groundChange k) (incidence k)

private theorem preimages_in_square {T Z P Q : Scheme.{u}}
    (a : T ⟶ Z) (i : Z ⟶ Q) (j : T ⟶ P) (f : P ⟶ Q) (fac : a ≫ i = j ≫ f)
    (U : Q.Opens) (V : P.Opens) (changeOpen : f ⁻¹ᵁ U = V) :
    a ⁻¹ᵁ i ⁻¹ᵁ U = j ⁻¹ᵁ V :=
  (Scheme.Hom.comp_preimage a i U).symm.trans
    ((congrArg (fun m : T ⟶ Q => m ⁻¹ᵁ U) fac).trans
      ((Scheme.Hom.comp_preimage j f U).trans (congrArg (fun W : P.Opens => j ⁻¹ᵁ W) changeOpen)))

private theorem familyToLagrangian_preimage (k : Type u) [Field k] (m : Fin 3 → Bool) :
    familyToLagrangian k ⁻¹ᵁ Transversal.openChart k m =
      subschemeChart (familyIdeal k).subschemeι (chartIndex m) :=
  preimages_in_square (familyToLagrangian k) (lagrangianIdeal k).subschemeι (familyIdeal k).subschemeι
    (groundChange k) (familyToLagrangian_fac k)
    (Proj.basicOpen (polyGrading k 13) (X (chartIndex m)))
    (Proj.basicOpen (polyGrading (Coeff k) 13) (X (chartIndex m)))
    (scalar_preimage (C : k →+* Coeff k) (chartIndex m))

private theorem cover_from_preimages {T Z : Scheme.{u}} {ι : Type*} (a : T ⟶ Z)
    (U : ι → Z.Opens) (V : ι → T.Opens) (hu : iSup U = ⊤)
    (hv : ∀ i, a ⁻¹ᵁ U i = V i) : iSup V = ⊤ :=
  (iSup_congr (fun i => (hv i).symm)).trans (a.iSup_preimage_eq_top hu)

theorem relativeChart_cover (k : Type u) [Field k] :
    (⨆ m : Fin 3 → Bool, subschemeChart (familyIdeal k).subschemeι (chartIndex m)) = ⊤ :=
  cover_from_preimages (familyToLagrangian k) (Transversal.openChart k)
    (fun m => subschemeChart (familyIdeal k).subschemeι (chartIndex m))
    (Transversal.iSup_transversal_eq_top k) (familyToLagrangian_preimage k)

end
end FanoThreefolds.PanelE.GenusNine.Existence
