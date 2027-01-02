import RationalCurves.EveryPoint.CurveModel
import RationalCurves.EveryPoint.GenericFamily
import RationalCurves.EveryPoint.Transport

/-! A finite surjective smooth model carrying the single polynomial
with prescribed centre and satisfying the original identities. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000
set_option maxRecDepth 4600

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [Smooth (Cone.overField K X)] [IsIntegral X]
  {V : X.Modules} {i : V ⟶ Tangent.fields (Cone.overField K X)}
  [V.IsCoherent] [Mono i] (d : Cone.Data i) (C : SmoothProjectiveCurve K)
  (f : C.carrier ⟶ X) (n : ℕ) [SmoothOfRelativeDimension n (Cone.overField K X)]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  (c : C.carrier) (hclosed : IsClosed ({c} : Set C.carrier)) (hx : f c ∈ Pfaffian.regular i)
  (D : ℤ)
  (hD : HasCurveModuleDegree (⟨C.carrier,C.carrier ↘ Spec (CommRingCat.of K)⟩ :
    AlgebraicGeometry.Proj.SchemeOver K)
    ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (f c)))) D)
  (hd : 0 < D)

open CurveDegree EveryPoint


include hc hs hclosed hx hD hd in
theorem covering_family (hf : f ≫ overField K X = overField K C.carrier) :
    ∃ (b : ℕ) (A : d.Chart n (rankAtStalk V (f c))) (B : SmoothProjectiveCurve K)
      (g : B.carrier ⟶ C.carrier), IsFinite g ∧ Surjective g ∧
      g ≫ overField K C.carrier = overField K B.carrier ∧
      ∃ h : (g ≫ f) (genericPoint B.carrier) ∈ A.c.base, ∃ Q,
        A.ExtendedSolution (Chart.constantsAt K B.carrier)
          (atGeneric (g ≫ f) A.c.base h) b Q := by
  obtain ⟨b,A,Y,hY,hYdim,g,hfin,hsur,h,L,hL,ι,hι,Q,hQ⟩ :=
    d.generic_family C f n hc hs c hclosed hx D hD hd
  letI := ι.toAlgebra
  haveI : Module.Finite Y.functionField L := hι
  obtain ⟨B,ν,hν,sν,hνg,dν,e,he⟩ := smooth_cover C Y hYdim g L
  let l := ν ≫ g
  have hm : (l ≫ f) (genericPoint B.carrier) ∈ A.c.base := by
    change f (g (ν (genericPoint B.carrier))) ∈ A.c.base
    rw [Scheme.dominantMap_genericPoint]
    exact h
  refine ⟨b,A,B,l,by unfold l; infer_instance,by unfold l; infer_instance,hνg,hm,?_⟩
  let α := ι.comp (atGeneric (g ≫ f) A.c.base h)
  have eq : e.symm.toRingHom.comp α = atGeneric (l ≫ f) A.c.base hm := by
    have e₀ : e.symm.toRingHom.comp ι = (Scheme.dominantFunctionFieldMap ν).hom :=
      RingHom.ext fun a => e.symm_apply_eq.mpr (he a).symm
    unfold α
    rw [← RingHom.comp_assoc,e₀]
    have hm' : (ν ≫ g ≫ f) (genericPoint B.carrier) ∈ A.c.base := hm
    have ha := atGeneric_dominant ν (g ≫ f) A.c.base h hm'
    rw [ha]
    have aux (a b : B.carrier ⟶ X) (e : a = b)
        (ha : a (genericPoint B.carrier) ∈ A.c.base)
        (hb : b (genericPoint B.carrier) ∈ A.c.base) :
        atGeneric a _ ha = atGeneric b _ hb := by subst b; rfl
    exact aux _ _ (Category.assoc ν g f).symm _ _
  have e1 : (l ≫ f) ≫ overField K X = overField K B.carrier := by
    rw [Category.assoc,hf]
    exact hνg
  have t := solution_map A e.symm.toRingHom (α.comp (fieldOn K A.c.base)) α Q hQ
  rw [← RingHom.comp_assoc,eq,atGeneric_field _ e1] at t
  exact ⟨_,t⟩

end
end RationalCurves.Cone.Data
