import FanoThreefolds.PanelEPointMarkedCoordinates
import FanoThreefolds.PanelEPointSmallProjectiveEquations
import FanoThreefolds.PanelEPointProjAtlasCoefficients

open CategoryTheory AlgebraicGeometry Stacks.ProjectiveChart
open Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.IdealOfClosedSubscheme (idealOfClosedSubscheme)

noncomputable section
namespace FanoThreefolds.PanelE
universe u

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Simultaneously descend the full homogeneous ideal and a supplied closed
point's actual dehomogenized coordinates. The displayed isomorphism over the
projective space uses the extension of those same equations. -/
theorem pointBase_exists_small_marked_presentation {K : Type u} [Field K] [IsAlgClosed K]
    [CharZero K] {X : Scheme.{u}} {n : ℕ} (j : X ⟶ Proj (polyGrading K n))
    [IsClosedImmersion j] (x : X) (closed : IsClosed ({x} : Set X)) :
    ∃ (i : Fin (n+1)) (hx : x ∈ subschemeChart j i),
      let U := subschemeChart j i
      let P := chartPresentation j i
      letI : Algebra K Γ(X,U) := (P.comp MvPolynomial.C).toAlgebra
      ∃ (e : Γ(X,U) →ₐ[K] K) (E : Type) (_ : Field E) (_ : IsAlgClosed E)
        (_ : CharZero E) (_ : Countable E) (incl : E →+* K) (_ : E →+* ℂ)
        (m : ℕ) (d : Fin m → ℕ) (F : ∀ l, polyGrading E n (d l)) (a : Fin n → E),
        let G := PointProjAtlas.extendForms d F incl
        let I := PointProjAtlas.equationsIdeal d G
        RingHom.ker e = ((isAffineOpen_subschemeChart j i).primeIdealOf ⟨x,hx⟩).asIdeal ∧
        (∀ p, e (P p) = MvPolynomial.aeval (incl ∘ a) p) ∧
        I.toIdeal = idealOfClosedSubscheme (polyGrading K n) j ∧
        ∃ h : X ≅ Proj (quotientGrading I), h.hom ≫ PointProjAtlas.quotientInclusion I = j := by
  classical
  obtain ⟨i,hi,e,v,point,evaluates⟩ := pointBase_closedPoint_standardCoordinates j x closed
  obtain ⟨_,_,E,kE,charE,closedE,countE,incl,c,m,d,F₀,a,hom,ideal,coords⟩ :=
    pointBase_smallProjectiveEquations j (Fin.cons (1 : K) v)
  let F : ∀ l, polyGrading E n (d l) := fun l => ⟨F₀ l,hom l⟩
  let G := PointProjAtlas.extendForms d F incl
  let I := PointProjAtlas.equationsIdeal d G
  have eqn : I.toIdeal = idealOfClosedSubscheme (polyGrading K n) j := ideal.symm
  have marked : incl ∘ (fun l : Fin n => a l.succ) = v := by
    funext l
    simpa only [Function.comp_apply, Fin.cons_succ] using coords l.succ
  obtain ⟨h,fac⟩ := PointProjAtlas.exists_overAmbientIso j I eqn
  exact ⟨i,hi,e,E,kE,closedE,charE,countE,incl,c,m,d,F,(fun l => a l.succ),
    point,(by rw [marked]; exact evaluates),eqn,h,fac⟩

end FanoThreefolds.PanelE
