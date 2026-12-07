import FanoThreefolds.PanelEPointMarkedRingAlgebra
import FanoThreefolds.PanelEPointMarkedStalkPower
import FanoThreefolds.PanelEPointMarkedEvaluation

noncomputable section

open AlgebraicGeometry

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

/-- Extend the marked point on an affine chart and test the stalk of any ideal
whose chart sections extend. Both scheme stalks and every power of their maximal ideals occur. -/
theorem exists_marked_point_stalk_powers_of_chart
    {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K]
    {X : Scheme.{u}} {Y : Scheme.{v}} [JacobsonSpace Y]
    (I : X.IdealSheafData) (J : Y.IdealSheafData) (U : X.affineOpens) (V : Y.affineOpens)
    [p : Algebra k Γ(X,U.1)] [q : Algebra K Γ(Y,V.1)]
    (e : CoefficientChange.RingComparison p q) (φ : Γ(X,U.1) →+* Γ(Y,V.1))
    (he : CoefficientChange.ringMap e = φ) (hIJ : (I.ideal U).map φ = J.ideal V)
    (x : X) (hx : x ∈ U.1) (a : Γ(X,U.1) →ₐ[k] k)
    (point : RingHom.ker a = (U.2.primeIdealOf ⟨x,hx⟩).asIdeal) :
    ∃ (y : Y) (hy : y ∈ V.1) (b : Γ(Y,V.1) →ₐ[K] K),
      IsClosed ({y} : Set Y) ∧
      RingHom.ker b = (V.2.primeIdealOf ⟨y,hy⟩).asIdeal ∧
      (∀ f, b (φ f) = algebraMap k K (a f)) ∧
      ∀ n : ℕ, AlgebraicGeometry.IdealSheafData.stalk J y ≤ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ^ n ↔
        AlgebraicGeometry.IdealSheafData.stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n := by
  subst φ
  obtain ⟨b,compat,kernel⟩ := exists_extended_mark e a
  obtain ⟨y,hy,closed,py⟩ := exists_closed_point_of_affine_evaluation V.2 b
  refine ⟨y,hy,b,closed,py.symm,compat,?_⟩
  let P : Ideal Γ(X,U.1) := (U.2.primeIdealOf ⟨x,hx⟩).asIdeal
  let Q : Ideal Γ(Y,V.1) := (V.2.primeIdealOf ⟨y,hy⟩).asIdeal
  have ma : (RingHom.ker a).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective a (fun c => ⟨algebraMap k _ c,a.commutes c⟩)
  have mb : (RingHom.ker b).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective b (fun c => ⟨algebraMap K _ c,b.commutes c⟩)
  have maxP : P.IsMaximal :=
    (congrArg (fun M : Ideal Γ(X,U.1) => M.IsMaximal) point).mp ma
  have maxQ : Q.IsMaximal :=
    (congrArg (fun M : Ideal Γ(Y,V.1) => M.IsMaximal) py.symm).mp mb
  have hp : P.map (CoefficientChange.ringMap e) = Q :=
    (congrArg (fun M : Ideal Γ(X,U.1) => M.map (CoefficientChange.ringMap e)) point.symm).trans
      (kernel.symm.trans py.symm)
  intro n
  have lower := stalk_le_power_iff_chart I U x hx maxP n
  have upper := stalk_le_power_iff_chart J V y hy maxQ n
  have affine : J.ideal V ≤ Q ^ n ↔ I.ideal U ≤ P ^ n :=
    marked_chart_power_iff e (I.ideal U) P (J.ideal V) Q hIJ hp n
  exact upper.trans (affine.trans lower.symm)

end FanoThreefolds.PanelE.PointProjAtlas
