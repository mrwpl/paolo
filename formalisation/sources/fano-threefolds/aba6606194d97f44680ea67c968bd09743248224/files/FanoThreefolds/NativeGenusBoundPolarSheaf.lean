import FanoThreefolds.NativeGenusBoundPointIdeal
import FanoThreefolds.NativeGenusBoundPolarIdeal
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas
open Stacks.Divisors (IsEffectiveCartierDivisor)

universe u
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
open Projection
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {n : ℕ} {J : Type} {Y Z : Scheme.{u}}

private theorem local_equation (P : polyGrading k n 1) (z : Fin (n+1)) :
    (PanelG.RegularCut.equationIdeal P).ideal
      ⟨Proj.basicOpen (polyGrading k n) (X z),isAffineOpen_basicOpen_X (R := k) z⟩ =
      Ideal.span {sectionsChartEquiv k z (dehomCoeff k z P.val)} := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (PanelG.RegularCut.equationIdeal P), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k P _ (Scheme.IdealSheafData.ker_subschemeι _) z

variable (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))

def hyperplaneSystem (P : J → polyGrading k n 1) : Y.IdealSheafData :=
  ⨆ i, (PanelG.RegularCut.equationIdeal (P i)).comap j

theorem hyperplaneSystem_chart [IsClosedImmersion j] (P : J → polyGrading k n 1)
    (z : Fin (n+1)) :
    (hyperplaneSystem j P).ideal (affineChart j z) =
      Ideal.span (Set.range fun i => normalized j z (P i).val) := by
  let U : (AlgebraicGeometry.Proj (polyGrading k n)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k n) (X z),isAffineOpen_basicOpen_X (R := k) z⟩
  rw [hyperplaneSystem,Scheme.IdealSheafData.ideal_iSup,iSup_apply,Ideal.span_range_eq_iSup]
  apply iSup_congr
  intro i
  rw [Stacks.IdealSheaf.ideal_comap_appLE _ j U (affineChart j z) le_rfl]
  have h : (PanelG.RegularCut.equationIdeal (P i)).ideal U =
      Ideal.span {sectionsChartEquiv k z (dehomCoeff k z (P i).val)} := local_equation _ z
  rw [h,Ideal.map_span,Set.image_singleton]
  change Ideal.span (Singleton.singleton ((j.appLE U.1 (j ⁻¹ᵁ U.1) le_rfl).hom
    (sectionsChartEquiv k z (dehomCoeff k z (P i).val)))) = _
  rw [j.appLE_eq_app] <;> rfl

/-- A regular local equation can be chosen in a prescribed open,
keeping the chart affine. -/
theorem principal_neighborhood [IsIntegral Z] (D : Z.IdealSheafData)
    [eff : IsEffectiveCartierDivisor D] (W : Z.Opens) (w : Z) (hw : w ∈ W) :
    ∃ V : Z.affineOpens, w ∈ V.1 ∧ V.1 ≤ W ∧
      ∃ u : Γ(Z,V.1), u ≠ 0 ∧ D.ideal V = Ideal.span {u} := by
  obtain ⟨U,hU,hwU,t,reg,gen⟩ :=
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D eff w
  have hw' : w ∈ U ⊓ W := ⟨hwU,hw⟩
  obtain ⟨-,⟨V,hV,rfl⟩,hwV,le⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open hw' (U ⊓ W).isOpen
  have hVU : (⟨V,hV⟩ : Z.affineOpens) ≤ ⟨U,hU⟩ := fun _ hx => (le hx).1
  letI : Nonempty V := ⟨⟨w,hwV⟩⟩
  letI : Nonempty U := ⟨⟨w,hwU⟩⟩
  let i := homOfLE (show V ≤ U from hVU)
  refine ⟨⟨V,hV⟩,hwV,fun _ hx => (le hx).2,(Z.presheaf.map i.op).hom t,?_,?_⟩
  · intro zero
    have ht : t = 0 := map_injective_of_isIntegral Z i
      (zero.trans (map_zero (Z.presheaf.map i.op).hom).symm)
    exact nonZeroDivisors.ne_zero reg.mem_nonZeroDivisors ht
  · rw [← D.map_ideal hVU,gen,Ideal.map_span,Set.image_singleton]
    rfl

section Polar
variable [IsClosedImmersion j] (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p]
    (a : Fin (n+1)) (x : Fin (n+1) → k) (xa : x a = 1)
    (rep : presents k ((p ≫ j) (genericPoint (Spec (.of k)))) x)
    (F : J → polyGrading k n 2) (each : ∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker)
    (avoid : ∀ (K : Type u) [Field K] [Algebra k K] (b : Fin (n+1) → K),
      b a = 0 → (∀ i, aeval b (F i).val = 0) →
      (∀ i, directional (fun t => algebraMap k K (x t)) b (F i).val = 0) → b = 0)
    (f : Z ⟶ Y)

include xa rep each avoid

set_option maxHeartbeats 550000 in
private theorem polar_base_at_chart [IsIntegral Y] [IsIntegral Z] (z : Fin (n+1))
    (V : Z.affineOpens) [Nonempty V.1] (inside : V.1 ≤ f ⁻¹ᵁ subschemeChart j z)
    (u : Γ(Z,V.1)) (nz : u ≠ 0) (gen : (p.ker.comap f).ideal V = Ideal.span {u}) :
    ((hyperplaneSystem j (fun i => polarForm x (F i))).comap f).ideal V =
      ((p.ker.comap f)^2).ideal V := by
  let U := affineChart j z
  letI := chartAlgebra j z
  let g := (f.appLE U.1 V.1 inside).hom
  letI : Algebra k Γ(Z,V.1) := (g.comp (algebraMap k (chart j z))).toAlgebra
  let ρ : chart j z →ₐ[k] Γ(Z,V.1) := { g with commutes' := fun _ => rfl }
  let y (i) := ρ (coordRatio j z i)
  have yz : y z = 1 := (congrArg ρ (normalized_self j z)).trans (map_one _)
  have evaluate (G : MvPolynomial (Fin (n+1)) k) :
      g (normalized j z G) = aeval y G :=
    (congrArg ρ (evaluate_ratios j z G).symm).trans (comp_aeval_apply _ ρ _)
  have hit (i) : aeval x (F i).val = 0 :=
    (rep 2 (F i)).mpr (LowGenus.mem_imagePrime_of_equation j 2 (F i) (each i)
      (p (genericPoint (Spec (.of k)))))
  have onX (i) : aeval y (F i).val = 0 := by
    obtain ⟨w⟩ := ‹Nonempty V.1›
    letI : Nonempty (subschemeChart j z) := ⟨⟨f w.val,inside w.property⟩⟩
    have van : normalized j z (F i).val = 0 := (QuadricNet.equationIdeal_le_iff_chart j z (F i)).mp
      (each i)
    exact (evaluate _).symm.trans ((congrArg g van).trans (map_zero _))
  have point : Ideal.span (Set.range (fun i => y i - y a * algebraMap k Γ(Z,V.1) (x i))) =
      Ideal.span {u} := by
    rw [← gen,Stacks.IdealSheaf.ideal_comap_appLE p.ker f U V inside]
    have center := point_ideal a x j p xa rep z
    change p.ker.ideal U = _ at center
    rw [center,Ideal.map_span,← Set.range_comp']
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext i
    let t := algebraMap k (chart j z) (x i)
    exact ((map_sub g (coordRatio j z i) (coordRatio j z a * t)).trans
      (congrArg (g (coordRatio j z i) - ·) (map_mul g (coordRatio j z a) t))).symm
  have result := polar_span_square a x F avoid xa hit y z yz onX u nz point
  rw [Scheme.IdealSheafData.ideal_pow,Pi.pow_apply,gen,← result,
    Stacks.IdealSheaf.ideal_comap_appLE _ f U V inside]
  have system := hyperplaneSystem_chart j (fun i => polarForm x (F i)) z
  change (hyperplaneSystem j (fun i => polarForm x (F i))).ideal U = _ at system
  rw [system,Ideal.map_span,← Set.range_comp']
  exact congrArg Ideal.span (congrArg Set.range (funext fun i => evaluate (polarForm x (F i)).val))

/-- The scheme base ideal of the polar system after principalizing
the marked point is precisely the doubled exceptional ideal. -/
theorem polar_base_ideal [IsIntegral Y] [IsIntegral Z] [IsEffectiveCartierDivisor (p.ker.comap f)] :
    (hyperplaneSystem j (fun i => polarForm x (F i))).comap f = (p.ker.comap f)^2 := by
  classical
  have local_eq (w : Z) : ∃ V : Z.affineOpens, w ∈ V.1 ∧
      ((hyperplaneSystem j (fun i => polarForm x (F i))).comap f).ideal V =
        ((p.ker.comap f)^2).ideal V := by
    have cov : f w ∈ ⨆ z, subschemeChart j z := by rw [iSup_subschemeChart_eq_top]; trivial
    obtain ⟨z,hz⟩ := Opens.mem_iSup.mp cov
    obtain ⟨V,hw,inside,u,nz,gen⟩ := principal_neighborhood (p.ker.comap f)
      (f ⁻¹ᵁ subschemeChart j z) w hz
    letI : Nonempty V.1 := ⟨⟨w,hw⟩⟩
    exact ⟨V,hw,polar_base_at_chart j p a x xa rep F each avoid f z V inside u nz gen⟩
  choose V hV eq using local_eq
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top V
    (eq_top_iff.mpr fun w _ => Opens.mem_iSup.mpr ⟨w,hV w⟩) eq

end Polar
end
end FanoThreefolds.PanelE.GenusBound.GenericLine
