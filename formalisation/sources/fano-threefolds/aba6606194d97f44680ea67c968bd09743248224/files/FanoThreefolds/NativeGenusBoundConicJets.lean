import FanoThreefolds.NativeGenusBoundMarkJets
import FanoThreefolds.NativeGenusBoundConicScheme
import FanoThreefolds.NativeGenusBoundChartJets

/-! The two transverse dual-number motions for the given threefold and
plane conic. The marked point factors through the scheme cut out by
the projection forms, by evaluation at the origin of the standard conic. -/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic)
open FanoThreefolds.PanelE.PointProjAtlas

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericLine Projection
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem regularRationalJetRank {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (J : Ideal B) [J.IsMaximal] (e : (B ⧸ J) ≃ₐ[k] k)
    (R : Type*) [CommRing R] [IsLocalRing R] [Algebra B R] [IsLocalization.AtPrime R J]
    [Algebra k R] [IsScalarTower k B R] [IsNoetherianRing R] [IsRegularLocalRing R]
    (n : ℕ) (dim : ringKrullDim R = (n : WithBot ℕ∞)) :
    Module.finrank k (B ⧸ J ^ 2) = n + 1 := by
  let ek : k ≃ₐ[k] ResidueField R := e.symm.trans
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal J R).restrictScalars k)
  have res : Module.finrank k (ResidueField R) = 1 := by
    rw [← ek.toLinearEquiv.finrank_eq,Module.finrank_self]
  letI : Module.Finite k (ResidueField R) := Module.Finite.equiv ek.toLinearEquiv
  have cot : Module.finrank k (CotangentSpace R) = n := by
    have mul := Module.finrank_mul_finrank k (ResidueField R) (CotangentSpace R)
    rw [res,one_mul] at mul
    rw [← mul]
    have reg := ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).trans dim
    exact_mod_cast reg
  have e2 := (IsLocalization.AtPrime.equivQuotMaximalIdealPow J R 2).restrictScalars k
  rw [e2.toLinearEquiv.finrank_eq,
    Stacks.LocalRing.MaximalIdealSq.finrank_quotient_maximalIdeal_sq k R,cot,res]

variable {k : Type u} [Field k] {Y T : Scheme.{u}} {m n : ℕ}

set_option maxHeartbeats 450000 in
theorem smooth_mark_rank [IsIntegral Y] (s : Y ⟶ Spec (.of k)) [Smooth s]
    (dim : topologicalKrullDim Y = (m : WithBot ℕ∞)) (V : Y.Opens) (aff : IsAffineOpen V)
    [Algebra k Γ(Y,V)] (z : Γ(Y,V) →ₐ[k] k) :
    Module.finrank k (Γ(Y,V) ⧸ RingHom.ker z ^ 2) = m + 1 := by
  letI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace s
  let K := RingHom.ker z
  letI : K.IsMaximal := RingHom.ker_isMaximal_of_surjective z.toRingHom
    (fun c => ⟨algebraMap k Γ(Y,V) c,z.commutes c⟩)
  let P : PrimeSpectrum Γ(Y,V) := ⟨K,inferInstance⟩
  obtain ⟨u,hu⟩ := aff.isoSpec.hom.surjective P
  have hp : aff.primeIdealOf u = P := hu
  have eq : (aff.primeIdealOf u).asIdeal = RingHom.ker z := congrArg PrimeSpectrum.asIdeal hp
  have closed : IsClosed ({u.1} : Set Y) := by
    rw [← aff.fromSpec_primeIdealOf u,hp]
    change P ∈ aff.fromSpec ⁻¹' closedPoints Y
    rw [aff.fromSpec.isOpenEmbedding.preimage_closedPoints]
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).mpr
      (inferInstanceAs K.IsMaximal)
  have reg := isRegularLocalRing_stalk_of_smooth_over_field s u.1
  let B : Type u := Γ(Y,V)
  let J := (aff.primeIdealOf u).asIdeal
  let R : Type u := Y.presheaf.stalk u.1
  letI : J.IsPrime := (aff.primeIdealOf u).isPrime
  letI : J.IsMaximal := aff.primeIdealOf_isMaximal_of_isClosed u closed
  letI := Y.presheaf.algebra_section_stalk u
  letI : IsLocalization.AtPrime R J := aff.isLocalization_stalk u
  letI : Algebra k R := ((algebraMap B R).comp (algebraMap k B)).toAlgebra
  letI : IsScalarTower k B R := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (Y.presheaf.stalk u.1))
  letI : IsRegularLocalRing R := reg
  have dx : topologicalKrullDimAt Y u.1 = (m : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Y s u.1).symm.trans dim
  have rd : ringKrullDim R = (m : WithBot ℕ∞) :=
    (topologicalKrullDimAt_eq_krullDimOfRing_stalk k Y s u.1 closed).symm.trans dx
  have sur : Function.Surjective z := fun c => ⟨algebraMap k B c,z.commutes c⟩
  let e : (B ⧸ J) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k eq).trans (Ideal.quotientKerAlgEquivOfSurjective sur)
  rw [← eq]
  exact regularRationalJetRank J e R m rd

set_option maxHeartbeats 400000 in
theorem local_directions [IsIntegral Y] [IsIntegral T]
    (s : Y ⟶ Spec (.of k)) [Smooth s] (dy : topologicalKrullDim Y = 3)
    (p : T ⟶ Spec (.of k)) [Smooth p] (dt : topologicalKrullDim T = 1)
    (f : T ⟶ Y) [IsClosedImmersion f] (U : Y.Opens) (aff : IsAffineOpen U)
    [Algebra k Γ(Y,U)] (ρ : Γ(Y,U) →ₐ[k] k) (onC : RingHom.ker (f.app U).hom ≤ RingHom.ker ρ) :
    ∃ (σ : Γ(T,f ⁻¹ᵁ U) →+* k) (a : Fin 2 → Γ(Y,U)) (α : Fin 2 → Γ(Y,U) →ₐ[k] Inf k),
      (∀ u, σ (f.app U u) = ρ u) ∧
      (∀ i, f.app U (a i) = 0) ∧ (∀ i t, (α i t).fst = ρ t) ∧
      ∀ i j, (α i (a j)).snd = if j = i then 1 else 0 := by
  let V := f ⁻¹ᵁ U
  letI : Algebra k Γ(T,V) := ((f.app U).hom.comp (algebraMap k Γ(Y,U))).toAlgebra
  let g : Γ(Y,U) →ₐ[k] Γ(T,V) := { (f.app U).hom with commutes' := fun _ => rfl }
  have sur : Function.Surjective g := f.app_surjective U aff
  let σ := g.liftOfSurjective sur ρ onC
  have square : ∀ u, σ (g u) = ρ u := AlgHom.liftOfSurjective_apply g sur ρ onC
  obtain ⟨a,α,eq⟩ := transverse_directions g sur ρ σ square
    (smooth_mark_rank (m := 3) s dy U aff ρ)
    (smooth_mark_rank (m := 1) p dt V (aff.preimage f) σ)
  exact ⟨σ.toRingHom,a,α,square,eq⟩

private theorem evaluation_at_mark (x y z : Fin (n+1) → k)
    (L : One k n) (zero : equationIdeal 2 1 (restrictForm (planeRows x y z) L) ≤ standard k) :
    aeval x L.val = 0 := by
  let d := dehomCoeff k (0 : Fin 3)
  let φ : MvPolynomial (Fin 3) k →ₐ[k] k :=
    { (eval (0 : Fin 2 → k)).comp d with
      commutes' := by
        intro c
        change eval (0 : Fin 2 → k) (dehomCoeff k (0 : Fin 3) (C c)) = c
        rw [dehomCoeff_eq_aeval,aeval_C,MvPolynomial.algebraMap_eq,eval_C] }
  have e₀ : φ (X 0) = 1 := by
    change eval (0 : Fin 2 → k) (dehomCoeff k (0 : Fin 3) (X 0)) = 1
    rw [dehomCoeff_X_self,map_one]
  have e₁ : φ (X 1) = 0 := by
    have h : d (X 1) = X 0 := dehomCoeff_X_succAbove k (0 : Fin 3) 0
    change eval (0 : Fin 2 → k) (d (X 1)) = 0
    rw [h,eval_X] <;> rfl
  have e₂ : φ (X 2) = 0 := by
    have h : d (X 2) = X 1 := dehomCoeff_X_succAbove k (0 : Fin 3) 1
    change eval (0 : Fin 2 → k) (d (X 2)) = 0
    rw [h,eval_X] <;> rfl
  have values : (fun i => φ (planeRows x y z i).val) = x := by
    funext i
    rw [planeRows_val]
    change φ ((X 0 + X 1) * C (x i) + (X 2 * C (y i) + (-X 1) * C (z i))) = _
    simp only [map_add,map_neg,map_mul,e₀,e₁,e₂,neg_zero,zero_mul,add_zero,one_mul]
    exact φ.commutes (x i)
  have ev : φ (aeval (fun i => (planeRows x y z i).val) L.val) = 0 :=
    Classical.byContradiction fun bad => not_zero_at_origin (restrictForm (planeRows x y z) L) bad zero
  rw [comp_aeval_apply,values] at ev
  exact ev

set_option maxHeartbeats 400000 in
theorem mark_on_conic (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (a : Fin (n+1)) (x y z : Fin (n+1) → k)
    (span : Submodule.span k (Set.range (planeRows x y z)) = ⊤)
    (f : (standard k).subscheme ⟶ Y) [IsClosedImmersion f]
    (fac : f ≫ j = (standard k).subschemeι ≫ embedding (planeRows x y z) span)
    {r : ℕ} (L : Fin r → One k n) (ker : f.ker = hyperplaneSystem j L) :
    letI := chartAlgebra j a
    ∀ ρ : chart j a →ₐ[k] k, (∀ i, ρ (coordRatio j a i) = x i) →
      RingHom.ker (f.app (subschemeChart j a)).hom ≤ RingHom.ker ρ := by
  letI := chartAlgebra j a
  intro ρ acts
  have eq := congrArg (fun I : Y.IdealSheafData => I.ideal (affineChart j a)) ker
  change f.ker.ideal (affineChart j a) = (hyperplaneSystem j L).ideal (affineChart j a) at eq
  rw [Scheme.Hom.ker_apply,hyperplaneSystem_chart] at eq
  refine eq.le.trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  have le : PanelG.RegularCut.equationIdeal (L i) ≤ (f ≫ j).ker := by
    rw [Scheme.Hom.ker_comp,ker]
    apply Scheme.IdealSheafData.le_map_iff_comap_le.mpr
    exact le_iSup (fun t => (PanelG.RegularCut.equationIdeal (L t)).comap j) i
  rw [fac,Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.le_map_iff_comap_le] at le
  change ρ (normalized j a (L i).val) = 0
  rw [← evaluate_ratios,comp_aeval_apply,show (fun i => ρ (coordRatio j a i)) = x from funext acts]
  exact evaluation_at_mark x y z (L i)
    ((equation_comap (planeRows x y z) span (L i)).ge.trans le)

end FanoThreefolds.PanelE.GenusBound.Conic
