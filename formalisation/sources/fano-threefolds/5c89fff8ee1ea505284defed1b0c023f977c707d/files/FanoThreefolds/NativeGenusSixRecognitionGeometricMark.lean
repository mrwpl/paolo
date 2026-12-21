import FanoThreefolds.NativeGenusSixRecognitionChartJets
import FanoThreefolds.NativeGenusSixRecognitionIntrinsic
import FanoThreefolds.NativeGenusSixRecognitionTangentSystem
import FanoThreefolds.NativeGenusSixRecognitionChartOrder

section MarkedPoint

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance markedPointTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}



open Stacks.ProjectiveChart MvPolynomial
open GenusBound.Projection GenusBound.GenericLine

private theorem restrict_reflects_zero {T : Scheme.{u}} {U : T.Opens}
    (h : ⊤ ≤ U) (r : Γ(T,U)) : T.presheaf.map (homOfLE h).op r = 0 ↔ r = 0 := by
  letI : IsIso (homOfLE h) := ⟨⟨homOfLE le_top,Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩
  exact map_eq_zero_iff (T.presheaf.map (homOfLE h).op).hom
    (ConcreteCategory.bijective_of_isIso (T.presheaf.map (homOfLE h).op)).1

private theorem evaluate_zero_iff (p : Spec (.of k) ⟶ Y) (U : Y.Opens) (inside : ⊤ ≤ p ⁻¹ᵁ U) (r : Γ(Y,U)) :
    (p.appLE U ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom r = 0 ↔ p.app U r = 0 := by
  let e := Scheme.ΓSpecIso (.of k)
  exact (map_eq_zero_iff e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1).trans
    (restrict_reflects_zero inside (p.app U r))


set_option maxHeartbeats 800000 in
/-- One principal open supports all further choices of the marked point.
The tangent avoidance statement is over the same ground field. -/
theorem marked_open [IsIntegral Y]
    (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 10)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin 8) [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    ∃ (F : Fin 6 → polyGrading k 7 2) (u : chart j a),
      LinearIndependent k F ∧ (∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker) ∧ u ≠ 0 ∧
      ∀ ρ : chart j a →ₐ[k] k, ρ u ≠ 0 →
        let x := fun t => ρ (PointProjAtlas.coordRatio j a t)
        (∀ b : Fin 8 → k, b a = 0 → (∀ i, aeval b (F i).val = 0) →
          (∀ i, directional x b (F i).val = 0) → b = 0) ∧
        ∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧ p.ker ≠ ⊥ ∧
          (⊤ ≤ p ⁻¹ᵁ subschemeChart j a) ∧ p.ker.ideal (affineChart j a) = RingHom.ker ρ.toRingHom ∧
          ∃ M : (blowUp p.ker).Modules, Stacks.Ample.IsInvertibleModule _ M ∧
            Nonempty (M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
              (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) ∧
            GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) := by
  letI := chartAlgebra j a
  obtain ⟨F,u,ind,each,nz,away⟩ := direction_open.{u,u} (n := 1) s dim v j comp a
  refine ⟨F,u,ind,each,nz,?_⟩
  intro ρ hρ x
  refine ⟨away k ρ hρ,?_⟩
  obtain ⟨p,inside,overSpec,acts⟩ := realize_chart j a ρ
  have overk : p ≫ s = 𝟙 _ := (congrArg (fun f => p ≫ f) comp.1).symm.trans overSpec
  have coord (t) : (p.appLE (subschemeChart j a) ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
      (PointProjAtlas.coordRatio j a t) = x t := DFunLike.congr_fun acts (PointProjAtlas.coordRatio j a t)
  have xa : x a = 1 := (congrArg ρ (normalized_self j a)).trans (map_one _)
  letI closed : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id s p overk
  have ideal : p.ker.ideal (affineChart j a) = RingHom.ker ρ.toRingHom := by
    rw [Scheme.Hom.ker_apply,← acts]
    ext t
    exact (evaluate_zero_iff p _ inside t).symm
  have avoid : ∀ (K : Type u) [Field K] [Algebra k K] (b : Fin 8 → K), b a = 0 →
      (∀ i, aeval b (F i).val = 0) →
      (∀ i, directional (fun t => algebraMap k K (x t)) b (F i).val = 0) → b = 0 := by
    intro K _ _ b pivot eqs tangent
    let τ : chart j a →ₐ[k] K := (Algebra.ofId k K).comp ρ
    have nz' : τ u ≠ 0 := fun h => hρ ((map_eq_zero_iff (algebraMap k K) (algebraMap k K).injective).mp h)
    exact away K τ nz' b pivot eqs tangent
  have nz := point_ker_nonzero p dim
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  letI cart : IsEffectiveCartierDivisor (p.ker.comap f) :=
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  have rep := point_presents a x j p overSpec inside coord
  have eq := polar_base_ideal j p a x xa rep F each avoid f
  exact ⟨p,overk,closed,nz,inside,ideal,hyperplane_residual j (sheafDual (canonicalBundle s))
    comp.2.1.some f (E^2) (fun i => polarForm x (F i)) eq⟩


set_option maxHeartbeats 750000 in
/-- Existence of the generated residual system suffices for the two
multiplicity bounds. No birationality of its map is used. -/
theorem marked_bounds (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 10)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    (M : (blowUp p.ker).Modules) [hM : Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤))) :
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let a := pointLineClass (sheafDual (canonicalBundle s))
    let q := blowUpToBase p.ker ≫ s
    sections q (markedClass p a 1 3) = 0 ∧
    sections q (markedClass p a 1 2) = 4 := by
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨proj,sm,⟨c⟩⟩ := point_anticanonical s dim p M e
  letI := proj
  letI := sm
  have dx := (Section.blowup_dimension s p.ker nz).trans dim
  let q := blowUpToBase p.ker ≫ s
  letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  obtain ⟨_,_,three,two,_,_⟩ := tangent_system s dim v p hp nz dx
    (whiskerRightIso c.symm _ ≪≫ e) (generated_congr c gen)
  exact ⟨three,two⟩

end FanoThreefolds.PanelE.GenusSixRecognition

end MarkedPoint

section PrimeDivision

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Ample (nonvanishingLocus)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist equationIdeal)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v w
namespace FanoThreefolds.PanelE.GenusSixRecognition
open GenusBound GenusBound.Point GenusBound.Products LowGenus
open Stacks.ProjectiveFromSections (nvOpen)
namespace Reading

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance memberDivisionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m : ℕ}

open GenusBound.GenericLine Stacks.ProjectiveChart

set_option maxHeartbeats 850000 in
/-- Primitivity gives division in the actual chart algebra and its
subspace of normalized linear forms. -/
theorem chart_primitive [IsAlgClosed k] [CharZero k] [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (v : AtVolume s dim 10) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7))
    [IsClosedImmersion j] (comp : CompletePolarization s j)
    (a : Fin 8) [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    ∃ L : One k 7 →ₗ[k] chart j a, Function.Injective L ∧
      (∀ x, L x = normalized j a x.val) ∧ Primitive (LinearMap.range L) := by
  obtain ⟨tri,⟨pol⟩,full⟩ := comp
  subst s
  letI := chartAlgebra j a
  let q := j ≫ projToSpecCoeff k 7
  let H := cutTwist j 1
  let B := sheafDual (canonicalBundle q)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  letI aInv : Stacks.Ample.IsInvertibleModule X B := PanelG.threefoldAnticanonicalInvertible q dim
  letI hInv : Stacks.Ample.IsInvertibleModule X H := PanelG.RegularCut.cutTwistInvertible j 1
  obtain ⟨amp,rho,index,_⟩ := v
  have aH : Scheme.Modules.IsAmple X H := Scheme.Modules.isAmple_of_iso pol.symm amp
  have cls : X.picardClass H hInv = X.picardClass B aInv :=
    (X.picardClass_eq_iff _ _ _ _).mpr ⟨pol⟩
  have gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hInv)) := by
    rw [cls]
    exact indexOneAnticanonicalGenerator q dim amp rho index
  obtain ⟨A,P,C,ia,ib,ic,prod,triple,ev⟩ := cubic_values j a
  have prim := GenusTenRecognition.Reading.primitive_values q dim H pol aH gen A P C ib ic prod triple
  let R : One k 7 →ₗ[k] globalSectionsOverField k q H := restrictForms j 1
  have bij : Function.Bijective R :=
    full.comp (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection (A:=k) 7 1)
  refine ⟨A.comp R,ia.comp bij.1,ev,?_⟩
  have eq : LinearMap.range (A.comp R) = LinearMap.range A := by
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨R y,h⟩, fun ⟨y,h⟩ => by
      obtain ⟨z,rfl⟩ := bij.2 y
      exact ⟨z,h⟩⟩
  rw [eq]
  exact prim

end Reading
end FanoThreefolds.PanelE.GenusSixRecognition

end PrimeDivision

section ChartFrame

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

open GenusTenRecognition (subspace_product)
open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance chartFrameTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}


open GenusBound.GenericLine GenusBound.Projection MvPolynomial Stacks.ProjectiveChart
open PanelB.LinearSection (One)

private theorem chart_smooth (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 7))
    [IsClosedImmersion j] [Smooth (j ≫ projToSpecCoeff k 7)] (a : Fin 8) :
    letI := chartAlgebra j a
    Algebra.Smooth k (chart j a) := by
  letI := chartAlgebra j a
  let s := j ≫ projToSpecCoeff k 7
  let γ := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let ψ := (s.appLE ⊤ (subschemeChart j a) le_top).hom
  have hψ : RingHom.Smooth ψ :=
    s.smooth_appLE (isAffineOpen_top _) (isAffineOpen_subschemeChart j a) le_top
  rw [← RingHom.smooth_algebraMap]
  exact RingHom.Smooth.respectsIso.2 ψ γ hψ

private theorem ambient_linear_rank (k : Type u) [Field k] : Module.finrank k (One k 7) = 8 := by
  change Module.finrank k (homogeneousSubmodule (Fin 8) k 1) = _
  rw [finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

private theorem square_bound {R : Type u} [CommRing R] [Algebra k R]
    (w : Fin 8 → R) (L : One k 7 →ₗ[k] R) (acts : ∀ x, L x = aeval w x.val)
    (F : Fin 6 → polyGrading k 7 2) (ind : LinearIndependent k F)
    (van : ∀ i, aeval w (F i).val = 0) :
    Module.finrank k (LinearMap.range L * LinearMap.range L) ≤ 30 := by
  let A := (aeval (R := k) w).toLinearMap.comp (polyGrading k 7 2).subtype
  have sub : LinearMap.range L * LinearMap.range L ≤ LinearMap.range A := by
    apply subspace_product
    intro x y
    exact ⟨⟨x.val*y.val,IsHomogeneous.mul x.property y.property⟩,by
      change aeval w (x.val * y.val) = _
      rw [map_mul,acts,acts]⟩
  have incl : Submodule.span k (Set.range F) ≤ LinearMap.ker A := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact van i
  have low := Submodule.finrank_mono incl
  rw [finrank_span_eq_card ind,Fintype.card_fin] at low
  have dim : Module.finrank k (polyGrading k 7 2) = 36 := by
    change Module.finrank k (homogeneousSubmodule (Fin 8) k 2) = _
    rw [finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have eq := A.finrank_range_add_finrank_ker
  refine (Submodule.finrank_mono sub).trans ?_
  omega

private theorem mark_orders [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [variety : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin 8)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (nz : p.ker ≠ ⊥)
    (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart j a) :
    letI := chartAlgebra j a
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let h := pointLineClass (sheafDual (canonicalBundle s))
    let q := blowUpToBase p.ker ≫ s
    ∀ (L : One k 7 →ₗ[k] chart j a), Function.Injective L →
      (∀ x, L x = normalized j a x.val) → ∀ (ρ : chart j a →ₐ[k] k),
      p.ker.ideal (affineChart j a) = RingHom.ker ρ.toRingHom →
      ∀ r d : ℕ, sections q (markedClass p h 1 r) ≤ (d : ℤ) →
      Module.finrank k (orderSpace (LinearMap.range L) ρ r) ≤ d := by
  letI := chartAlgebra j a
  refine fun L inj acts ρ eq r d bound => ?_
  obtain ⟨A,_,inc,lift,rank⟩ := chart_order s dim j comp a p nz inside r L inj acts
  rw [eq] at lift
  exact order_bound _ ρ r d A inc lift (rank.le.trans bound)

set_option maxHeartbeats 900000 in
/-- A rational mark on the given chart realizes the double-point system
and rules out every common direction of its leading quadrics. -/
theorem marked_chart [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [variety : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (v : AtVolume s dim 10)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin 8) [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    ∃ (L : One k 7 →ₗ[k] chart j a) (ρ : chart j a →ₐ[k] k) (f : Frame ρ),
      Function.Injective L ∧ (∀ x, L x = normalized j a x.val) ∧
      ChartOrders (LinearMap.range L) ρ ∧ FreeQuadrics (f.leading (LinearMap.range L) 2) := by
  letI := chartAlgebra j a
  letI : Algebra.FiniteType k (chart j a) := chart_finite j a
  letI : Smooth (j ≫ projToSpecCoeff k 7) := comp.1.symm ▸ inferInstanceAs (Smooth s)
  letI : Algebra.Smooth k (chart j a) := chart_smooth j a
  obtain ⟨L,inj,acts,prim⟩ := Reading.chart_primitive s dim v j comp a
  obtain ⟨F,u,ind,each,nu,away⟩ := marked_open s dim v j comp a
  obtain ⟨ρ,hρ⟩ := rational_away k u nu
  obtain ⟨tangent,p,hp,cl,nz,inside,ideal,M,inv,⟨e⟩,gen⟩ := away ρ hρ
  letI := cl
  letI := inv
  obtain ⟨three,two⟩ := marked_bounds s dim v p hp nz M e gen
  have jets := GenusBound.Conic.smooth_mark_rank (m := 3) s dim (subschemeChart j a)
    (isAffineOpen_subschemeChart j a) ρ
  have bounds := mark_orders s dim j comp a p nz inside L inj acts ρ ideal
  have vanish (i : Fin 6) : aeval (PointProjAtlas.coordRatio j a) (F i).val = 0 := by
    rw [evaluate_ratios]
    have mem := mem_imagePrime_of_equation j 2 (F i) (each i) (genericPoint Y)
    exact (normalized_zero_iff j a 2 (F i)).mpr mem
  let X₀ : One k 7 := ⟨MvPolynomial.X a,isHomogeneous_X k a⟩
  have one : 1 ∈ LinearMap.range L := ⟨X₀,(acts X₀).trans (normalized_self j a)⟩
  have readEq (x) : L x = aeval (PointProjAtlas.coordRatio j a) x.val :=
    (acts x).trans (evaluate_ratios j a x.val).symm
  have o : ChartOrders (LinearMap.range L) ρ :=
    ⟨(LinearMap.finrank_range_of_inj inj).trans (ambient_linear_rank k),one,
      square_bound (PointProjAtlas.coordRatio j a) L readEq F ind vanish,jets,
      bounds 2 4 two.le,bounds 3 0 three.le,prim⟩
  obtain ⟨f⟩ := exists_frame ρ jets
  exact ⟨L,ρ,f,inj,acts,o,free_of_tangent f L (PointProjAtlas.coordRatio j a) readEq
    o a (normalized_self j a) F vanish tangent⟩

/-- Every pivot of the complete intrinsic embedding has a rational
marked chart with the two primitive division laws and free second jets. -/
theorem intrinsic_marked_chart (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule Y A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple Y A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : Y.picardGroup, Y.picardClass A a = n • B} 1 →
    anticanonicalGenus s = 6 →
    ∃ j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 7),
      IsClosedImmersion j ∧ CompletePolarization s j ∧
      ∀ a : Fin 8,
        letI := chartAlgebra j a
        ∃ (L : One k 7 →ₗ[k] chart j a) (ρ : chart j a →ₐ[k] k) (f : Frame ρ),
          Function.Injective L ∧ (∀ x, L x = normalized j a x.val) ∧
          ChartOrders (LinearMap.range L) ρ ∧ FreeQuadrics (f.leading (LinearMap.range L) 2) := by
  refine fun ample rho index genus => ?_
  obtain ⟨_,_,v,j,cl,comp,_⟩ := intrinsic_system s dim ample rho index genus
  letI := cl
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  refine ⟨j,cl,comp,fun a => ?_⟩
  letI : Nonempty (subschemeChart j a) := ⟨⟨genericPoint Y,chart_contains_generic j a s comp⟩⟩
  exact marked_chart s dim v j comp a

end FanoThreefolds.PanelE.GenusSixRecognition

end ChartFrame
