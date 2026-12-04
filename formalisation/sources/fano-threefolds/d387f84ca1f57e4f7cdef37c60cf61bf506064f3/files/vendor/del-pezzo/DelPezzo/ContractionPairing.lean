import DelPezzo.ContractionIntersections

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- Transport the native invertibility predicate along an actual sheaf isomorphism. -/
theorem invertible_of_iso {X : Scheme.{u}} {L M : X.Modules}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (e : L ≅ M) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M := by
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry
      X.presheaf X.ringCatSheaf.2 L).2 inferInstance
  exact (Stacks.SheafOfModules.isInvertible_of_iso
    X.presheaf X.ringCatSheaf.2 e).toAlgebraicGeometry

section Pairing

variable {k : Type u} [Field k] {X : Scheme.{u}}
variable (sX : X ⟶ Spec (.of k)) [IsProper sX] (hd : topologicalKrullDim X ≤ 2)

theorem surfacePair_congr_right (L : X.Modules) {M M' : X.Modules}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M'] (e : M ≅ M') :
    surfacePair sX hd L M = surfacePair sX hd L M' := by
  rw [surfacePair_comm sX hd L M, surfacePair_comm sX hd L M']
  exact surfacePair_congr_left sX hd L e

theorem surfacePair_unit_left (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    surfacePair sX hd (SheafOfModules.unit X.ringCatSheaf) N = 0 := by
  letI := invertible_pair N N
  letI invPower : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 (![N, N] 0) 0) := by
    change SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (SheafOfModules.unit X.ringCatSheaf)
    infer_instance
  letI invUpdate : ∀ j : Fin 2, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Function.update ![N, N] 0
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 (![N, N] 0) 0) j) := by
    intro j
    exact AlgebraicGeometry.isInvertible_update ![N, N] 0 _ j
  letI := invertible_pair (SheafOfModules.unit X.ringCatSheaf) N
  have h := AlgebraicGeometry.intersectionNumber_update_zeroPower k sX (𝟙 X) 2 hd ![N, N] 0
  unfold surfacePair
  refine (AlgebraicGeometry.intersectionNumber_congr_family k sX (𝟙 X) 2 hd ?_).trans h
  funext j
  fin_cases j
  · change SheafOfModules.unit X.ringCatSheaf =
      Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 N 0
    exact (Stacks.SheafOfModules.Invertible.tensorPower_zero X.presheaf X.ringCatSheaf.2 N).symm
  · rfl

variable [CompactSpace X] [IsLocallyNoetherian X] [IsNormal X]

theorem surfacePair_divisor_add {D D' : Divisor X}
    (hD : D.IsCartier) (hD' : D'.IsCartier) (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    letI := hD.isInvertibleModule_divisorialSheaf
    letI := hD'.isInvertibleModule_divisorialSheaf
    letI := (hD.add hD').isInvertibleModule_divisorialSheaf
    surfacePair sX hd (D + D').divisorialSheaf N =
      surfacePair sX hd D.divisorialSheaf N + surfacePair sX hd D'.divisorialSheaf N := by
  letI := hD.isInvertibleModule_divisorialSheaf
  letI := hD'.isInvertibleModule_divisorialSheaf
  letI := (hD.add hD').isInvertibleModule_divisorialSheaf
  letI := invertible_pair (D + D').divisorialSheaf N
  letI := invertible_pair D.divisorialSheaf N
  letI := invertible_pair D'.divisorialSheaf N
  unfold surfacePair
  exact AlgebraicGeometry.intersectionNumber_tensor k sX (𝟙 X) 2 hd 0 _ _ _
    (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | rfl)
    (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | rfl)
    (hD.divisorialSheafTensorIso hD').symm

theorem surfacePair_zeroDivisor_left (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    letI := (Divisor.isCartier_zero (X := X)).isInvertibleModule_divisorialSheaf
    surfacePair sX hd (0 : Divisor X).divisorialSheaf N = 0 := by
  letI := (Divisor.isCartier_zero (X := X)).isInvertibleModule_divisorialSheaf
  exact (surfacePair_congr_left sX hd N Divisor.divisorialSheafZeroIso).trans
    (surfacePair_unit_left sX hd N)

theorem surfacePair_divisor_neg_left {D : Divisor X} (hD : D.IsCartier) (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    letI := hD.isInvertibleModule_divisorialSheaf
    letI := hD.neg.isInvertibleModule_divisorialSheaf
    surfacePair sX hd (-D).divisorialSheaf N = -surfacePair sX hd D.divisorialSheaf N := by
  letI := hD.isInvertibleModule_divisorialSheaf
  letI := hD.neg.isInvertibleModule_divisorialSheaf
  have h := surfacePair_divisor_add sX hd hD hD.neg N
  simp only [add_neg_cancel] at h
  rw [surfacePair_zeroDivisor_left] at h
  omega

theorem surfacePair_divisor_neg_square {D : Divisor X} (hD : D.IsCartier) :
    letI := hD.isInvertibleModule_divisorialSheaf
    letI := hD.neg.isInvertibleModule_divisorialSheaf
    surfacePair sX hd (-D).divisorialSheaf (-D).divisorialSheaf =
      surfacePair sX hd D.divisorialSheaf D.divisorialSheaf := by
  letI := hD.isInvertibleModule_divisorialSheaf
  letI := hD.neg.isInvertibleModule_divisorialSheaf
  rw [surfacePair_divisor_neg_left sX hd hD, surfacePair_comm sX hd D.divisorialSheaf,
    surfacePair_divisor_neg_left sX hd hD, neg_neg]

/-- Cut the native two-factor intersection down to the actual prime curve.
The curve is integral; no smoothness assumption is made on it. -/
theorem surfacePair_prime_eq_degree (hsm : IsSmoothScheme sX)
    (P : MMP.Mori.PrimeDivisor X) (C : ProperCurve sX) (hC : C.point = P.genericPoint)
    (hP : MMP.Mori.Divisor.IsCartier (Finsupp.single P 1 : Divisor X)) (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    letI := hP.isInvertibleModule_divisorialSheaf
    surfacePair sX hd (Divisor.divisorialSheaf (Finsupp.single P 1 : Divisor X)) N = C.degree k N := by
  letI := hP.isInvertibleModule_divisorialSheaf
  letI := MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme hsm P
  obtain ⟨e⟩ := MMP.Threefold.Resolution.nonempty_divisorialSheaf_single_iso_invertibleSheaf'
    P inferInstance hP
  let I := Divisor.divisorialSheaf (Finsupp.single P 1 : Divisor X)
  letI := invertible_pair I N
  have hL : (Scheme.Modules.pullback (𝟙 X)).obj (![I, N] 0) ≅
      (Stacks.Divisors.invertibleSheaf P.idealSheaf : X.Modules) :=
    (Scheme.Modules.pullbackId X).app I ≪≫ e
  unfold surfacePair
  rw [AlgebraicGeometry.intersectionNumber_eq_of_isEffectiveCartierDivisor' k sX (𝟙 X) 1
    hd ![I, N] P.idealSheaf hL]
  rw [ProperCurve.degree, degreeOn,
    ← AlgebraicGeometry.intersectionNumber_one_eq_invertibleCurveDegree k sX C.ι C.dim_le N]
  rw [AlgebraicGeometry.intersectionNumber_congr_family k sX _ 1 _
    (show (fun t : Fin 1 => ![I, N] t.succ) = fun _ => N from
      funext fun t => by fin_cases t; rfl)]
  have hJ : Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({C.point} : Set X)) =
      P.idealSheaf := by rw [hC, vanishingIdeal_closure_genericPoint_eq_idealSheaf]
  have transport (J J' : X.IdealSheafData)
      (hJd : topologicalKrullDim J.subscheme ≤ 1) (hJd' : topologicalKrullDim J'.subscheme ≤ 1)
      (heq : J = J') :
      AlgebraicGeometry.intersectionNumber k sX J.subschemeι 1 hJd (fun _ => N) =
        AlgebraicGeometry.intersectionNumber k sX J'.subschemeι 1 hJd' (fun _ => N) := by
    subst J'
    rfl
  simpa only [Category.comp_id] using (transport _ _ _ C.dim_le hJ.symm)

end Pairing

end DelPezzo
