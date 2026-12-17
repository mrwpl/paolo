import FanoThreefolds.NativeGenusBoundMarkedProducts
import FanoThreefolds.NativeGenusBoundCubicRelations
import FanoThreefolds.NativeGenusBoundCubicRestriction
import FanoThreefolds.NativeGenusBoundNefCut
import FanoThreefolds.NativeGenusBoundConicVolume

/-! The ample branch cannot occur on a point blowup in genus at least ten.
The small branch supplies a conic on the original threefold. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (divisorSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus Flag Products

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance conicExistenceTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y X : Scheme.{u}}

set_option maxHeartbeats 500000 in
private theorem plane_bounds [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (a : X.picardGroup) (prim : ProductIdentity (productMap q (picardRep a)))
    (R : globalSectionsOverField k q (picardRep a) →ₗ[k] PlaneForms k 3)
    (S : globalSectionsOverField k q (picardRep a ⊗ picardRep a) →ₗ[k] MvPolynomial (Fin 3) k)
    (onto : Function.Surjective R)
    (mul : ∀ x y, S (productMap q (picardRep a) x y) = (R x).val * (R y).val) :
    35 ≤ sections q ((2 : ℤ) • a) ∧
      (sections q a = 11 → 40 ≤ sections q ((2 : ℤ) • a)) := by
  let M := picardRep a
  let T := M ⊗ M
  letI iM : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep a
  letI iT : Stacks.Ample.IsInvertibleModule X T :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q M
  letI : T.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q T
  letI := finiteDimensional_globalSectionsOverField k q M
  letI := finiteDimensional_globalSectionsOverField k q T
  have cm : pointLineClass M = a := picardClass_picardRep a
  have ct : pointLineClass T = (2 : ℤ) • a := by
    rw [two_zsmul,← cm]
    exact Stacks.SheafOfModules.picardClass_schemeTensor X M M iM iM
  have first : sections q a = (Module.finrank k (globalSectionsOverField k q M) : ℤ) :=
    (congrArg (sections q) cm.symm).trans (sections_global q M iM)
  have second : sections q ((2 : ℤ) • a) =
      (Module.finrank k (globalSectionsOverField k q T) : ℤ) :=
    (congrArg (sections q) ct.symm).trans (sections_global q T iT)
  rw [first,second]
  constructor
  · have low : 35 ≤ Module.finrank k (globalSectionsOverField k q T) :=
      cubic_product_rank prim R S onto mul
    omega
  · intro h
    have count : Module.finrank k (globalSectionsOverField k q M) = 11 := by omega
    have low : 40 ≤ Module.finrank k (globalSectionsOverField k q T) :=
      eleven_cubic_bound (productMap_comm q M) (productMap_cancel q M) prim
        (product_syzygy q M) R S onto mul count
    omega

set_option maxHeartbeats 650000 in
/-- No point blowup carrying the canonical comparison can remain Fano in
this volume range. -/
theorem no_ample_point (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase p.ker ≫ s) dx
           Scheme.Modules.IsAmple (blowUp p.ker) (sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s))))
    (e : sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s)) ⊗
      divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
        (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (lo : 18 ≤ d) : False := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dy
  let q := blowUpToBase p.ker ≫ s
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : IsIntegral (blowUp p.ker) := vx.toIsVariety.toIsIntegral
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let h := pointLineClass H
  let a := markedClass p h 1 3
  have pair := ample_volume_pair s dy v p hp nz dx amp e lo
  have fourth : 2 * sections q (markedClass p h 1 4) ≤ d - 34 :=
    order_four_bound s dy v p hp nz dx amp e pair
  obtain ⟨first,second⟩ := marked_two_ranks s dy v p hp nz dx amp e 3
    (by rw [show (3+2 : ℕ).choose 3 = 10 by decide]; omega)
  change 2 * sections q a = d + 6 - 2 * ((3+2 : ℕ).choose 3 : ℤ) at first
  change 2 * sections q ((2 : ℤ) • a) = 5*d + 10 - 2 * ((2*3+2 : ℕ).choose 3 : ℤ) at second
  rw [show (3+2 : ℕ).choose 3 = 10 by decide] at first
  rw [show (2*3+2 : ℕ).choose 3 = 56 by decide] at second
  have cost : sections q (markedClass p h 1 4) + 10 ≤ sections q a := by omega
  obtain ⟨R,S,onto,mul⟩ := cubic_restriction s p hp h cost
  have prim : ProductIdentity (productMap q (picardRep a)) := (marked_products s dy v p nz 3).1
  obtain ⟨small,large⟩ := plane_bounds q a prim R S onto mul
  have eleven : sections q a = 11 := by omega
  have big := large eleven
  omega

set_option maxHeartbeats 650000 in
/-- Through a rational point of the original threefold there is an
integral curve of anticanonical degree two. -/
theorem exists_point_conic (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d) (lo : 18 ≤ d) :
    HasPointConic s dy := by
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let n := Module.finrank k (globalSectionsOverField k s H) - 7
  have rank : 2 * (Module.finrank k (globalSectionsOverField k s H) : ℤ) = d + 6 :=
    (sectionRanks s dy v).1
  have large : 5 ≤ n := by unfold n; omega
  have value : d = 2 * (n : ℤ) + 8 := by unfold n; omega
  have vol : AtVolume s dy (2 * (n : ℤ) + 8) := value ▸ v
  obtain ⟨p,hp,cl,nz,proj,sm,dx,⟨e⟩,_,_,m,j,proper,_,_,_,_,_,_,_,_,_,_,_,alt⟩ :=
    exists_point_conic_alternative s dy vol large
  letI := cl
  letI := proj
  letI := sm
  rcases alt with ⟨_,amp⟩ | ⟨_,curve⟩
  · exact (no_ample_point s dy v p hp nz dx amp e lo).elim
  · exact ⟨p,hp,cl,curve⟩

end FanoThreefolds.PanelE.GenusBound.Point
