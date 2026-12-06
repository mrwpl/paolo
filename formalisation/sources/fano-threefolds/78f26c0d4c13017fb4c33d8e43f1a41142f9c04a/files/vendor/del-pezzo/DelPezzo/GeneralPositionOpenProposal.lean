import DelPezzo.BlowupCriterionProposal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace DelPezzo.PlaneConfiguration

noncomputable section

variable (k : Type u) [Field k]

abbrev base := Spec (CommRingCat.of k)
abbrev plane : Over (base k) := Over.mk (projToSpecCoeff k 2)
abbrev baseOver : Over (base k) := Over.mk (𝟙 (base k))

/-- The empty product is Spec k. Each successor is the scheme fibre product
of the polynomial projective plane and the preceding configuration over Spec k. -/
noncomputable def space : ℕ → Over (base k)
  | 0 => baseOver k
  | n + 1 => Over.mk (pullback.fst (plane k).hom (space n).hom ≫ (plane k).hom)

/-- A tuple of morphisms over k induces a morphism into the iterated pullback.
The test scheme may have arbitrary residue fields. -/
noncomputable def pack {T : Over (base k)} :
    (r : ℕ) → (Fin r → (T ⟶ plane k)) → (T ⟶ space k r)
  | 0, _ => Over.homMk T.hom (Category.comp_id _)
  | n + 1, q =>
    let t := pack n (fun i => q i.succ)
    let h := (Over.w (q 0)).trans (Over.w t).symm
    Over.homMk (pullback.lift (q 0).left t.left h) (by
      change pullback.lift _ _ h ≫ pullback.fst _ _ ≫ _ = _
      rw [pullback.lift_fst_assoc]
      exact Over.w (q 0))

abbrev Point := baseOver k ⟶ plane k

/-- The underlying plane point of a k-valued point over Spec k. -/
def value (p : Point k) : (plane k).left := p.left (IsLocalRing.closedPoint k)

noncomputable def markedSet {r : ℕ} (q : Fin r → Point k) : Finset (plane k).left := by
  classical
  exact Finset.univ.image (fun i => value k (q i))

/-- On a distinct tuple the reduced marked set contains exactly r points. -/
theorem card_markedSet {r : ℕ} (q : Fin r → Point k)
    (h : Function.Injective (fun i => value k (q i))) : (markedSet k q).card = r := by
  classical
  simp [markedSet, Finset.card_image_of_injective _ h]

theorem mem_markedSet {r : ℕ} (q : Fin r → Point k) (p : (plane k).left) :
    p ∈ markedSet k q ↔ ∃ i, value k (q i) = p := by
  classical
  simp [markedSet]

end

end DelPezzo.PlaneConfiguration

namespace DelPezzo

/-- Book Proposition 2.18. The Zariski open belongs to the actual product scheme,
and an ordered k-point of the open is explicitly required for every r, including zero. -/
def GeneralPositionOpenStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (r : ℕ), r ≤ 8 →
    ∃ U : (PlaneConfiguration.space k r).left.Opens,
      (U : Set (PlaneConfiguration.space k r).left).Nonempty ∧
      (∀ q : Fin r → PlaneConfiguration.Point k,
        (PlaneConfiguration.pack k r q).left (IsLocalRing.closedPoint k) ∈ U ↔
          Function.Injective (fun i => PlaneConfiguration.value k (q i)) ∧
          PlaneGeneralPosition k (PlaneConfiguration.markedSet k q)) ∧
      ∃ q : Fin r → PlaneConfiguration.Point k,
        (PlaneConfiguration.pack k r q).left (IsLocalRing.closedPoint k) ∈ U

end DelPezzo
