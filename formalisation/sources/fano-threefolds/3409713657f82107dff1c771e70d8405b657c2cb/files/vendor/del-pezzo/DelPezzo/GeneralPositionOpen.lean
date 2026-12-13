import DelPezzo.GeneralPositionOpenLocus
import DelPezzo.GeneralPositionOpenWitness
import DelPezzo.GeneralPositionOpenResidueRank

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u
namespace DelPezzo.PlaneConfiguration
noncomputable section
variable (k : Type u) [Field k] {r : ℕ}

/-- On each product chart take the full-rank value and first-jet loci, glue
them by open image and remove the diagonals over the coefficient field. -/
def goodOpen (r : ℕ) : (space k r).left.Opens :=
  distinctOpen k r ⊓ ⨆ c : Fin r → Fin 3, (patch k c).ι ''ᵁ patchGood k c

private theorem lift_field_point {Y : Scheme.{u}} (U : Y.Opens) (p : base k ⟶ Y)
    (hp : p (IsLocalRing.closedPoint k) ∈ U) : ∃ t : base k ⟶ U.toScheme, t ≫ U.ι = p := by
  have h : Set.range p.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨z,rfl⟩
    have hz : p z ∈ U := (Subsingleton.elim (IsLocalRing.closedPoint k) z) ▸ hp
    exact ⟨⟨_,hz⟩,rfl⟩
  exact ⟨IsOpenImmersion.lift U.ι p h, IsOpenImmersion.lift_fac _ _ _⟩

private theorem mem_patchImage (c : Fin r → Fin 3) (q : Fin r → Point k)
    (hq : (pack k r q).left (IsLocalRing.closedPoint k) ∈ patch k c) :
    (pack k r q).left (IsLocalRing.closedPoint k) ∈ (patch k c).ι ''ᵁ patchGood k c ↔
      indexedConditions k q := by
  obtain ⟨t, ht⟩ := lift_field_point k (patch k c) (pack k r q).left hq
  have he : (patch k c).ι (t (IsLocalRing.closedPoint k)) =
      (pack k r q).left (IsLocalRing.closedPoint k) :=
    congrArg (fun g : base k ⟶ _ => g (IsLocalRing.closedPoint k)) ht
  rw [← he, Scheme.Hom.apply_mem_image_iff]
  exact mem_patchGood k c q t ht ((mem_patch_iff k c q).1 hq)

theorem mem_goodOpen [IsAlgClosed k] (q : Fin r → Point k) :
    (pack k r q).left (IsLocalRing.closedPoint k) ∈ goodOpen k r ↔
      Function.Injective (fun i => value k (q i)) ∧ PlaneGeneralPosition k (markedSet k q) := by
  change (_ ∈ distinctOpen k r ∧ _ ∈ ⨆ c : Fin r → Fin 3,
    (patch k c).ι ''ᵁ patchGood k c) ↔ _
  rw [mem_distinctOpen, Opens.mem_iSup]
  refine and_congr_right fun inj => ?_
  rw [generalPosition_iff_indexed k q inj]
  constructor
  · rintro ⟨c, hc⟩
    exact (mem_patchImage k c q (((patch k c).ι_image_le (patchGood k c)) hc)).1 hc
  · intro h
    obtain ⟨c, hc⟩ := exists_mem_patch k q
    exact ⟨c, (mem_patchImage k c q hc).2 h⟩

end
end DelPezzo.PlaneConfiguration

namespace DelPezzo
open PlaneConfiguration

/-- Book Proposition 2.18 over the original algebraically closed field. -/
theorem generalPositionOpenStatement_proved : GeneralPositionOpenStatement.{u} := by
  intro k _ _ _ r hr
  obtain ⟨q, hq⟩ := exists_good_tuple k r hr
  have h := (mem_goodOpen k q).2 hq
  exact ⟨goodOpen k r, ⟨_, h⟩, mem_goodOpen k, q, h⟩

end DelPezzo
