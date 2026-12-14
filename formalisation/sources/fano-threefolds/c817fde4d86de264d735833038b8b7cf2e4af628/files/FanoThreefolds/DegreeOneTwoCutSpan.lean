/- UNCOMPILED supplementary candidate. Existing uncompiled all-degree spanning across two cuts; uses the frozen verified restriction interface.
Original source: accepted project checkpoint (see release manifest).
Original SHA-256: f8da001e1b18f719126e01328b48fa984ee777ecefc2ab25dd0e978fd0ea4e31
Only imports/namespaces adapted; mathematical proof body unchanged. -/
import FanoThreefolds.DegreeOneSectionRingSpanning

/-!
UNCOMPILED. This imports the previous staged generic spanning draft by its local
module name; the coordinator must choose production filenames before checking.
It iterates the previous lemma without copying or altering that preserved file.
-/

open scoped BigOperators

namespace FanoThreefolds.DegreeOneResume

open FanoThreefolds.DegreeOnePreparation

noncomputable section

variable {k A B C : Type*} [Field k] [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜]
  {ℬ : ℕ → Submodule k B} [GradedAlgebra ℬ]
  {𝒞 : ℕ → Submodule k C} [GradedAlgebra 𝒞]

/-- The full original graded ring is spanned by powers of the two actual
Cartier sections times lifts of a homogeneous spanning family on the curve.
This is an all-degree statement, not a Hilbert-count substitute. -/
theorem span_across_two_cuts {ι : Type*}
    (H : GradedRestriction 𝒜 ℬ) (K : GradedRestriction ℬ 𝒞)
    (r₁ : A) (hr₁ : r₁ ∈ 𝒜 1) (restriction : H.φ r₁ = K.r)
    (deg : ι → ℕ) (v : ι → A) (hv : ∀ i, v i ∈ 𝒜 (deg i))
    (curve : ∀ n, 𝒞 n = Submodule.span k
      {c : C | ∃ i, deg i = n ∧ c = K.φ (H.φ (v i))}) (n : ℕ) :
    𝒜 n = Submodule.span k
      (liftedNormalSet (fun p : ℕ × ι => p.1 + deg p.2) H.r
        (fun p : ℕ × ι => r₁ ^ p.1 * v p.2) n) := by
  let deg' : ℕ × ι → ℕ := fun p => p.1 + deg p.2
  let w : ℕ × ι → A := fun p => r₁ ^ p.1 * v p.2
  have hw (p : ℕ × ι) : w p ∈ 𝒜 (deg' p) := by
    simpa [w,deg',nsmul_eq_mul] using
      SetLike.mul_mem_graded (SetLike.pow_mem_graded p.1 hr₁) (hv p.2)
  have member (i : ι) : H.φ (v i) ∈ ℬ (deg i) := H.graded _ _ (hv i)
  have middle (m : ℕ) := K.span_lifted_normal deg (fun i => H.φ (v i)) member curve m
  have middle' (m : ℕ) : ℬ m = Submodule.span k
      {b : B | ∃ p : ℕ × ι, deg' p = m ∧ b = H.φ (w p)} := by
    rw [middle m]
    congr 1
    ext b
    constructor
    · rintro ⟨i,q,hd,rfl⟩
      exact ⟨(q,i),hd,by simp [w,restriction]⟩
    · rintro ⟨⟨q,i⟩,hd,rfl⟩
      exact ⟨i,q,hd,by simp [w,restriction]⟩
  exact H.span_lifted_normal deg' w hw middle' n

end
end FanoThreefolds.DegreeOneResume
