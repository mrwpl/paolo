import DelPezzo.GeneralPositionOpenProposal
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace DelPezzo.PlaneConfiguration
noncomputable section
variable (k : Type u) [Field k]

def projection : (r : ℕ) → Fin r → (space k r ⟶ plane k)
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases
      (Over.homMk (pullback.fst (plane k).hom (space k n).hom) rfl)
      (fun j => Over.homMk (pullback.snd (plane k).hom (space k n).hom)
        pullback.condition.symm ≫ projection n j) i

theorem pack_projection {T : Over (base k)} (r : ℕ) (q : Fin r → (T ⟶ plane k))
    (i : Fin r) : (pack k r q).left ≫ (projection k r i).left = (q i).left := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
      exact pullback.lift_fst _ _ _
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ (projection k n j).left = _
      rw [pullback.lift_snd_assoc]
      exact ih (fun a => q a.succ) j

set_option backward.isDefEq.respectTransparency false in
theorem pack_projections {T : Over (base k)} (r : ℕ) (f : T ⟶ space k r) :
    pack k r (fun i => f ≫ projection k r i) = f := by
  induction r with
  | zero =>
    apply Over.OverMorphism.ext
    exact (Over.w f).symm.trans (Category.comp_id _)
  | succ n ih =>
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pack_projection k (n+1) (fun i => f ≫ projection k (n+1) i) 0
    · let tailMap : space k (n+1) ⟶ space k n :=
        Over.homMk (pullback.snd _ _) pullback.condition.symm
      have ht := congrArg (fun g : T ⟶ space k n => g.left) (ih (f ≫ tailMap))
      change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd]
      have he (j : Fin n) : f ≫ projection k (n+1) j.succ =
          (f ≫ tailMap) ≫ projection k n j := (Category.assoc f tailMap _).symm
      let fs : Fin n → (T ⟶ plane k) := fun j => f ≫ projection k (n+1) j.succ
      let gs : Fin n → (T ⟶ plane k) := fun j => (f ≫ tailMap) ≫ projection k n j
      have seq : fs = gs := funext he
      change (pack k n fs).left = f.left ≫ pullback.snd (plane k).hom (space k n).hom
      exact (congrArg (fun qs : Fin n → (T ⟶ plane k) => (pack k n qs).left) seq).trans
        (ht.trans (show (f ≫ tailMap).left = f.left ≫ pullback.snd _ _ from rfl))

theorem value_injective [IsAlgClosed k] : Function.Injective (value k) := by
  intro p q h
  letI : IsProjectiveVariety k (projToSpecCoeff k 2) :=
    (polynomialPlane_isSmoothProjectiveIntegralSurface k).1
  exact Over.OverMorphism.ext (ext_of_apply_closedPoint_eq (projToSpecCoeff k 2)
    (Over.w p) (Over.w q) h)

theorem value_isClosed [IsAlgClosed k] (p : Point k) : IsClosed ({value k p} : Set (plane k).left) := by
  letI : IsProjectiveVariety k (projToSpecCoeff k 2) :=
    (polynomialPlane_isSmoothProjectiveIntegralSurface k).1
  exact (pointEquivClosedPoint (projToSpecCoeff k 2) ⟨p.left, Over.w p⟩).2

def pairMap {T : Over (base k)} (a b : T ⟶ plane k) :
    T.left ⟶ pullback (plane k).hom (plane k).hom :=
  pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm)

/-- Equality of two geometric marked positions is the closed diagonal of the plane. -/
def differentOpen {T : Over (base k)} (a b : T ⟶ plane k) : T.left.Opens := by
  letI : IsProjectiveVariety k (projToSpecCoeff k 2) :=
    (polynomialPlane_isSmoothProjectiveIntegralSurface k).1
  let δ := pullback.diagonal (projToSpecCoeff k 2)
  exact (pairMap k a b) ⁻¹ᵁ
    (⟨(Set.range δ.base)ᶜ, δ.isClosedEmbedding.isClosed_range.isOpen_compl⟩ : _)

theorem mem_differentOpen [IsAlgClosed k] {T : Over (base k)} (t : baseOver k ⟶ T)
    (a b : T ⟶ plane k) :
    t.left (IsLocalRing.closedPoint k) ∈ differentOpen k a b ↔
      value k (t ≫ a) ≠ value k (t ≫ b) := by
  let δ := pullback.diagonal (plane k).hom
  let s := IsLocalRing.closedPoint k
  change (¬ (pairMap k a b) (t.left s) ∈ Set.range δ.base) ↔ _
  apply not_congr
  constructor
  · rintro ⟨y, hy⟩
    have h₁ := congrArg (fun z => pullback.fst (plane k).hom (plane k).hom z) hy
    have h₂ := congrArg (fun z => pullback.snd (plane k).hom (plane k).hom z) hy
    change _ = _ at h₁ h₂
    change δ y = (pairMap k a b) (t.left s) at hy
    have hfst : y = a.left (t.left s) := by
      change (𝟙 (plane k).left) y = _
      simpa only [δ, pairMap, ← Scheme.Hom.comp_apply, pullback.diagonal_fst,
        pullback.lift_fst] using h₁
    have hsnd : y = b.left (t.left s) := by
      change (𝟙 (plane k).left) y = _
      simpa only [δ, pairMap, ← Scheme.Hom.comp_apply, pullback.diagonal_snd,
        pullback.lift_snd] using h₂
    exact hfst.symm.trans hsnd
  · intro h
    have he := congrArg (fun v : Point k => v.left) (value_injective k h)
    have hm : (t.left ≫ a.left) ≫ δ = t.left ≫ pairMap k a b := by
      apply pullback.hom_ext
      · simp [δ, pairMap, Category.assoc]
      · simpa [δ, pairMap, Category.assoc] using he
    exact ⟨a.left (t.left s), congrArg (fun g : (base k) ⟶ _ => g s) hm⟩

def distinctOpen (r : ℕ) : (space k r).left.Opens :=
  ⨅ e : { ij : Fin r × Fin r // ij.1 ≠ ij.2 },
    differentOpen k (projection k r e.val.1) (projection k r e.val.2)

theorem mem_distinctOpen [IsAlgClosed k] (r : ℕ) (q : Fin r → Point k) :
    (pack k r q).left (IsLocalRing.closedPoint k) ∈ distinctOpen k r ↔
      Function.Injective (fun i => value k (q i)) := by
  classical
  change _ ∈ (⨅ _, _) ↔ _
  rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  have eqn (i : Fin r) : pack k r q ≫ projection k r i = q i :=
    Over.OverMorphism.ext (pack_projection k r q i)
  have test (e : {ij : Fin r × Fin r // ij.1 ≠ ij.2}) :
      (pack k r q).left (IsLocalRing.closedPoint k) ∈
        differentOpen k (projection k r e.val.1) (projection k r e.val.2) ↔
        value k (q e.val.1) ≠ value k (q e.val.2) := by
    rw [mem_differentOpen, eqn, eqn]
  constructor
  · intro h i j hij
    by_contra ne
    exact (test ⟨(i,j), ne⟩).1 (h ⟨(i,j), ne⟩) hij
  · intro h e
    exact (test e).2 (fun he => e.property (h he))

end
end DelPezzo.PlaneConfiguration
