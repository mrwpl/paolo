import FanoThreefolds.NativeGenusBoundScrollRanks
import FanoThreefolds.NativeGenusBoundJetRanks

/-! Repeated conic conditions. Vanishing in adjacent ambient twists makes
the scroll count exact, with no vanishing hypothesis on the surface. -/

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open MMP.Mori (IsNef)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag Point

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem pass_to_quotient (q : X ⟶ Spec (.of k)) [IsProper q]
    {S : ShortComplex X.Modules} (ses : S.ShortExact)
    (mid : Subsingleton (cohomologyOverField k q S.X₂ 1))
    (left : Subsingleton (cohomologyOverField k q S.X₁ 2)) :
    Subsingleton (cohomologyOverField k q S.X₃ 1) := by
  obtain ⟨_,_,_,tail,_⟩ := exists_cohomologyOverField_longExactSequence k q ses
  have onto : Function.Surjective (cohomologyOverFieldMap k q S.g 1).hom :=
    fun y => (tail 1 y).mp (left.elim _ _)
  refine ⟨fun x y => ?_⟩
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  exact congrArg (cohomologyOverFieldMap k q S.g 1).hom (mid.elim a b)

private theorem h1_class (q : X ⟶ Spec (.of k)) (N : X.Modules)
    (inv : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N) :
    Subsingleton (cohomologyOverField k q (picardRep (X.picardClass N inv)) 1) ↔
      Subsingleton (cohomologyOverField k q N 1) :=
  (cohomologyOverFieldIso k q
    (nonempty_picardRep_picardClass_iso N inv).some 1).toLinearEquiv.toEquiv.subsingleton_congr

private theorem h1_iso_descent (V W : ModuleCat.{u} k) (e : V ≅ W)
    (h : Subsingleton W) : Subsingleton V :=
  e.toLinearEquiv.toEquiv.subsingleton_congr.mpr h

set_option maxHeartbeats 450000 in
private theorem h1_push {Y : Scheme.{u}} (q : X ⟶ Spec (.of k))
    (i : Y ⟶ X) [IsClosedImmersion i] (R : Y.Modules)
    (h : Subsingleton (cohomologyOverField k q ((Scheme.Modules.pushforward i).obj R) 1)) :
    Subsingleton (cohomologyOverField k (i ≫ q) R 1) :=
  h1_iso_descent (cohomologyOverField k (i ≫ q) R 1)
    (cohomologyOverField k q ((Scheme.Modules.pushforward i).obj R) 1)
    (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i q R 1) h

set_option maxHeartbeats 450000 in
private theorem h1_pull_class {Y : Scheme.{u}} (q : X ⟶ Spec (.of k))
    (i : Y ⟶ X) (N : X.Modules)
    [inv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    (h : Subsingleton (cohomologyOverField k (i ≫ q) ((Scheme.Modules.pullback i).obj N) 1)) :
    Subsingleton (cohomologyOverField k (i ≫ q)
      (picardRep (schemePullbackClassHom i (X.picardClass N inv))) 1) := by
  let R := (Scheme.Modules.pullback i).obj N
  let hR : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf R := inferInstance
  have eq := DelPezzo.CubicPicard.pullbackClass_of_iso i N R inv hR (Iso.refl _)
  rw [eq]
  exact (h1_class (i ≫ q) R hR).mpr h

set_option maxHeartbeats 450000 in
private theorem h1_cut {Y : Scheme.{u}} (q : X ⟶ Spec (.of k)) [IsProper q]
    (i : Y ⟶ X) [IsClosedImmersion i] (M N : X.Modules)
    [inv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    {a : M ⟶ N} {b : N ⟶ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj N)}
    {z : a ≫ b = 0} (seq : (ShortComplex.mk a b z).ShortExact)
    (left : Subsingleton (cohomologyOverField k q M 2))
    (mid : Subsingleton (cohomologyOverField k q (picardRep (X.picardClass N inv)) 1)) :
    Subsingleton (cohomologyOverField k (i ≫ q)
      (picardRep (schemePullbackClassHom i (X.picardClass N inv))) 1) := by
  have van : Subsingleton (cohomologyOverField k q N 1) := (h1_class q N inv).mp mid
  have cut := pass_to_quotient q (S := ShortComplex.mk a b z) seq van left
  exact h1_pull_class q i N (h1_push q i ((Scheme.Modules.pullback i).obj N) cut)

set_option maxHeartbeats 450000 in
theorem restriction_h1 (q : X ⟶ Spec (.of k)) [IsProper q]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (a : X.picardGroup)
    (v : Subsingleton (cohomologyOverField k q (picardRep a) 1))
    (w : Subsingleton (cohomologyOverField k q (picardRep (a - picardClass D)) 2)) :
    Subsingleton (cohomologyOverField k (D.subschemeι ≫ q)
      (picardRep (schemePullbackClassHom D.subschemeι a)) 1) := by
  let M := picardRep (a - picardClass D)
  let L := Stacks.Divisors.modulesInvertibleSheaf D
  let N := Stacks.SheafOfModules.schemeTensor X M L
  letI hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M :=
    isInvertible_picardRep (a - picardClass D)
  let hL := Stacks.Divisors.isInvertible_invertibleSheaf_picard D
  let hN := Stacks.SheafOfModules.isInvertible_schemeTensor X M L hM hL
  letI inv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N := hN.toAlgebraicGeometry
  have cls : X.picardClass N inv = a := by
    refine (Stacks.SheafOfModules.picardClass_schemeTensor X M L hM hL).trans ?_
    change X.picardClass M hM + picardClass D = a
    exact (congrArg (· + picardClass D) (picardClass_picardRep (a - picardClass D))).trans
      (sub_add_cancel a (picardClass D))
  obtain ⟨_,seq⟩ := Stacks.Divisors.isShortExactTwistSequence_canonicalSections D M
  have cut := h1_cut q D.subschemeι M N seq w
  rw [cls] at cut
  exact cut v

/-- Mark the exceptional class with its negative sign on the scroll. -/
def ScrollSystem (q : X ⟶ Spec (.of k)) (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D] (H : X.picardGroup) : Prop :=
  ScrollRanks (D.subschemeι ≫ q) (schemePullbackClassHom D.subschemeι H)
    (-(schemePullbackClassHom D.subschemeι (picardClass D)))

def AdjacentVanishing (q : X ⟶ Spec (.of k)) (H E : X.picardGroup) (a : ℤ) (r : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ r → ∀ i : ℕ, 0 < i →
    Subsingleton (cohomologyOverField k q (picardRep (a • H - (j : ℤ) • E)) i)

private theorem next_twist (H E : X.picardGroup) (a : ℤ) (j : ℕ) :
    a • H - (j : ℤ) • E - E = a • H - ((j+1 : ℕ) : ℤ) • E := by
  rw [sub_sub,Nat.cast_add,Nat.cast_one,add_smul,one_smul]

theorem scroll_layer (q : X ⟶ Spec (.of k)) [IsProper q]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (H : X.picardGroup) (sys : ScrollSystem q D H) (a : ℤ) (ha : 0 ≤ a) (r : ℕ) :
    let E := picardClass D
    let c := schemePullbackClassHom D.subschemeι (a • H - (r : ℤ) • E)
    sections (D.subschemeι ≫ q) c ≤ (2*a+1)*((r : ℤ)+1) ∧
    (AdjacentVanishing q H E a r → sections (D.subschemeι ≫ q) c = (2*a+1)*((r : ℤ)+1)) := by
  let R := schemePullbackClassHom D.subschemeι
  let E := picardClass D
  have comp (m : ℕ) : R (a • H - (m : ℤ) • E) = a • R H + (m : ℤ) • (-R E) := by
    rw [map_sub,map_zsmul,map_zsmul,smul_neg,sub_eq_add_neg]
  have bound := sys a ha r
  change sections (D.subschemeι ≫ q) (R (a • H - (r : ℤ) • E)) ≤ _ ∧
    (AdjacentVanishing q H E a r → sections (D.subschemeι ≫ q) (R (a • H - (r : ℤ) • E)) = _)
  rw [comp]
  refine ⟨bound.1,fun van => bound.2 ?_⟩
  intro j hj
  change Subsingleton (cohomologyOverField k (D.subschemeι ≫ q)
    (picardRep (a • R H + (j : ℤ) • (-R E))) 1)
  rw [← comp]
  apply restriction_h1 q D _ (van j hj.le 1 (by decide))
  rw [next_twist]
  exact van (j+1) hj 2 (by decide)

private theorem cost_step (q : X ⟶ Spec (.of k)) [IsProper q]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (H : X.picardGroup) (sys : ScrollSystem q D H) (a : ℤ) (ha : 0 ≤ a) (r : ℕ) :
    let E := picardClass D
    let c := fun i : ℕ => a • H - (i : ℤ) • E
    sections q (c r) ≤ sections q (c (r+1)) + (2*a+1)*((r : ℤ)+1) ∧
    (AdjacentVanishing q H E a (r+1) →
      sections q (c r) = sections q (c (r+1)) + (2*a+1)*((r : ℤ)+1)) := by
  intro E c
  have next : c r - picardClass D = c (r+1) := next_twist H E a r
  obtain ⟨bound,exactRank⟩ := scroll_layer q D H sys a ha r
  constructor
  · have h := subtract_cartier q D (c r)
    rw [next] at h
    exact h.trans (add_le_add le_rfl bound)
  · intro van
    have v : Subsingleton (cohomologyOverField k q (picardRep (c r - picardClass D)) 1) := by
      rw [next]
      exact van (r+1) le_rfl 1 (by decide)
    have h := exact_subtract_cartier q D (c r) v
    rw [next] at h
    exact h.trans (congrArg (sections q (c (r+1)) + ·)
      (exactRank (fun j hj => van j (Nat.le_succ_of_le hj))))

/-- Twice the cost of imposing multiplicity r is (2a+1)r(r+1).
The unconditional upper bound is enough for the first nefness argument. -/
theorem conic_cost_formula (q : X ⟶ Spec (.of k)) [IsProper q]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (H : X.picardGroup) (sys : ScrollSystem q D H) (a : ℤ) (ha : 0 ≤ a) (r : ℕ) :
    let E := picardClass D
    let c := fun i : ℕ => a • H - (i : ℤ) • E
    2 * sections q (a • H) ≤ 2 * sections q (c r) + (2*a+1)*(r : ℤ)*((r : ℤ)+1) ∧
    (AdjacentVanishing q H E a r →
      2 * sections q (a • H) = 2 * sections q (c r) + (2*a+1)*(r : ℤ)*((r : ℤ)+1)) := by
  intro E c
  induction r with
  | zero => simp [c]
  | succ r ih =>
    obtain ⟨step,stepEq⟩ := cost_step q D H sys a ha r
    have delta : (2*a+1)*((r+1 : ℕ) : ℤ)*(((r+1 : ℕ) : ℤ)+1) =
        (2*a+1)*(r : ℤ)*((r : ℤ)+1) + 2*((2*a+1)*((r : ℤ)+1)) := by push_cast; ring
    rw [delta]
    constructor
    · change sections q (c r) ≤ sections q (c (r+1)) + (2*a+1)*((r : ℤ)+1) at step
      exact ih.1.trans (by linarith only [step])
    · intro van
      have eq : sections q (c r) = sections q (c (r+1)) + (2*a+1)*((r : ℤ)+1) := stepEq van
      rw [ih.2 (fun j hj => van j (Nat.le_succ_of_le hj)),eq]
      ring

theorem adjacent_vanishing [IsAlgClosed k] [CharZero k]
    (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q] [Smooth q] [IsProper q]
    (d : topologicalKrullDim X = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible q d
           Scheme.Modules.IsAmple X (sheafDual (canonicalBundle q)))
    (H E : X.picardGroup) (r a : ℕ)
    (base : IsNef k q (picardRep H)) (last : IsNef k q (picardRep (H - (r : ℤ) • E))) :
    AdjacentVanishing q H E (a : ℤ) (a*r) := by
  intro j le i pos
  have nef := nef_intermediate q H E r a j (by omega) (by omega) (by exact_mod_cast le) base last
  exact Movable.nef_vanishing q d amp _ nef i pos

end FanoThreefolds.PanelE.GenusBound.Conic
