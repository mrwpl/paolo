import FanoThreefolds.NativeGenusTwelveConstructionReferenceNet
import Mathlib.Tactic.LinearCombination

universe u v
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

def Normalized (M : Frame R) (c : Column) : Prop :=
  ∀ i j : Fin 3, M i (c j) = if i = j then 1 else 0

/-- The big cell, with free coordinates in slots (1,4), (1,3), (2,3).
Choosing (1,4) avoids a division by two. -/
def pFrame (b v w : R) : Frame R :=
  let u := 2 * b
  let a := w * b - v ^ 2
  let d := u * v - w * a
  !![1, 0, 0, u, a, d, u * b - v * a;
     0, 1, 0, v, b, a, d;
     0, 0, 1, w, v, u, 2 * a]

theorem pFrame_normalized (b v w : R) : Normalized (pFrame b v w) p := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pFrame_map (φ : R →+* S) (b v w : R) :
    (pFrame b v w).map φ = pFrame (φ b) (φ v) (φ w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pFrame,map_ofNat]

theorem pFrame_conditions (b v w : R) : Conditions (pFrame b v w) := by
  constructor <;> simp [minus,middle,plus,wedgeEntry,pFrame] <;> ring

theorem pFrame_recover {M : Frame R} (pivot : Normalized M p) (cond : Conditions M) :
    M = pFrame (M 1 4) (M 1 3) (M 2 3) := by
  have h00 : M 0 0 = 1 := pivot 0 0
  have h01 : M 0 1 = 0 := pivot 0 1
  have h02 : M 0 2 = 0 := pivot 0 2
  have h10 : M 1 0 = 0 := pivot 1 0
  have h11 : M 1 1 = 1 := pivot 1 1
  have h12 : M 1 2 = 0 := pivot 1 2
  have h20 : M 2 0 = 0 := pivot 2 0
  have h21 : M 2 1 = 0 := pivot 2 1
  have h22 : M 2 2 = 1 := pivot 2 2
  obtain ⟨m01, m02, m12, z01, z02, z12, p01, p02, p12⟩ := cond
  simp only [minus,middle,plus,wedgeEntry,h00,h01,h02,h10,h11,h12,h20,h21,h22,zero_mul,mul_zero,
    one_mul,mul_one,sub_zero,zero_sub,zero_add,add_zero] at m01 m02 m12 z01 z02 z12 p01 p02 p12
  have e : M 1 5 = M 0 4 := by linear_combination m01
  have c : M 2 4 = M 1 3 := by linear_combination m12
  have u : M 0 3 = 2 * M 1 4 := by linear_combination z12 - m02
  have f : M 2 5 = M 0 3 := by linear_combination m02
  have i : M 2 6 = 2 * M 0 4 := by linear_combination z02
  have g : M 0 6 = M 0 3 * M 1 4 - M 1 3 * M 0 4 := by linear_combination -p01
  have h : M 1 6 = M 0 5 := by linear_combination z01
  have d : M 0 5 = M 0 3 * M 1 3 - M 2 3 * M 0 4 := by
    rw [c] at p02
    linear_combination -p02
  have a : M 0 4 = M 2 3 * M 1 4 - (M 1 3)^2 := by
    rw [c,e,i] at p12
    linear_combination p12
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [pFrame,h00,h01,h02,h10,h11,h12,h20,h21,h22,e,c,u,f,i,g,h,d,a]

/-- On the neighbouring cell the ratio p/q is w. Restriction to w=0
leaves v and d free and the u-derivative is one there. -/
def relation (u v w d : R) : R :=
  u + 2 * v ^ 2 + 2 * w * (u * v + w * (-u ^ 2 - w * d))

def qFrame (u v w d : R) : Frame R :=
  let a := -u ^ 2 - w * d
  let b := u * v + w * a
  !![1, 0, u, 0, a, d, u * a - v * d;
     0, 1, v, 0, b, a, d - 2 * (u * b - v * a);
     0, 0, w, 1, -v, -u, 2 * b]

theorem qFrame_normalized (u v w d : R) : Normalized (qFrame u v w d) q := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem qFrame_map (φ : R →+* S) (u v w d : R) :
    (qFrame u v w d).map φ = qFrame (φ u) (φ v) (φ w) (φ d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qFrame,map_ofNat]

theorem qFrame_conditions {u v w d : R} (rel : relation u v w d = 0) :
    Conditions (qFrame u v w d) := by
  unfold relation at rel
  constructor
  · simp [minus,wedgeEntry,qFrame] <;> ring
  · simp [minus,wedgeEntry,qFrame]
  · simp [minus,wedgeEntry,qFrame]
  · simp [middle,wedgeEntry,qFrame] <;> ring
  · simp [middle,wedgeEntry,qFrame] <;> ring
  · simp [middle,wedgeEntry,qFrame] <;> linear_combination -rel
  · simp [plus,wedgeEntry,qFrame] <;> ring
  · simp [plus,wedgeEntry,qFrame] <;> ring
  · simp [plus,wedgeEntry,qFrame] <;> ring

theorem qFrame_recover {M : Frame R} (pivot : Normalized M q) (cond : Conditions M) :
    M = qFrame (M 0 2) (M 1 2) (M 2 2) (M 0 5) ∧
    relation (M 0 2) (M 1 2) (M 2 2) (M 0 5) = 0 := by
  have h00 : M 0 0 = 1 := pivot 0 0
  have h01 : M 0 1 = 0 := pivot 0 1
  have h03 : M 0 3 = 0 := pivot 0 2
  have h10 : M 1 0 = 0 := pivot 1 0
  have h11 : M 1 1 = 1 := pivot 1 1
  have h13 : M 1 3 = 0 := pivot 1 2
  have h20 : M 2 0 = 0 := pivot 2 0
  have h21 : M 2 1 = 0 := pivot 2 1
  have h23 : M 2 3 = 1 := pivot 2 2
  obtain ⟨m01, m02, m12, z01, z02, z12, p01, p02, p12⟩ := cond
  simp only [minus,middle,plus,wedgeEntry,h00,h01,h03,h10,h11,h13,h20,h21,h23,zero_mul,mul_zero,
    one_mul,mul_one,sub_zero,zero_sub,zero_add,add_zero] at m01 m02 m12 z01 z02 z12 p01 p02 p12
  have e : M 1 5 = M 0 4 := by linear_combination m01
  have c : M 2 4 = -M 1 2 := by linear_combination m12
  have f : M 2 5 = -M 0 2 := by linear_combination m02
  have a : M 0 4 = -(M 0 2)^2 - M 2 2 * M 0 5 := by
    rw [f] at p02
    linear_combination -p02
  have i : M 2 6 = 2 * (M 0 2 * M 1 2 + M 2 2 * M 0 4) := by
    rw [c] at z02
    linear_combination z02
  have b : M 1 4 = M 0 2 * M 1 2 + M 2 2 * M 0 4 := by
    rw [f,e,i] at p12
    linear_combination -p12
  have g : M 0 6 = M 0 2 * M 0 4 - M 1 2 * M 0 5 := by
    rw [e] at p01
    linear_combination -p01
  have h : M 1 6 = M 0 5 - 2 * (M 0 2 * M 1 4 - M 1 2 * M 0 4) := by
    linear_combination z01
  constructor
  · ext x y
    fin_cases x <;> fin_cases y <;>
      simp [qFrame,h00,h01,h03,h10,h11,h13,h20,h21,h23,e,c,f,i,g,h,b,a]
  · rw [f,c,b,a] at z12
    unfold relation
    linear_combination -z12

theorem qFrame_boundary {M : Frame R} (pivot : Normalized M q) (cond : Conditions M)
    (boundary : M 2 2 = 0) : M = qFrame (-2 * (M 1 2)^2) (M 1 2) 0 (M 0 5) := by
  obtain ⟨eqn,rel⟩ := qFrame_recover pivot cond
  rw [relation,boundary] at rel
  have u : M 0 2 = -2 * (M 1 2)^2 := by linear_combination rel
  exact eqn.trans (by rw [u,boundary])

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
