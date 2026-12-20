import FanoThreefolds.NativeGenusTwelveConstructionContraction

open AlgebraicGeometry
universe u v

namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

def p : Column := ⟨![0,1,2], by
  intro i j
  fin_cases i <;> fin_cases j <;> decide⟩
def q : Column := ⟨![0,1,3], by
  intro i j
  fin_cases i <;> fin_cases j <;> decide⟩
def r : Column := ⟨![3,5,6], by
  intro i j
  fin_cases i <;> fin_cases j <;> decide⟩
def s : Column := ⟨![4,5,6], by
  intro i j
  fin_cases i <;> fin_cases j <;> decide⟩

variable (R : Type u) [CommRing R]

def elementary (a b : Fin 7) : Form R :=
  Matrix.of fun i j => (if (i,j) = (a,b) then 1 else 0) - (if (i,j) = (b,a) then 1 else 0)

/-- The three alternating forms have respective weights 5, 6, 7. -/
def net : Net R :=
  ![elementary R 0 5 + elementary R 1 4 + elementary R 2 3,
    elementary R 0 6 + elementary R 1 5 + (elementary R 2 4 + elementary R 2 4),
    elementary R 1 6 + elementary R 2 5 + elementary R 3 4]

variable {R}

theorem elementary_map {S : Type v} [CommRing S] (φ : R →+* S) (a b : Fin 7) :
    (elementary R a b).map φ = elementary S a b := by
  ext i j
  simp only [elementary, Matrix.map_apply, Matrix.of_apply, map_sub]
  split_ifs <;> simp

theorem net_map {S : Type v} [CommRing S] (φ : R →+* S) (t : Fin 3) :
    (net R t).map φ = net S t := by
  have add (B C : Form R) : (B + C).map φ = B.map φ + C.map φ := by
    ext i j
    simp
  fin_cases t
  · change (elementary R 0 5 + elementary R 1 4 + elementary R 2 3).map φ =
      elementary S 0 5 + elementary S 1 4 + elementary S 2 3
    rw [add, add, elementary_map, elementary_map, elementary_map]
  · change (elementary R 0 6 + elementary R 1 5 + (elementary R 2 4 + elementary R 2 4)).map φ =
      elementary S 0 6 + elementary S 1 5 + (elementary S 2 4 + elementary S 2 4)
    rw [add, add, add, elementary_map, elementary_map, elementary_map]
  · change (elementary R 1 6 + elementary R 2 5 + elementary R 3 4).map φ =
      elementary S 1 6 + elementary S 2 5 + elementary S 3 4
    rw [add, add, elementary_map, elementary_map, elementary_map]

def wedgeEntry (M : Frame R) (a b : Fin 3) (i j : Fin 7) : R :=
  M a i * M b j - M a j * M b i

theorem rowPair_add (B C : Form R) (M : Frame R) (a b : Fin 3) :
    rowPair (B + C) M a b = rowPair B M a b + rowPair C M a b := by
  unfold rowPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro z _
  by_cases h : z.1 < z.2 <;> simp [h,add_mul]

theorem rowPair_elementary (M : Frame R) (a b : Fin 3) (i j : Fin 7) (ij : i < j) :
    rowPair (elementary R i j) M a b = wedgeEntry M a b i j := by
  unfold rowPair
  rw [Finset.sum_eq_single (i,j)]
  · change (if i < j then elementary R i j i j * wedgeEntry M a b i j else 0) = _
    simp [ij,elementary,ne_of_lt ij]
  · rintro ⟨x,y⟩ _ h
    by_cases xy : x < y
    · have h' : (x,y) ≠ (j,i) := by
        intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact (not_lt_of_ge ij.le) xy
      change (if x < y then elementary R i j x y * _ else 0) = 0
      rw [if_pos xy]
      simp only [elementary,Matrix.of_apply,if_neg h,if_neg h',sub_zero,zero_mul]
    · exact if_neg xy
  · exact fun h => (h (Finset.mem_univ _)).elim

def minus (M : Frame R) (a b : Fin 3) : R :=
  wedgeEntry M a b 0 5 + wedgeEntry M a b 1 4 + wedgeEntry M a b 2 3

def middle (M : Frame R) (a b : Fin 3) : R :=
  wedgeEntry M a b 0 6 + wedgeEntry M a b 1 5 + 2 * wedgeEntry M a b 2 4

def plus (M : Frame R) (a b : Fin 3) : R :=
  wedgeEntry M a b 1 6 + wedgeEntry M a b 2 5 + wedgeEntry M a b 3 4

theorem rowPair_minus (M : Frame R) (a b : Fin 3) :
    rowPair (net R 0) M a b = minus M a b := by
  change rowPair (elementary R 0 5 + elementary R 1 4 + elementary R 2 3) M a b = _
  simp only [rowPair_add, rowPair_elementary M a b _ _ (by decide : (0 : Fin 7) < 5),
    rowPair_elementary M a b _ _ (by decide : (1 : Fin 7) < 4),
    rowPair_elementary M a b _ _ (by decide : (2 : Fin 7) < 3), minus]

theorem rowPair_middle (M : Frame R) (a b : Fin 3) :
    rowPair (net R 1) M a b = middle M a b := by
  change rowPair (elementary R 0 6 + elementary R 1 5 +
    (elementary R 2 4 + elementary R 2 4)) M a b = _
  simp only [rowPair_add, rowPair_elementary M a b _ _ (by decide : (0 : Fin 7) < 6),
    rowPair_elementary M a b _ _ (by decide : (1 : Fin 7) < 5),
    rowPair_elementary M a b _ _ (by decide : (2 : Fin 7) < 4), middle, two_mul]

theorem rowPair_plus (M : Frame R) (a b : Fin 3) :
    rowPair (net R 2) M a b = plus M a b := by
  change rowPair (elementary R 1 6 + elementary R 2 5 + elementary R 3 4) M a b = _
  simp only [rowPair_add, rowPair_elementary M a b _ _ (by decide : (1 : Fin 7) < 6),
    rowPair_elementary M a b _ _ (by decide : (2 : Fin 7) < 5),
    rowPair_elementary M a b _ _ (by decide : (3 : Fin 7) < 4), plus]

structure Conditions (M : Frame R) : Prop where
  m01 : minus M 0 1 = 0
  m02 : minus M 0 2 = 0
  m12 : minus M 1 2 = 0
  z01 : middle M 0 1 = 0
  z02 : middle M 0 2 = 0
  z12 : middle M 1 2 = 0
  p01 : plus M 0 1 = 0
  p02 : plus M 0 2 = 0
  p12 : plus M 1 2 = 0

theorem conditions_iff (M : Frame R) :
    Conditions M ↔ ∀ i, pairRows (net R) M i = 0 := by
  constructor
  · intro h i
    obtain ⟨t,j⟩ := i
    fin_cases t <;> fin_cases j
    · exact (rowPair_minus M 0 1).trans h.m01
    · exact (rowPair_minus M 0 2).trans h.m02
    · exact (rowPair_minus M 1 2).trans h.m12
    · exact (rowPair_middle M 0 1).trans h.z01
    · exact (rowPair_middle M 0 2).trans h.z02
    · exact (rowPair_middle M 1 2).trans h.z12
    · exact (rowPair_plus M 0 1).trans h.p01
    · exact (rowPair_plus M 0 2).trans h.p02
    · exact (rowPair_plus M 1 2).trans h.p12
  · intro h
    exact ⟨(rowPair_minus M 0 1).symm.trans (h (0,0)), (rowPair_minus M 0 2).symm.trans (h (0,1)),
      (rowPair_minus M 1 2).symm.trans (h (0,2)), (rowPair_middle M 0 1).symm.trans (h (1,0)),
      (rowPair_middle M 0 2).symm.trans (h (1,1)), (rowPair_middle M 1 2).symm.trans (h (1,2)),
      (rowPair_plus M 0 1).symm.trans (h (2,0)), (rowPair_plus M 0 2).symm.trans (h (2,1)),
      (rowPair_plus M 1 2).symm.trans (h (2,2))⟩

def mirror (M : Frame R) : Frame R := Matrix.of fun a i => M a.rev i.rev

theorem mirror_mirror (M : Frame R) : mirror (mirror M) = M := by
  ext a i
  simp [mirror]

theorem minus_mirror (M : Frame R) (a b : Fin 3) :
    minus (mirror M) a b = plus M b.rev a.rev := by
  change (M a.rev 6 * M b.rev 1 - M a.rev 1 * M b.rev 6) +
    (M a.rev 5 * M b.rev 2 - M a.rev 2 * M b.rev 5) +
    (M a.rev 4 * M b.rev 3 - M a.rev 3 * M b.rev 4) = _
  unfold plus wedgeEntry
  ring

theorem middle_mirror (M : Frame R) (a b : Fin 3) :
    middle (mirror M) a b = middle M b.rev a.rev := by
  change (M a.rev 6 * M b.rev 0 - M a.rev 0 * M b.rev 6) +
    (M a.rev 5 * M b.rev 1 - M a.rev 1 * M b.rev 5) +
    2 * (M a.rev 4 * M b.rev 2 - M a.rev 2 * M b.rev 4) = _
  unfold middle wedgeEntry
  ring

theorem plus_mirror (M : Frame R) (a b : Fin 3) :
    plus (mirror M) a b = minus M b.rev a.rev := by
  have h := minus_mirror (mirror M) b.rev a.rev
  rw [mirror_mirror,Fin.rev_rev,Fin.rev_rev] at h
  exact h.symm

theorem Conditions.mirror {M : Frame R} (h : Conditions M) : Conditions (Reference.mirror M) := by
  constructor
  · exact (minus_mirror M 0 1).trans h.p12
  · exact (minus_mirror M 0 2).trans h.p02
  · exact (minus_mirror M 1 2).trans h.p01
  · exact (middle_mirror M 0 1).trans h.z12
  · exact (middle_mirror M 0 2).trans h.z02
  · exact (middle_mirror M 1 2).trans h.z01
  · exact (plus_mirror M 0 1).trans h.m12
  · exact (plus_mirror M 0 2).trans h.m02
  · exact (plus_mirror M 1 2).trans h.m01

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
