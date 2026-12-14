import FanoThreefolds.NativeConnectedFamiliesCompletePencil
import FanoThreefolds.PanelGQuadricNumbers
import FanoThreefolds.PanelEGenusFourFamily
import FanoThreefolds.PanelEGenusFiveFamily

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra
open FanoThreefolds.PanelF.SpecialFamilyComparison.GM (LineRing value)
open MovingCut (Forms)
noncomputable section
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

namespace CompletePencil

theorem pairSup {T : Type*} [CompleteLattice T] (I : Fin 2 → T) :
    (⨆ i, I i) = I 0 ⊔ I 1 := by
  refine le_antisymm (iSup_le fun i => ?_) (sup_le (le_iSup I 0) (le_iSup I 1))
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

private theorem dim {W : SchemeOverField k} (h : FanoMember W) :
    topologicalKrullDim W.obj = 3 := by
  obtain ⟨_,_,hd,_⟩ := h
  exact hd

theorem bridge {m n : ℕ} {d : Fin m → ℕ} (A B : Forms k n d) (size : n = 3 + m)
    (Valid : Forms k n d → Prop) (δ : ∀ (R : Type u) [CommRing R], Forms R n d → R)
    (specialize : ∀ (F : Forms (LineRing k) n d) (x : k),
      δ k (atValue F x) = value x (δ (LineRing k) F))
    (test : ∀ L, δ k L ≠ 0 → Valid L)
    (members : ∀ L, Valid L → Smooth (member L).map → FanoMember (member L))
    (va : Valid A) (sa : Smooth (member A).map)
    (vb : δ k B ≠ 0) (sb : Smooth (member B).map) :
    DeformationEquivalent (member A) (member B) :=
  CompletePencil.compare A B size Valid δ specialize test (fun L h s _ => members L h s)
    va sa (dim (members A va sa)) vb sb (dim (members B (test B vb) sb))

end CompletePencil

open CompletePencil

namespace Quadrics

abbrev Rows (R : Type u) [CommRing R] := Forms R 4 (fun _ : Fin 1 => 2)
def valid (L : Rows k) := (L 0).val ≠ 0
def cert (v : Fin 5 →₀ ℕ) (R : Type u) [CommRing R] (L : Rows R) := (L 0).val.coeff v

theorem literal (L : Rows k) : member L = model (PanelG.quadricThreefoldIdeal k (L 0)) := by
  rw [member,ideal_eq]
  have single (I : Fin 1 → (MovingCut.Ambient k 4).IdealSheafData) : (⨆ i, I i) = I 0 :=
    le_antisymm (iSup_le fun i => le_of_eq (congrArg I (Subsingleton.elim i 0))) (le_iSup I 0)
  rw [single] <;> rfl

theorem members (L : Rows k) (h : valid L) (s : Smooth (member L).map) :
    FanoMember (member L) := by
  rw [literal] at s ⊢
  let I := PanelG.quadricThreefoldIdeal k (L 0)
  obtain ⟨v,sm,_,hd,_,_,_,_,_,_,amp,_⟩ :=
    PanelG.smoothQuadricThreefold_proved k _ I.subschemeι (L 0) h I.ker_subschemeι s
  exact ⟨v,sm,hd,amp⟩

theorem compare (X Z : SchemeOverField k) (hx : QuadricModel X) (hz : QuadricModel Z) :
    DeformationEquivalent X Z := by
  classical
  obtain ⟨q,nq,ex⟩ := hx
  obtain ⟨r,nr,ez⟩ := hz
  obtain ⟨e,sx,_⟩ := ex.canonical
  obtain ⟨i,sz,_⟩ := ez.canonical
  let A : Rows k := fun _ => q
  let B : Rows k := fun _ => r
  have ra : member A = model (PanelG.quadricThreefoldIdeal k q) := literal A
  have rb : member B = model (PanelG.quadricThreefoldIdeal k r) := literal B
  rw [← ra] at e sx
  rw [← rb] at i sz
  obtain ⟨v,hv⟩ := MvPolynomial.support_nonempty.mpr nr
  apply (deformation_iso_compatibility _ _ _ _ e i).2
  refine bridge A B rfl valid (cert v) ?_ ?_ members nq sx (MvPolynomial.mem_support_iff.mp hv) sz
  · intro F x
    exact MvPolynomial.coeff_map (value x) (F 0).val v
  · intro L h z
    apply h
    change (L 0).val.coeff v = 0
    rw [z] <;> rfl

end Quadrics

namespace QuadricCubics
open FanoThreefolds.PanelE.GenusFour
abbrev Rows (R : Type u) [CommRing R] := Forms R 5 (![2,3] : Fin 2 → ℕ)

def rows (Q : polyGrading k 5 2) (F : polyGrading k 5 3) : Rows k :=
  Fin.cases Q (Fin.cases F (fun i => Fin.elim0 i))
def valid (L : Rows k) := RegularPair (L 0) (L 1)
def cert (R : Type u) [CommRing R] (L : Rows R) := regularCoefficient (L 0).val (L 1).val

theorem literal (L : Rows k) : member L = model (pairIdeal (L 0) (L 1)) := by
  rw [member,ideal_eq,pairSup] <;> rfl

theorem members (L : Rows k) (h : valid L) (s : Smooth (member L).map) :
    FanoMember (member L) := by
  rw [literal] at s ⊢
  let I := pairIdeal (L 0) (L 1)
  obtain ⟨v,sm,_,hd,_,_,_,_,_,_,_,amp,_⟩ :=
    modelStatement_proved k _ I.subschemeι (L 0) (L 1) h I.ker_subschemeι s
  exact ⟨v,sm,hd,amp⟩

abbrev reference (K : Type u) [Field K] := rows (exampleQuadric K) (exampleCubic K)

theorem link (X : SchemeOverField k) (hx : GenusFour X) :
    DeformationEquivalent X (member (reference k)) := by
  obtain ⟨Q,F,reg,ex⟩ := hx
  obtain ⟨e,sx,_⟩ := ex.canonical
  have ra : member (rows Q F) = model (pairIdeal Q F) := literal (rows Q F)
  rw [← ra] at e sx
  apply (deformation_iso_compatibility _ _ _ _ e (overIso_refl _)).2
  refine bridge (rows Q F) (reference k) rfl valid cert ?_ ?_ members reg sx ?_ ?_
  · intro L x
    exact regularCoefficient_map (value x) (L 0).val (L 1).val
  · exact fun L => regularPair_of_regularCoefficient_ne_zero (L 0) (L 1)
  · exact (example_regularCoefficient k).trans_ne one_ne_zero
  · rw [literal]
    exact example_smooth k

theorem compare (X Z : SchemeOverField k) (hx : GenusFour X) (hz : GenusFour Z) :
    DeformationEquivalent X Z := by
  have rel := deformation_equivalence (k := k)
  exact rel.trans (link X hx) (rel.symm (link Z hz))

end QuadricCubics

namespace ThreeQuadrics
open FanoThreefolds.PanelE.GenusFive
abbrev Rows (R : Type u) [CommRing R] := Forms R 6 (fun _ : Fin 3 => 2)

def valid (L : Rows k) := RegularTriple (L 0) (L 1) (L 2)
def cert (R : Type u) [CommRing R] (L : Rows R) :=
  regularCoefficient (L 0).val (L 1).val (L 2).val

theorem literal (L : Rows k) : member L = model (tripleIdeal (L 0) (L 1) (L 2)) := by
  rw [member,ideal_eq,iSup_fin_three] <;> rfl

theorem members (L : Rows k) (h : valid L) (s : Smooth (member L).map) :
    FanoMember (member L) := by
  rw [literal] at s ⊢
  let I := tripleIdeal (L 0) (L 1) (L 2)
  obtain ⟨v,sm,_,hd,_,_,_,_,_,_,_,amp,_⟩ :=
    modelStatement_proved k _ I.subschemeι (L 0) (L 1) (L 2) h I.ker_subschemeι s
  exact ⟨v,sm,hd,amp⟩

abbrev reference (K : Type u) [Field K] : Rows K := exampleForm K

theorem link (X : SchemeOverField k) (hx : GenusFive X) :
    DeformationEquivalent X (member (reference k)) := by
  obtain ⟨Q,R,T,reg,ex⟩ := hx
  obtain ⟨e,sx,_⟩ := ex.canonical
  let A : Rows k := ![Q,R,T]
  have ra : member A = model (tripleIdeal Q R T) := literal A
  rw [← ra] at e sx
  apply (deformation_iso_compatibility _ _ _ _ e (overIso_refl _)).2
  refine bridge A (reference k) rfl valid cert ?_ ?_ members reg sx
    (example_regularCoefficient_ne_zero k) ?_
  · intro L x
    exact regularCoefficient_map (value x) (L 0).val (L 1).val (L 2).val
  · exact fun L => regularTriple_of_regularCoefficient_ne_zero (L 0) (L 1) (L 2)
  · rw [literal]
    exact example_smooth k

theorem compare (X Z : SchemeOverField k) (hx : GenusFive X) (hz : GenusFive Z) :
    DeformationEquivalent X Z := by
  have rel := deformation_equivalence (k := k)
  exact rel.trans (link X hx) (rel.symm (link Z hz))

end ThreeQuadrics
end
end FanoThreefolds.PanelF.ConnectedFamilies
