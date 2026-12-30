import RationalCurves.SplitOnSections
import RationalCurves.GeometricRank

/-! The subbundle locus of a coherent subsheaf of a dual bundle.
A basis and a dual system on a neighbourhood describe a split summand.
On a trivialization of the cotangent sheaf it is enough to test the
existence of a left inverse on the section modules. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Scheme.{u}} {T V : X.Modules} {U A : X.Opens}
  {r d : ℕ} {i : V ⟶ dualSheaf T}

def SplitFrame.restrict (F : SplitFrame i U r) (h : A ≤ U) : SplitFrame i A r where
  fields := F.fields.restrict h
  coframe a := T.res h (F.coframe a)
  delta a b := F.duality h a b

def splitOpen (i : V ⟶ dualSheaf T) (r : ℕ) : X.Opens :=
  ⨆ W : {W : X.Opens // Nonempty (SplitFrame i W r)}, W.val

def regular (i : V ⟶ dualSheaf T) : X.Opens := ⨆ r, splitOpen i r

theorem mem_split {x : X} :
    x ∈ splitOpen i r ↔ ∃ A : X.Opens, x ∈ A ∧ Nonempty (SplitFrame i A r) := by
  rw [splitOpen, Opens.mem_iSup]
  exact ⟨fun ⟨W,h⟩ => ⟨_,h,W.property⟩, fun ⟨W,h,b⟩ => ⟨⟨W,b⟩,h⟩⟩

theorem split_le (F : SplitFrame i U r) : U ≤ splitOpen i r :=
  fun _ h => mem_split.mpr ⟨_,h,⟨F⟩⟩

theorem regular_iff [T.IsLocallyFree] [T.IsFiniteType] {x : X} :
    x ∈ regular i ↔ ∃ (A : X.Opens) (_ : x ∈ A) (r : ℕ),
      RankOn V A r ∧ ∀ (B : X.Opens), B ≤ A → SplitsOn i B := by
  rw [regular, Opens.mem_iSup]
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨A,hA,⟨F⟩⟩ := mem_split.mp h
    exact ⟨A,hA,r,⟨F.fields⟩,fun _ => F.split⟩
  · rintro ⟨A,hA,r,b,s⟩
    obtain ⟨W,I,hI,e,hW,he⟩ := MiyaokaMori.DualPullback.exists_frame T x
    let B := W ⊓ A
    let G := (ofFrame he).reindex (Fintype.equivFin I)
    have h : B ≤ A := inf_le_right
    exact ⟨r,mem_split.mpr ⟨B,⟨hW,hA⟩,(splitFrame_iff (G.restrict inf_le_left)).mpr
      ⟨b.mono h,s B h⟩⟩⟩

theorem stalk_on_split {x : X} (hx : x ∈ splitOpen i r) : rankAtStalk V x = r := by
  obtain ⟨A,ha,⟨F⟩⟩ := mem_split.mp hx
  simpa only [Fintype.card_ulift, Fintype.card_fin] using
    (F.fields.reindex Equiv.ulift.symm).rank ha

theorem rank_unique [PreirreducibleSpace X] {x y : X}
    (hx : x ∈ splitOpen i r) (hy : y ∈ splitOpen i d) : r = d := by
  obtain ⟨z,h₁,h₂⟩ := nonempty_preirreducible_inter
    (splitOpen i r).isOpen (splitOpen i d).isOpen ⟨x,hx⟩ ⟨y,hy⟩
  exact (stalk_on_split (x := z) (i := i) (r := r) h₁).symm.trans
    (stalk_on_split (x := z) (i := i) (r := d) h₂)

theorem regular_eq [PreirreducibleSpace X] {x : X}
    (hx : x ∈ splitOpen i r) : regular i = splitOpen i r := by
  apply le_antisymm _ (le_iSup (splitOpen i) r)
  refine iSup_le fun d y hy => ?_
  have h : r = d := rank_unique hx hy
  exact h.symm ▸ hy

end
end RationalCurves.Pfaffian
