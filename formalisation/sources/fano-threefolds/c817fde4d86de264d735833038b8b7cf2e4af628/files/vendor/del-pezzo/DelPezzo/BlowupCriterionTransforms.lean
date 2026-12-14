import DelPezzo.BlowupCriterionPointDegrees
import DelPezzo.OrdinaryDisjointTower

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor inverseTransformPrimeDivisor)
open MMP.Threefold.Resolution
open Stacks.ResolutionOfSurfaces (pointBlowUp pointBlowUpToBase)
open DelPezzo.OrdinaryCentres (closed_finset finiteIdeal)

universe u

namespace DelPezzo.BlowupCriterion

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Numerical and local information about the actual strict transform. All orders in
the sums are taken on the original surface, and the two sheaf degrees are integers. -/
structure PrimeTransformData (A B : CastelnuovoSurface k) (K : Divisor A.X) (L : Divisor B.X)
    (S : Finset A.X) (g : B.X ⟶ A.X) (P : MMP.Mori.PrimeDivisor A.X)
    (Q : MMP.Mori.PrimeDivisor B.X) : Prop where
  transform : inverseTransformPrimeDivisor g P = some Q
  genericPoint : g Q.genericPoint = P.genericPoint
  canonical : B.primeDegree L Q = A.primeDegree K P + S.sum (fun p => ((P.multiplicityAt p).toNat : ℤ))
  self : B.primeDegree (Finsupp.single Q 1) Q =
    A.primeDegree (Finsupp.single P 1) P - S.sum (fun p => ((P.multiplicityAt p).toNat : ℤ) ^ 2)
  away : ∀ y : B.X, g y ∉ S → Q.multiplicityAt y = P.multiplicityAt (g y)

private theorem data_of_degrees (A B : CastelnuovoSurface k) (K : Divisor A.X) (L : Divisor B.X)
    (S : Finset A.X) (hp : ∀ p ∈ S, IsClosed ({p} : Set A.X)) (g : B.X ⟶ A.X)
    (e : B.X ≅ blowUp (finiteIdeal S (closed_finset S hp))) (he : e.hom ≫ blowUpToBase _ = g)
    (P : MMP.Mori.PrimeDivisor A.X) (Q : MMP.Mori.PrimeDivisor B.X)
    (hη : g Q.genericPoint = P.genericPoint)
    (hc : B.primeDegree L Q = A.primeDegree K P + S.sum (fun p => ((P.multiplicityAt p).toNat : ℤ)))
    (hs : B.primeDegree (Finsupp.single Q 1) Q =
      A.primeDegree (Finsupp.single P 1) P - S.sum (fun p => ((P.multiplicityAt p).toNat : ℤ)^2)) :
    PrimeTransformData A B K L S g P Q := by
  let U : A.X.Opens := ⟨(S : Set A.X)ᶜ, (closed_finset S hp).isOpen_compl⟩
  have hi : IsIso (g ∣_ U) := OrdinaryCentres.isIso_restrict_compl g S _ e he
  have hu : P.genericPoint ∈ U := primeGenericPoint_notMem A.s A.surface S hp P
  have hV : g Q.genericPoint ∈ MMP.Mori.biregularLocus g :=
    MMP.Mori.le_biregularLocus (V := U) hi (hη ▸ hu)
  exact ⟨inverseTransformPrimeDivisor_eq_some_of_map_genericPoint hη hV, hη, hc, hs,
    fun y hy => multiplicityAt_of_isIso_restrict g U hi P Q hη hu y hy⟩

private theorem zero_order_of_exceptional_image {W Y : Scheme.{u}} (g : W ⟶ Y) (S : Finset Y)
    (hc : IsClosed (S : Set Y)) (T : MMP.Mori.PrimeDivisor W) (ht : g T.genericPoint ∈ S)
    (w : W) (hw : g w ∉ S) : T.multiplicityAt w = 0 := by
  apply T.multiplicityAt_eq_zero_of_notMem
  intro mem
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at mem
  have contain : closure ({T.genericPoint} : Set W) ⊆ g ⁻¹' (S : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr ht) (hc.preimage g.continuous)
  exact hw (contain mem)

/-- There is a model over the given surface isomorphic to the blowup at the specified
finite reduced centre. Every upstairs prime is exceptional of canonical degree minus one,
or is the actual strict transform of a prime with the original point orders. Every
downstairs prime has such a strict transform. The same canonical representative works
in all these conclusions. -/
theorem exists_finite_prime_model (A : CastelnuovoSurface k) (K : Divisor A.X) (hK : A.IsCanonical K)
    (S : Finset A.X) (hp : ∀ p ∈ S, IsClosed ({p} : Set A.X)) :
    ∃ (B : CastelnuovoSurface k) (g : B.X ⟶ A.X)
      (e : B.X ≅ blowUp (finiteIdeal S (closed_finset S hp))) (L : Divisor B.X),
      g ≫ A.s = B.s ∧ e.hom ≫ blowUpToBase _ = g ∧ B.IsCanonical L ∧
      (∀ Q : MMP.Mori.PrimeDivisor B.X, (g Q.genericPoint ∈ S ∧ B.primeDegree L Q = -1) ∨
        ∃ P : MMP.Mori.PrimeDivisor A.X, PrimeTransformData A B K L S g P Q) ∧
      (∀ P : MMP.Mori.PrimeDivisor A.X, ∃ Q : MMP.Mori.PrimeDivisor B.X,
        PrimeTransformData A B K L S g P Q) := by
  classical
  revert hp
  induction S using Finset.induction_on with
  | empty =>
    intro hp
    let I := finiteIdeal (∅ : Finset A.X) (closed_finset ∅ hp)
    let f := blowUpToBase I
    letI : IsIso f := isIso_blowUpToBase_of_support_eq_empty I
      ((Scheme.IdealSheafData.coe_support_vanishingIdeal _).trans Finset.coe_empty)
    let e : A.X ≅ blowUp I := (asIso f).symm
    have he : e.hom ≫ f = 𝟙 A.X := (asIso f).inv_hom_id
    have same (P : MMP.Mori.PrimeDivisor A.X) : PrimeTransformData A A K K ∅ (𝟙 A.X) P P :=
      data_of_degrees A A K K ∅ hp (𝟙 A.X) e he P P rfl (by simp) (by simp)
    exact ⟨A, 𝟙 A.X, e, K, Category.id_comp _, he, hK,
      fun P => Or.inr ⟨P, same P⟩, fun P => ⟨P, same P⟩⟩
  | @insert p S fresh ih =>
    intro hp
    have hpS : ∀ x ∈ S, IsClosed ({x} : Set A.X) := fun x hx => hp x (Finset.mem_insert_of_mem hx)
    have hpClosed := hp p (Finset.mem_insert_self p S)
    obtain ⟨B, g, e, L, ground, triangle, hL, classify, lift⟩ := ih hpS
    let U : A.X.Opens := ⟨(S : Set A.X)ᶜ, (closed_finset S hpS).isOpen_compl⟩
    have hi : IsIso (g ∣_ U) := OrdinaryCentres.isIso_restrict_compl g S _ e triangle
    obtain ⟨w, hw, hwp, _⟩ := OrdinaryCentres.exists_closed_lift g U p fresh hpClosed hi
    have freshW : g w ∉ S := hwp ▸ fresh
    let C := B.pointBlowup w hw
    let b : C.X ⟶ B.X := pointBlowUpToBase hw
    let model (V : Finset A.X) : Prop := ∃ hc : IsClosed (V : Set A.X),
      ∃ a : C.X ≅ blowUp (finiteIdeal V hc), a.hom ≫ blowUpToBase _ = b ≫ g
    have added : model (insert (g w) S) :=
      OrdinaryCentres.add_point_iso g S (closed_finset S hpS) e triangle w hw (hwp ▸ hpClosed) freshW
    have eqS : insert (g w) S = insert p S := congrArg (fun x => insert x S) hwp
    obtain ⟨hc, a, ha⟩ := (congrArg model eqS).mp added
    obtain ⟨E, N, number⟩ := exists_point_prime_numbers B L hL w hw
    have liftStep (P : MMP.Mori.PrimeDivisor A.X) (T : MMP.Mori.PrimeDivisor B.X)
        (Q : MMP.Mori.PrimeDivisor C.X) (t : PrimeTransformData A B K L S g P T)
        (q : inverseTransformPrimeDivisor b T = some Q) :
        PrimeTransformData A C K N (insert p S) (b ≫ g) P Q := by
      have hη := (map_genericPoint_of_inverseTransformPrimeDivisor_eq_some q).1
      have mult : T.multiplicityAt w = P.multiplicityAt p :=
        (t.away w freshW).trans (congrArg P.multiplicityAt hwp)
      obtain ⟨hcan, hself⟩ := number.degrees T Q q
      apply data_of_degrees A C K N (insert p S) hp (b ≫ g) a ha P Q
      · exact (congrArg (fun x => g x) hη).trans t.genericPoint
      · rw [hcan, t.canonical, mult, Finset.sum_insert fresh]
        ring
      · rw [hself, t.self, mult, Finset.sum_insert fresh]
        ring
    refine ⟨C, b ≫ g, a, N, (Category.assoc ..).trans (congrArg (b ≫ ·) ground),
      ha, number.canonical, ?_, ?_⟩
    · intro Q
      by_cases isE : Q = E
      · subst Q
        refine Or.inl ⟨?_, number.exceptionalDegree⟩
        change g (pointBlowUpToBase hw E.genericPoint) ∈ insert p S
        rw [number.exceptionalImage, hwp]
        exact Finset.mem_insert_self p S
      obtain ⟨T, hT, hη⟩ := exists_prime_of_ne_exceptional hw E Q number.exceptionalIdeal isE
      rcases classify T with ⟨member, degree⟩ | ⟨P, t⟩
      · have van := zero_order_of_exceptional_image g S (closed_finset S hpS) T member w freshW
        refine Or.inl ⟨?_, ?_⟩
        · have image : (b ≫ g) Q.genericPoint = g T.genericPoint :=
            congrArg (fun x => g x) hη
          exact (congrArg (fun x : A.X => x ∈ insert p S) image).mpr
            (Finset.mem_insert_of_mem member)
        · simpa only [degree, van, ENat.toNat_zero, Nat.cast_zero, add_zero]
            using (number.degrees T Q hT).1
      · exact Or.inr ⟨P, liftStep P T Q t hT⟩
    · intro P
      obtain ⟨T, t⟩ := lift P
      obtain ⟨Q, q⟩ := number.lift T
      exact ⟨Q, liftStep P T Q t q⟩

end DelPezzo.BlowupCriterion
