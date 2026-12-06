import FanoThreefolds.PanelEResidualLciGeometry
import FanoThreefolds.PanelEResidualBaseObstruction

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE

open IsLocalRing

/-- Two generators for a finite local ideal can be selected from any nonempty
generating family. The two selected members can coincide for a principal ideal. -/
private theorem pairFromSpanningFamily {R : Type*} [CommRing R] [IsLocalRing R]
    {V : Type*} [Nonempty V] (e : V → R) (I : Ideal R) (fg : I.FG)
    (span : I = Ideal.span (Set.range e)) (two : ∃ a b : R, I = Ideal.span {a,b}) :
    ∃ v w : V, I = Ideal.span {e v,e w} := by
  classical
  have mem (v : V) : e v ∈ I := by rw [span]; exact Ideal.subset_span (Set.mem_range_self v)
  have pick {J : Ideal R} (miss : ¬ I ≤ J) : ∃ v, e v ∉ J := by
    by_contra! h
    apply miss
    rw [span]
    exact Ideal.span_le.mpr (by rintro _ ⟨v,rfl⟩; exact h v)
  by_cases bot : I = ⊥
  · let v := Classical.choice (inferInstance : Nonempty V)
    refine ⟨v,v,le_antisymm (by rw [bot]; exact bot_le) ?_⟩
    simpa only [Set.insert_eq_of_mem (Set.mem_singleton (e v))] using
      (Ideal.span_singleton_le_iff_mem I).mpr (mem v)
  have proper : ¬ I ≤ maximalIdeal R * I := by
    intro sub
    apply bot
    apply le_bot_iff.mp
    apply Submodule.le_of_le_smul_of_le_jacobson_bot fg (maximalIdeal_le_jacobson (⊥ : Ideal R))
    simpa only [bot_sup_eq,Ideal.smul_eq_mul] using sub
  obtain ⟨v,hv⟩ := pick proper
  by_cases pr : I.IsPrincipal
  · obtain ⟨a,generator⟩ := pr
    have gen : I = Ideal.span {a} := generator
    have ha : a ∈ I := by rw [gen]; exact Ideal.mem_span_singleton_self a
    obtain ⟨c,eqn⟩ := Ideal.mem_span_singleton.mp (gen ▸ mem v)
    have unit : IsUnit c := notMem_maximalIdeal.mp (fun hc => hv (by
      simpa only [eqn, mul_comm a c] using (Ideal.mul_mem_mul hc ha)))
    let J : Ideal R := Ideal.span {e v}
    have hJ : e v ∈ J := Ideal.mem_span_singleton_self _
    have aJ : a ∈ J := (J.unit_mul_mem_iff_mem unit).mp (by rw [mul_comm c a,← eqn]; exact hJ)
    have eq : I = J := le_antisymm (gen.le.trans ((Ideal.span_singleton_le_iff_mem J).mpr aJ))
      ((Ideal.span_singleton_le_iff_mem I).mpr (mem v))
    exact ⟨v,v,by simpa only [Set.insert_eq_of_mem (Set.mem_singleton (e v)),J] using eq⟩
  · obtain ⟨w,hw⟩ := pick (localBase_not_le_one_generator fg pr (mem v))
    exact ⟨v,w,(localBase_pair_generates_iff fg pr two (mem v) (mem w)).2 ⟨hv,hw⟩⟩

/-- The actual locus at which two generators suffice for the complete base
ideal is open. Locally these generators are two original global sections. -/
theorem isOpen_completeBase_twoGenerated {X : Scheme.{u}} [IsLocallyNoetherian X]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] :
    IsOpen {x : X | ∃ a b : X.presheaf.stalk x,
      AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x = Ideal.span {a,b}} := by
  classical
  let I := fixedCompleteBaseIdeal A
  let E (v w : Γ(A,⊤)) := zeroScheme X A v ⊔ zeroScheme X A w
  have incl (v w : Γ(A,⊤)) : E v w ≤ I := sup_le
    (le_iSup (fun z : Γ(A,⊤) => zeroScheme X A z) v) (le_iSup (fun z : Γ(A,⊤) => zeroScheme X A z) w)
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let f := pairFrameAt A x
  let coeff (v : Γ(A,⊤)) := pairFrameGerm A f.chart f.equiv x f.mem v
  let J := AlgebraicGeometry.IdealSheafData.stalk I x
  have span : J = Ideal.span (Set.range coeff) :=
    Stacks.Chow.BertiniChain.stalk_familyCut_eq_span A (id : Γ(A,⊤) → Γ(A,⊤)) x f.chart f.mem f.equiv
  have pairStalk (v w : Γ(A,⊤)) (y : X) (f : PairAffineFrame A y) :
      AlgebraicGeometry.IdealSheafData.stalk (E v w) y =
        Ideal.span {pairFrameGerm A f.chart f.equiv y f.mem v,pairFrameGerm A f.chart f.equiv y f.mem w} := by
    change AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A v ⊔ zeroScheme X A w) y = _
    rw [AlgebraicGeometry.IdealSheafData.stalk_sup,
      Stacks.Divisors.stalk_zeroScheme_eq_span_germ A v f.chart f.equiv _ rfl y f.mem,
      Stacks.Divisors.stalk_zeroScheme_eq_span_germ A w f.chart f.equiv _ rfl y f.mem,Ideal.span_insert] <;> rfl
  letI : IsNoetherianRing (X.presheaf.stalk x) := inferInstance
  obtain ⟨v,w,pair⟩ := pairFromSpanningFamily coeff J (Ideal.fg_of_isNoetherianRing J) span hx
  let U := {y : X | AlgebraicGeometry.IdealSheafData.stalk (E v w) y = AlgebraicGeometry.IdealSheafData.stalk I y}
  refine ⟨U,?_,isOpen_equalBaseStalks (E v w) I (incl v w), (pairStalk v w x f).trans pair.symm⟩
  intro y hy
  exact ⟨_,_,hy.symm.trans (pairStalk v w y (pairFrameAt A y))⟩

/-- Either there are only finitely many base stalks needing more than two
generators, or an integral closed curve consists entirely of such points. -/
theorem nonTwoGeneratedBase_finite_or_integralCurve {X : Scheme.{u}} [IsNoetherian X]
    {d : ℕ} (dim : topologicalKrullDim X ≤ d)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] :
    let bad := {x : X | ¬ ∃ a b : X.presheaf.stalk x,
      AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x = Ideal.span {a,b}}
    bad.Finite ∨ ∃ C : X.IdealSheafData, IsIntegral C.subscheme ∧
      topologicalKrullDim C.subscheme = 1 ∧ (C.support : Set X) ⊆ bad := by
  classical
  letI : IsLocallyNoetherian X := (inferInstance : AlgebraicGeometry.IsNoetherian X).toIsLocallyNoetherian
  intro bad
  by_cases finite : bad.Finite
  · exact Or.inl finite
  · exact Or.inr (exists_integralClosedCurve_in_infiniteClosed dim (isOpen_completeBase_twoGenerated A).isClosed_compl finite)

/-- Two generators at the closed points of the support suffice on a
quasi-compact scheme. The chosen pair may differ from point to point. -/
theorem baseIdeal_twoGenerated_of_closed {X : Scheme.{u}} [CompactSpace X]
    (I : X.IdealSheafData)
    (atClosed : ∀ y ∈ I.support, IsClosed ({y} : Set X) → ∃ a b : X.presheaf.stalk y,
      AlgebraicGeometry.IdealSheafData.stalk I y = Ideal.span {a, b}) :
    ∀ x ∈ I.support, ∃ a b : X.presheaf.stalk x,
      AlgebraicGeometry.IdealSheafData.stalk I x = Ideal.span {a, b} := by
  intro x hx
  have nonempty : (closure ({x} : Set X)).Nonempty := ⟨x, subset_closure rfl⟩
  obtain ⟨y, hy, closed⟩ := isClosed_closure.exists_closed_singleton nonempty
  have h : x ⤳ y := specializes_iff_mem_closure.mpr hy
  have incl : closure ({x} : Set X) ⊆ (I.support : Set X) :=
    closure_minimal (Set.singleton_subset_iff.mpr hx) I.support.isClosed
  obtain ⟨a, b, pair⟩ := atClosed y (incl hy) closed
  let r := (X.presheaf.stalkSpecializes h).hom
  refine ⟨r a, r b, ?_⟩
  rw [idealStalk_generization I h, pair, Ideal.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton, r]

/-- Under the original threefold hypotheses, failure of anticanonical
generation forces a closed point of the actual base ideal where two local
equations do not suffice. -/
theorem anticanonicalFailure_hasClosedNonTwoGeneratedStalk
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) →
    ∃ x : X, x ∈ (fixedCompleteBaseIdeal A).support ∧ IsClosed ({x} : Set X) ∧
      ¬ ∃ a b : X.presheaf.stalk x,
        AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x = Ideal.span {a, b} := by
  let A := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rank index failure => ?_
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  classical
  by_contra none
  apply failure
  apply anticanonicalGeneration_of_twoGenerated_originalBase s dim ample rank index
  apply baseIdeal_twoGenerated_of_closed
  intro x hx closed
  by_contra missing
  exact none ⟨x, hx, closed, missing⟩

end FanoThreefolds.PanelE
