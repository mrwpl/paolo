import FanoThreefolds.PanelEGenusTwoRegularTriple
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniChainDefs
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal
import Mathlib.Order.SupIndep

section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Chow.BertiniChain
universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Kernel composition on abstract closed immersions. All three schemes and all
three ideals are parameters, so this calculation does not reduce a zero-scheme. -/
private theorem kernel_three_original_equations {X S C T : Scheme.{u}}
    (i : S ⟶ X) [IsClosedImmersion i] (j : C ⟶ S) [IsClosedImmersion j] (g : T ⟶ C)
    (I J K : X.IdealSheafData) (hi : i.ker = I) (hj : j.ker = J.comap i)
    (hg : g.ker = K.comap (j ≫ i)) :
    (g ≫ j ≫ i).ker = (I ⊔ J) ⊔ K := by
  have ji : (j ≫ i).ker = J ⊔ I := by
    rw [Scheme.Hom.ker_comp,hj,Stacks.IdealSheaf.map_comap_of_isClosedImmersion,hi]
  rw [Scheme.Hom.ker_comp,hg,Stacks.IdealSheaf.map_comap_of_isClosedImmersion,ji]
  ac_rfl

/-- Apply the kernel identity to three actual subscheme inclusions while their ideals
are still abstract parameters. This keeps inference away from their presentations by sections. -/
private theorem kernel_three_subschemes {X : Scheme.{u}} (D J K F : X.IdealSheafData)
    (C : D.subscheme.IdealSheafData) (T : C.subscheme.IdealSheafData)
    (eC : C = J.comap D.subschemeι)
    (eT : T = K.comap (C.subschemeι ≫ D.subschemeι))
    (summed : (D ⊔ J) ⊔ K = F) :
    (T.subschemeι ≫ C.subschemeι ≫ D.subschemeι).ker = F := by
  let i : D.subscheme ⟶ X := D.subschemeι
  let j : C.subscheme ⟶ D.subscheme := C.subschemeι
  let g : T.subscheme ⟶ C.subscheme := T.subschemeι
  have closedI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion D.subschemeι)
  have closedJ : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion C.subschemeι)
  have hi : i.ker = D := D.ker_subschemeι
  have hj0 : j.ker = C := C.ker_subschemeι
  have hg0 : g.ker = T := T.ker_subschemeι
  have hj : j.ker = J.comap i := @Eq.trans D.subscheme.IdealSheafData j.ker C (J.comap i) hj0 eC
  have hg : g.ker = K.comap (j ≫ i) :=
    @Eq.trans C.subscheme.IdealSheafData g.ker T (K.comap (j ≫ i)) hg0 eT
  have kernel := @kernel_three_original_equations X D.subscheme C.subscheme T.subscheme
    i closedI j closedJ g D J K hi hj hg
  exact @Eq.trans X.IdealSheafData (g ≫ j ≫ i).ker ((D ⊔ J) ⊔ K) F kernel summed

private theorem original_three_sup {X : Scheme.{u}} (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (t b v : Γ(A,⊤)) :
    (zeroScheme X A t ⊔ zeroScheme X A b) ⊔ zeroScheme X A v = familyCut A ![t,b,v] := by
  rw [familyCut,iSup_fin_three] <;> rfl

/-- Package the finite scheme and its structure map while all three ideals are parameters.
Their particular presentations as zero schemes do not occur in this argument. -/
private theorem lengthTwo_from_idealFlag {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (sections : Fin 3 → Γ(A,⊤)) (D J K : X.IdealSheafData)
    (C : D.subscheme.IdealSheafData) (T : C.subscheme.IdealSheafData)
    (p : T.subscheme ⟶ Spec (.of k)) (eC : C = J.comap D.subschemeι)
    (eT : T = K.comap (C.subschemeι ≫ D.subschemeι))
    (sum : (D ⊔ J) ⊔ K = familyCut A sections)
    (overField : (T.subschemeι ≫ C.subschemeι ≫ D.subschemeι) ≫ s = p)
    (finite : IsFinite p) (rank : Module.finrank k
      (cohomologyOverField k p (SheafOfModules.unit T.subscheme.ringCatSheaf) 0) = 2) :
    ∃ (v : Fin 3 → Γ(A,⊤)) (Y : Scheme.{u}) (r : Y ⟶ X), IsClosedImmersion r ∧
      r.ker = familyCut A v ∧ IsFinite (r ≫ s) ∧
      Module.finrank k (cohomologyOverField k (r ≫ s) (SheafOfModules.unit Y.ringCatSheaf) 0) = 2 := by
  subst p
  have kernel := @kernel_three_subschemes X D J K (familyCut A sections) C T eC eT sum
  refine ⟨sections, T.subscheme, T.subschemeι ≫ C.subschemeι ≫ D.subschemeι, ?_⟩
  exact ⟨inferInstance, kernel, finite, rank⟩

set_option maxHeartbeats 650000 in
/-- The complete anticanonical system of a genus-two prime Fano threefold has an actual
three-section subsystem whose common scheme-theoretic zero set has length two. -/
theorem anticanonical_exists_familyCut_lengthTwo {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ B : X.picardGroup, X.picardClass A a = r • B} 1 →
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
    ∃ (sections : Fin 3 → Γ(A,⊤)) (T : Scheme.{u}) (r : T ⟶ X), IsClosedImmersion r ∧
      r.ker = familyCut A sections ∧ IsFinite (r ≫ s) ∧
      Module.finrank k (cohomologyOverField k (r ≫ s) (SheafOfModules.unit T.ringCatSheaf) 0) = 2 := by
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index volume => ?_
  obtain ⟨t,b,v,_,tower⟩ :=
    @anticanonical_exists_lengthTwo_triple k _ _ _ X s _ _ dim ample rho index volume
  -- Reuse each local definition from the checked producer without descending into its value.
  extract_lets -descend -merge D i G z C j L y T p at tower
  obtain ⟨_,_,finite,rank⟩ := tower
  letI invG : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i A
  letI invL : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj j G
  let f := t.eval (op ⊤)
  let J : X.IdealSheafData := zeroScheme X A b
  let K : X.IdealSheafData := zeroScheme X A v
  let sections : Fin 3 → Γ(A,⊤) := ![f,b,v]
  have eC : C = J.comap D.subschemeι :=
    (congrArg (zeroScheme D.subscheme G) (Stacks.SheafOfModules.sectionsOfTop_eval_top G _)).trans
      (Stacks.Divisors.zeroScheme_pullback i A b)
  have eT : T = K.comap (C.subschemeι ≫ D.subschemeι) :=
    (congrArg (zeroScheme C.subscheme L) (Stacks.SheafOfModules.sectionsOfTop_eval_top L _)).trans
      ((Stacks.Divisors.zeroScheme_pullback j G _).trans
        ((congrArg (fun I => I.comap j) (Stacks.Divisors.zeroScheme_pullback i A v)).trans
          (K.comap_comp j i).symm))
  have sum : (D ⊔ J) ⊔ K = familyCut A sections := @original_three_sup X A invA f b v
  have overField : (T.subschemeι ≫ C.subschemeι ≫ D.subschemeι) ≫ s = p := by
    simp only [p, j, i, Category.assoc]
  exact @lengthTwo_from_idealFlag k _ X s A invA sections D J K C T p eC eT sum overField finite rank

end FanoThreefolds.PanelE

end
