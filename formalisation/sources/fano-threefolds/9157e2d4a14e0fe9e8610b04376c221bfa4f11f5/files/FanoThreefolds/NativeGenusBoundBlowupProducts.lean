import FanoThreefolds.NativeGenusBoundStrictTransform
import FanoThreefolds.NativeGenusBoundMixedRestriction
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DelPezzo (IsSmoothProjectiveIntegralSurface)
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Section

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X]

/-- The original field dimension is unchanged, by the isomorphism on
the common nonempty open complement of the centre. -/
theorem blowup_dimension (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (I : X.IdealSheafData) (nz : I ≠ ⊥) :
    topologicalKrullDim (blowUp I) = topologicalKrullDim X := by
  letI : IsIntegral (blowUp I) := isIntegral_blowUp I nz
  let U : X.Opens := ⟨I.supportᶜ,I.support.isClosed.isOpen_compl⟩
  let p := blowUpToBase I
  let V := p ⁻¹ᵁ U
  letI : IsIso (p ∣_ U) := isIso_blowUp_restrict_compl_support I
  let x : U := ⟨_root_.genericPoint X,genericPoint_notMem_supportSet I nz⟩
  let y : V := inv (p ∣_ U) x
  rw [topologicalKrullDim_eq_of_isOpen k (blowUp I) (p ≫ s) _ V.isOpen ⟨y.1,y.2⟩,
    topologicalKrullDim_eq_of_isOpen k X s _ U.isOpen ⟨x.1,x.2⟩]
  exact IsHomeomorph.topologicalKrullDim_eq _ (p ∣_ U).homeomorph.isHomeomorph

/-- Evaluation of the threefold intersection pairing against the
strict transform. Both inputs to the surface pairing are restrictions
of actual line bundle classes on the blowup. -/
theorem blowup_restriction [CharZero k]
    (s : X ⟶ Spec (.of k)) [IsProper s] [Smooth s] (hd : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [ec : IsEffectiveCartierDivisor D]
    (surf : IsSmoothProjectiveIntegralSurface (D.subschemeι ≫ s))
    (I : X.IdealSheafData) (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (centre : (C.subschemeι ≫ D.subschemeι).ker = I)
    (sm : Smooth (C.subschemeι ≫ D.subschemeι ≫ s)) :
    ∃ (dy : topologicalKrullDim (blowUp I) = 3) (j : D.subscheme ⟶ blowUp I),
      IsClosedImmersion j ∧ j ≫ blowUpToBase I = D.subschemeι ∧
      (exceptionalIdeal I).comap j = C ∧
      let E := picardClass (exceptionalIdeal I)
      let A := schemePullbackClassHom (blowUpToBase I) (picardClass D) - E
      let P := picardIntersection k (blowUpToBase I ≫ s) (𝟙 (blowUp I)) 3 dy.le
      let B := DelPezzo.CubicPicard.form (D.subschemeι ≫ s) surf
      ∀ a b : (blowUp I).picardGroup,
        P ![A,a,b] = B (schemePullbackClassHom j a) (schemePullbackClassHom j b) := by
  letI : IsIntegral D.subscheme := surf.1.toIsVariety.toIsIntegral
  letI : Smooth (D.subschemeι ≫ s) := surf.2.1
  have le : D ≤ I := (Scheme.IdealSheafData.ker_subschemeι D).ge.trans
    ((Scheme.Hom.le_ker_comp C.subschemeι D.subschemeι).trans centre.le)
  have nz : I ≠ ⊥ := fun eq => ne_bot_of_isEffectiveCartierDivisor ec
    (bot_unique (le.trans eq.le))
  have dy := (blowup_dimension s I nz).trans hd
  obtain ⟨j,closed,tri,exc,_,ef,cls,_⟩ := lifted_member s D I C centre sm
  letI : IsClosedImmersion j := closed
  letI : IsEffectiveCartierDivisor j.ker := ef
  have face : j ≫ blowUpToBase I ≫ s = D.subschemeι ≫ s := by rw [← Category.assoc,tri]
  refine ⟨dy,j,closed,tri,exc,fun a b => ?_⟩
  have cut := cartier_pair (blowUpToBase I ≫ s) dy (D.subschemeι ≫ s) surf j face j.ker rfl a b
  rw [cls] at cut
  exact cut

/-- Mixed products of the strict transform A, exceptional divisor E
and pulled-back root M. The expressions on the right are all intrinsic
pairings on the original member, including the class of the marked curve. -/
theorem blowup_products [CharZero k]
    (s : X ⟶ Spec (.of k)) [IsProper s] [Smooth s] (hd : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (surf : IsSmoothProjectiveIntegralSurface (D.subschemeι ≫ s))
    (I : X.IdealSheafData) (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (centre : (C.subschemeι ≫ D.subschemeι).ker = I)
    (sm : Smooth (C.subschemeι ≫ D.subschemeι ≫ s))
    (a : X.picardGroup) (i : ℤ) (coeff : picardClass D = i • a) :
    ∃ dy : topologicalKrullDim (blowUp I) = 3,
      let E := picardClass (exceptionalIdeal I)
      let M := schemePullbackClassHom (blowUpToBase I) a
      let A := i • M - E
      let P := picardIntersection k (blowUpToBase I ≫ s) (𝟙 (blowUp I)) 3 dy.le
      let B := DelPezzo.CubicPicard.form (D.subschemeι ≫ s) surf
      let h := schemePullbackClassHom D.subschemeι a
      let c := picardClass C
      let b := i • h - c
      P ![A,A,A] = B b b ∧ P ![A,A,E] = B b c ∧ P ![A,E,E] = B c c ∧
        P ![A,A,M] = B b h ∧ P ![A,M,M] = B h h := by
  obtain ⟨dy,j,_,tri,exc,formula⟩ := blowup_restriction s hd D surf I C centre sm
  let p := schemePullbackClassHom (blowUpToBase I)
  let E := picardClass (exceptionalIdeal I)
  let M := p a
  let A := i • M - E
  let r := schemePullbackClassHom j
  let h := schemePullbackClassHom D.subschemeι a
  let c := picardClass C
  let b := i • h - c
  let P := picardIntersection k (blowUpToBase I ≫ s) (𝟙 (blowUp I)) 3 dy.le
  let B := DelPezzo.CubicPicard.form (D.subschemeι ≫ s) surf
  obtain ⟨he,hp,_⟩ := lift_classes D.subschemeι I C j tri exc
  have em : r M = h := hp a
  have ee : r E = c := he
  have ea : r A = b := by
    change r (i • M - E) = i • h - c
    rw [map_sub,map_zsmul,em,ee]
  have formula' (u v : (blowUp I).picardGroup) : P ![A,u,v] = B (r u) (r v) := by
    have eq := formula u v
    change P ![p (picardClass D) - E,u,v] = _ at eq
    rw [coeff,map_zsmul] at eq
    exact eq
  refine ⟨dy,?_,?_,?_,?_,?_⟩
  · exact (formula' A A).trans (by rw [ea])
  · exact (formula' A E).trans (by rw [ea,ee])
  · exact (formula' E E).trans (by rw [ee])
  · exact (formula' A M).trans (by rw [ea,em])
  · exact (formula' M M).trans (by rw [em])

end FanoThreefolds.PanelE.GenusBound.Section
