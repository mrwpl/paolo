import FanoThreefolds.NativeGenusBoundConicSmall
import FanoThreefolds.NativeGenusBoundConicStrict
import FanoThreefolds.NativeGenusBoundNefCut

/-! Choose the exceptional order at which the original residual
space of sections first has a nonzero restriction. The bound is
the intersection with the square of the generated polarization. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag Point LowGenus

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance maximalTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {n : ℕ}

set_option maxHeartbeats 450000 in
theorem restriction_rank [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (M : X.Modules) [im : Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] :
    sections q (pointLineClass M) ≤ sections q (pointLineClass M - picardClass D) +
      (Module.finrank k (LinearMap.range (recognitionRestriction q M D.subschemeι)) : ℤ) := by
  let a := pointLineClass M
  let L := picardRep (a - picardClass D)
  letI il : Stacks.Ample.IsInvertibleModule X L := isInvertible_picardRep _
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q M
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q L
  letI : FiniteDimensional k (globalSectionsOverField k q M) := recognitionSectionsFinite q M
  letI : FiniteDimensional k (globalSectionsOverField k q L) := recognitionSectionsFinite q L
  have cl : pointLineClass L = a - picardClass D := picardClass_picardRep _
  have eq : pointLineClass L + picardClass D = pointLineClass M := by
    rw [cl,sub_add_cancel]
  obtain ⟨e⟩ := (X.picardClass_eq_iff _ _ _ _).mp
    ((Stacks.SheafOfModules.picardClass_schemeTensor X L (divisorSheaf D) il
      (Stacks.Divisors.isInvertible_invertibleSheaf_picard D)).trans eq)
  let f := (globalSectionsOverFieldMap k q (fixedResidualMultiply L D ≫ e.hom)).hom
  let R := recognitionRestriction q M D.subschemeι
  have inc : LinearMap.ker R ≤ LinearMap.range f := by
    intro x hx
    have van : R x = 0 := LinearMap.mem_ker.mp hx
    have fac : pullbackGlobalSections D.subschemeι M x = 0 :=
      (pullbackGlobalSections_eq_pullbackSectionTop D.subschemeι M x).trans van
    have mem := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X M x D.subschemeι).mp fac
    rw [factorsThrough_ideal_iff_ideal_le_ker,D.ker_subschemeι] at mem
    exact (divide_cartier L M D e).2 x mem
  have left : sections q a = (Module.finrank k (globalSectionsOverField k q M) : ℤ) :=
    sections_global q M im
  have right : sections q (a - picardClass D) =
      (Module.finrank k (globalSectionsOverField k q L) : ℤ) :=
    (congrArg (sections q) cl.symm).trans (sections_global q L il)
  have ker := (Submodule.finrank_mono inc).trans f.finrank_range_le
  have rk : Module.finrank k (LinearMap.range R) + Module.finrank k (LinearMap.ker R) =
      Module.finrank k (globalSectionsOverField k q M) := R.finrank_range_add_finrank_ker
  change sections q a ≤ sections q (a - picardClass D) + (Module.finrank k (LinearMap.range R) : ℤ)
  rw [left,right]
  omega

theorem restriction_surjective [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (gap : sections q (pointLineClass M - picardClass D) +
      sections (D.subschemeι ≫ q) (schemePullbackClassHom D.subschemeι (pointLineClass M)) ≤
        sections q (pointLineClass M)) :
    Function.Surjective (recognitionRestriction q M D.subschemeι) := by
  let N := (Scheme.Modules.pullback D.subschemeι).obj M
  letI iN : Stacks.Ample.IsInvertibleModule D.subscheme N := isInvertible_pullbackObj _ _
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (D.subschemeι ≫ q) N
  letI : FiniteDimensional k (globalSectionsOverField k (D.subschemeι ≫ q) N) :=
    recognitionSectionsFinite _ N
  have cls : schemePullbackClassHom D.subschemeι (pointLineClass M) = pointLineClass N :=
    DelPezzo.CubicPicard.pullbackClass_of_iso D.subschemeι M N _ iN (Iso.refl _)
  have eq : sections (D.subschemeι ≫ q) (pointLineClass N) =
      (Module.finrank k (globalSectionsOverField k (D.subschemeι ≫ q) N) : ℤ) :=
    sections_global _ N iN
  rw [cls,eq] at gap
  let R := recognitionRestriction q M D.subschemeι
  have lower := restriction_rank q M D
  have bound : Module.finrank k (globalSectionsOverField k (D.subschemeι ≫ q) N) ≤
      Module.finrank k (LinearMap.range R) := by
    unfold R
    omega
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (le_antisymm (LinearMap.range R).finrank_le bound))

private theorem live_restriction [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (gap : sections q (pointLineClass M - picardClass D) < sections q (pointLineClass M)) :
    ∃ t : Γ(M,⊤), t ≠ 0 ∧ pullbackGlobalSections D.subschemeι M t ≠ 0 := by
  let R := recognitionRestriction q M D.subschemeι
  have lower := restriction_rank q M D
  have pos : 0 < Module.finrank k (LinearMap.range R) := by unfold R; omega
  letI : Nontrivial (LinearMap.range R) := Module.nontrivial_of_finrank_pos (R := k) pos
  obtain ⟨w,nw⟩ := exists_ne (0 : LinearMap.range R)
  obtain ⟨t,ht⟩ := w.property
  have ne : R t ≠ 0 := fun h => nw (Subtype.ext (ht.symm.trans h))
  exact ⟨t, fun zero => ne ((congrArg R zero).trans (map_zero R)),
    (pullbackGlobalSections_eq_pullbackSectionTop D.subschemeι M t).trans_ne ne⟩

theorem generated_nef (q : X ⟶ Spec (.of k)) [IsProper q] (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (gen : GeneratesStalks (id : Γ(M,⊤) → Γ(M,⊤))) :
    MMP.Mori.IsNef k q M := by
  refine Movable.nef_of_ideals q M ?_
  intro I hi d
  letI := hi
  by_contra! neg
  let z := genericPoint I.subscheme
  obtain ⟨t,unit⟩ := exists_mem_nvCover_of_generatesStalks (id : Γ(M,⊤) → Γ(M,⊤)) gen (I.subschemeι z)
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M t _).mp unit
    (Movable.negative_in_zero (I.subschemeι ≫ q) d.le I.subschemeι M neg t z)

private theorem last_order (a : ℕ → ℤ) (v : ℤ) (pos : 0 < a 2)
    (bound : ∀ r : ℕ, 0 < a r → 0 ≤ v-2-4*(r : ℤ)) :
    ∃ r : ℕ, 2 ≤ r ∧ a 2 ≤ a r ∧ a (r+1) < a r := by
  classical
  let P : ℕ → Prop := fun r => a 2 ≤ a r
  have cap (r : ℕ) (h : P r) : r ≤ v.toNat := by
    have b := bound r (pos.trans_le h)
    omega
  let r := Nat.findGreatest P v.toNat
  have yes : P 2 := le_rfl
  have high : 2 ≤ r := Nat.le_findGreatest (cap 2 yes) yes
  have ok : a 2 ≤ a r := Nat.findGreatest_spec (cap 2 yes) yes
  refine ⟨r,high,ok,?_⟩
  by_contra! ge
  have step : P (r+1) := ok.trans ge
  exact Nat.findGreatest_is_greatest (show Nat.findGreatest P v.toNat < r+1 from Nat.lt_succ_self r)
    (cap (r+1) step) step

private theorem maximal_order [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (vx : IsProjectiveVariety k q) (d : topologicalKrullDim X = 3)
    (H E : X.picardGroup) {v : ℤ} (c : Cubics q d H E v)
    (nef : MMP.Mori.IsNef k q (picardRep (H-E)))
    (pos : 0 < sections q (H-(2 : ℤ) • E)) :
    ∃ r : ℕ, 2 ≤ r ∧ sections q (H-(2 : ℤ) • E) ≤ sections q (H-(r : ℤ) • E) ∧
      sections q (H-(r : ℤ) • E-E) < sections q (H-(r : ℤ) • E) := by
  let a : ℕ → ℤ := fun r => sections q (H-(r : ℤ) • E)
  have bound (r : ℕ) (h : 0 < a r) : 0 ≤ v-2-4*(r : ℤ) := by
    have h₁ := nef_square_effective q vx d (H-(r : ℤ) • E) (H-E) h nef
    have h₂ := rotate_product q d (H-(r : ℤ) • E) (H-E) (H-E)
    exact h₁.trans_eq (h₂.trans (c.residual r).1)
  obtain ⟨r,hr,first,drop⟩ := last_order a v pos bound
  refine ⟨r,hr,first,?_⟩
  unfold a at drop
  rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,← sub_sub] at drop
  exact drop

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 650000 in
/-- Keep at least the dimension of the entire double-conic system,
remove the common exceptional component, and choose an integral member. -/
theorem ConicProjection.maximal_member
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (I : Y.IdealSheafData) (di : topologicalKrullDim I.subscheme ≤ 1)
    (h : ConicProjection s dy I n) :
    let f := blowUpToBase I
    let q := f ≫ s
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let E := picardClass (exceptionalIdeal I)
    ∃ r : ℕ, 2 ≤ r ∧ sections q (H-(2 : ℤ) • E) ≤ sections q (H-(r : ℤ) • E) ∧
      ∃ (D : (blowUp I).IdealSheafData) (cart : IsEffectiveCartierDivisor D),
        letI := cart
        IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 2 ∧
          picardClass D = H-(r : ℤ) • E := by
  obtain ⟨nz,vx,sm,dx,cls,_,data,c,lower,cost,sys⟩ := h
  let f := blowUpToBase I
  let q := f ≫ s
  let J := exceptionalIdeal I
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp I) := vx.toIsVariety.toIsIntegral
  letI : IsIso (blowUpToBase I).c := isIso_c_blowUpToBase_of_isNormal I nz
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let L := sheafDual (canonicalBundle s)
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  letI : Stacks.Ample.IsInvertibleModule (blowUp I) A := PanelG.threefoldAnticanonicalInvertible q dx
  letI : IsEffectiveCartierDivisor J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  let H := schemePullbackClassHom f (pointLineClass L)
  let E := picardClass J
  have nef : MMP.Mori.IsNef k q (picardRep (H-E)) := by
    let T := picardRep (H-E)
    letI : Stacks.Ample.IsInvertibleModule (blowUp I) T := isInvertible_picardRep _
    have eq : pointLineClass A = pointLineClass T := cls.trans (picardClass_picardRep _).symm
    obtain ⟨e⟩ := ((blowUp I).picardClass_eq_iff A T _ _).mp eq
    exact generated_nef q T (ProjectionSystem.transport q dx e sys).1
  have pos : 0 < sections q (H-(2 : ℤ) • E) := by
    change (n : ℤ)+4 ≤ sections q (H-E) at lower
    change sections q (H-E) ≤ sections q (H-(2 : ℤ) • E) + 6 at cost
    omega
  obtain ⟨r,hr,keep,drop⟩ := maximal_order q vx dx H E c nef pos
  let M := picardRep (H-(r : ℤ) • E)
  letI : Stacks.Ample.IsInvertibleModule (blowUp I) M := isInvertible_picardRep _
  have cl : pointLineClass M = H-(r : ℤ) • E := picardClass_picardRep _
  rw [← cl] at drop
  obtain ⟨t,nt,live⟩ := live_restriction q M J drop
  obtain ⟨e⟩ := residual_iso f J L r M cl
  obtain ⟨surf,_⟩ := data
  letI : IsIntegral (exceptionalIdeal I).subscheme := surf.1.toIsVariety.toIsIntegral
  let a := Stacks.SheafOfModules.sectionsOfTop M t
  have val : a.eval (op ⊤) = t := Stacks.SheafOfModules.sectionsOfTop_eval_top M t
  let D := zeroScheme (blowUp I) M (a.eval (op ⊤))
  have na := val.trans_ne nt
  letI cart : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_zeroScheme_of_ne_zero M _ na
  have reg := isRegularSection_of_eval_top_ne_zero M a na
  have dClass : picardClass D = pointLineClass M := ((blowUp I).picardClass_eq_iff _ _ _ _).2
    ⟨(invertibleSheafIsoZeroSchemeOfIsRegularSection M a reg).symm⟩
  have visible : pullbackGlobalSections J.subschemeι M (a.eval (op ⊤)) ≠ 0 := by rw [val]; exact live
  obtain ⟨intD,dimD⟩ := strict_prime s dy v I di dx surf.2.2 M r e _ na visible
  exact ⟨r,hr,keep,D,cart,intD,dimD,dClass.trans cl⟩

end FanoThreefolds.PanelE.GenusBound.Conic
