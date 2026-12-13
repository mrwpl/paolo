import FanoThreefolds.PanelEResidualAdjunction
import FanoThreefolds.PanelGIntersectionRestriction
import StacksFrontier.Topology.Dimension.ClosedSubsetDimension

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance (S : Scheme.{u}) : MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- An integral member of a surface line bundle of nonnegative square has
nonnegative intersection with every integral curve, including that member itself. -/
theorem integralMember_nonnegative_on_curves {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p] (d : topologicalKrullDim S = 2)
    (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] (z : M.sections)
    (reg : IsRegularSection _ _ z) (nonneg : 0 ≤ selfIntersectionNumber k p (𝟙 S) 2 d.le M) :
    let C := zeroScheme S M (z.eval (op ⊤))
    IsIntegral C.subscheme → topologicalKrullDim C.subscheme = 1 →
    ∀ P : S.IdealSheafData, IsIntegral P.subscheme → ∀ dimP : topologicalKrullDim P.subscheme = 1,
      0 ≤ intersectionNumber k p P.subschemeι 1 dimP.le (fun _ => M) := by
  intro C intC dc P intP dp
  letI := intC
  letI := intP
  letI cart : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection S M z).2 reg
  let v := z.eval (op ⊤)
  let j := P.subschemeι
  let L := (Scheme.Modules.pullback j).obj M
  letI : Stacks.Ample.IsInvertibleModule P.subscheme L := isInvertible_pullbackObj j M
  by_cases hz : pullbackGlobalSections j M v = 0
  · have le : C ≤ P := by
      have factor := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme S M v j).1 hz
      simpa only [j, P.ker_subschemeι] using (factorsThrough_ideal_iff_ideal_le_ker C j).1 factor
    let f := Scheme.IdealSheafData.inclusion le
    have triangle : f ≫ C.subschemeι = P.subschemeι := Scheme.IdealSheafData.inclusion_subschemeι le
    letI : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.inclusion le))
    have full : Set.range f.base = Set.univ := by
      by_contra proper
      have lt := topologicalKrullDim_lt_of_isClosed_ne_univ f.isClosedEmbedding.isClosed_range proper
        (by rw [dc]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 1))
      rw [topologicalKrullDim_range_eq f, dp, dc] at lt
      exact lt_irrefl _ lt
    letI : Surjective f := ⟨Set.range_eq_univ.mp full⟩
    letI : IsIso f := isIso_of_isClosedImmersion_of_surjective f
    rw [PanelG.RegularCut.intersectionNumber_of_iso_over p C.subschemeι (asIso f) P.subschemeι
      triangle 1 dc.le dp.le (fun _ => M)]
    have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k p (𝟙 S) 1 d.le
      (fun _ => M) C dc.le ((Scheme.Modules.pullbackId S).app M ≪≫ invertibleSheafIsoZeroSchemeOfIsRegularSection M z reg)
    simp only [Category.comp_id] at cut
    exact nonneg.trans_eq cut
  · rw [intersectionNumber_one_eq_invertibleCurveDegree k p j dp.le M]
    let t := Stacks.SheafOfModules.sectionsOfTop L (pullbackGlobalSections j M v)
    exact invertibleCurveDegree_nonneg_of_eval_top_ne_zero k (j ≫ p) dp.le L t
      ((Stacks.SheafOfModules.sectionsOfTop_eval_top L _).trans_ne hz)

private theorem divisorSlice {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p] (d : topologicalKrullDim S = 2)
    (B : S.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor B] (db : topologicalKrullDim B.subscheme = 1)
    (N : S.Modules) [ni : Stacks.Ample.IsInvertibleModule S N] :
    picardIntersection k p (𝟙 S) 2 d.le ![Stacks.Divisors.picardClass B, S.picardClass N ni] =
      intersectionNumber k p B.subschemeι 1 db.le (fun _ => N) := by
  let L : Fin 2 → S.Modules := ![Stacks.Divisors.divisorSheaf B,N]
  letI inv (i : Fin 2) : Stacks.Ample.IsInvertibleModule S (L i) := by
    fin_cases i <;> dsimp [L] <;> infer_instance
  have cls : (fun i => S.picardClass (L i) (inv i)) = ![Stacks.Divisors.picardClass B,S.picardClass N ni] := by
    funext i; fin_cases i <;> rfl
  rw [← cls]
  refine (picardIntersection_picardClass k p (𝟙 S) 2 d.le L).trans ?_
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k p (𝟙 S) 1 d.le L B db.le
    ((Scheme.Modules.pullbackId S).app _)
  simp only [Category.comp_id] at cut
  exact cut.trans (intersectionNumber_eq_of_forall_iso k p B.subschemeι 1 db.le (fun i => L i.succ)
    (fun _ => N) (fun i => by fin_cases i; exact ⟨Iso.refl _⟩))

private theorem squareClass {k : Type u} [Field k] {S : Scheme.{u}} (p : S ⟶ Spec (.of k)) [IsProper p]
    (d : topologicalKrullDim S = 2) (N : S.Modules) [ni : Stacks.Ample.IsInvertibleModule S N] :
    picardIntersection k p (𝟙 S) 2 d.le ![S.picardClass N ni, S.picardClass N ni] =
      selfIntersectionNumber k p (𝟙 S) 2 d.le N := by
  have const : (![S.picardClass N ni,S.picardClass N ni] : Fin 2 → S.picardGroup) = fun _ => S.picardClass N ni := by
    funext i; fin_cases i <;> rfl
  rw [const]
  exact picardIntersection_picardClass k p (𝟙 S) 2 d.le (fun _ => N)

/-- Adding a nonempty effective Cartier divisor to a nef-on-curves residual line
to obtain an ample polarization strictly increases its self-intersection. The fixed
divisor may have repeated components and the integral surface may be singular. -/
theorem residual_square_lt_of_effective_difference {k : Type u} [Field k] {S : Scheme.{u}} [IsIntegral S]
    (p : S ⟶ Spec (.of k)) [IsProper p] (d : topologicalKrullDim S = 2)
    (G M : S.Modules) [gi : Stacks.Ample.IsInvertibleModule S G] [mi : Stacks.Ample.IsInvertibleModule S M]
    (amp : Scheme.Modules.IsAmple S G) (B : S.IdealSheafData)
    [eff : Stacks.Divisors.IsEffectiveCartierDivisor B] (support : (B.support : Set S).Nonempty)
    (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G)
    (nef : ∀ P : S.IdealSheafData, IsIntegral P.subscheme → ∀ dimP : topologicalKrullDim P.subscheme = 1,
      0 ≤ intersectionNumber k p P.subschemeι 1 dimP.le (fun _ => M)) :
    selfIntersectionNumber k p (𝟙 S) 2 d.le M < selfIntersectionNumber k p (𝟙 S) 2 d.le G := by
  classical
  letI : Nonempty B.subscheme := ⟨⟨_,support.choose_spec⟩⟩
  have db : topologicalKrullDim B.subscheme = 1 :=
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k p B eff (d := 1) d
  let F := (Scheme.Modules.pushforward B.subschemeι).obj (Stacks.Ample.unitModule B.subscheme)
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian S := ⟨⟩
  letI : F.IsCoherent := Stacks.Chow.isCoherent_pushforwardStructureSheaf B.subschemeι
  letI := finite_topDimIntegralSubscheme k p F
  letI := Fintype.ofFinite (TopDimIntegralSubscheme F)
  have dimF : topologicalKrullDim (_root_.SheafOfModules.supp F) = 1 := by
    change topologicalKrullDim (_root_.SheafOfModules.supp
      ((Scheme.Modules.pushforward B.subschemeι).obj (Stacks.Ample.unitModule B.subscheme))) = 1
    rw [Stacks.Chow.supp_pushforwardStructureSheaf, topologicalKrullDim_range_eq B.subschemeι, db]
  let b := Stacks.Divisors.picardClass B
  let m := S.picardClass M mi
  let g := S.picardClass G gi
  let pairing := picardIntersection k p (𝟙 S) 2 d.le
  have positive : 0 < pairing ![b,g] := (divisorSlice p d B db G).symm ▸
    intersectionNumber_pos k p B.subschemeι 1 db (fun _ => G) (fun _ => amp)
  have nonnegative : 0 ≤ pairing ![b,m] := by
    rw [show pairing ![b,m] = _ from divisorSlice p d B db M,
      intersectionNumber_eq_sum_topDimComponents k p B.subschemeι 1 db (fun _ => M), finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun W _ => mul_nonneg (sheafMultiplicity_genericPt_pos k p F W).le
      (nef W.1 W.property.1 (W.property.2.2.trans dimF))
  have split : b + m = g := (add_comm b m).trans <|
    (Stacks.SheafOfModules.picardClass_schemeTensor S M (Stacks.Divisors.divisorSheaf B) mi _).symm.trans
      ((S.picardClass_eq_iff _ _ _ _).2 ⟨e⟩)
  have eq₀ (x : S.picardGroup) : Function.update ![b,g] 0 x = ![x,g] := by
    funext i; fin_cases i <;> simp [Function.update]
  have eq₁ (x : S.picardGroup) : Function.update ![m,b] 1 x = ![m,x] := by
    funext i; fin_cases i <;> simp [Function.update]
  have a := pairing.map_update_add ![b,g] 0 b m
  have c := pairing.map_update_add ![m,b] 1 b m
  simp only [eq₀,split] at a
  simp only [eq₁,split] at c
  let sigma : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let v : Fin 2 → S.picardGroup := ![b,m]
  have perm := intersectionNumber_comp_perm k p (𝟙 S) 2 d.le (fun j => picardRep (v j)) sigma
  change pairing (fun j => v (sigma j)) = pairing ![b,m] at perm
  have swapped : (fun j => v (sigma j)) = ![m,b] := by
    funext j; fin_cases j <;> simp [v,sigma,Equiv.swap_apply_def]
  rw [swapped] at perm
  rw [← squareClass p d M, ← squareClass p d G]
  change pairing ![m,m] < pairing ![g,g]
  omega

end FanoThreefolds.PanelE
