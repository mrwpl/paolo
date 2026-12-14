import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.PicardGaloisInvariants
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Picard

universe u
namespace FanoThreefolds.PanelB.DegreeBound

/-- A specified *unique* geometric root descends over a rational point. Both
the specified root after pullback and its power over the smaller field are retained. -/
theorem geometric_picard_root_descends
    {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) [IsProper p] [GeometricallyIntegral p]
    (point : Spec (.of K) ⟶ Y) (point_over : point ≫ p = 𝟙 _)
    (m : ℤ) (a : ofScheme Y)
    (b : ofScheme (pullback p (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
    (root : m • b = schemePullbackClass (pullback.fst p _) a)
    (uniqueRoot : ∀ z, m • z = schemePullbackClass (pullback.fst p _) a → z = b) :
    ∃ v : ofScheme Y, m • v = a ∧ schemePullbackClass (pullback.fst p _) v = b := by
  let T := Over.mk p
  let pr := pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  have constants := isIso_globalSections_of_geometricallyIntegral K p
  letI : CompactSpace Y := (quasiCompact_iff_compactSpace p).1 inferInstance
  letI : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated p
  letI : CompactSpace T.left := inferInstanceAs (CompactSpace Y)
  letI : QuasiSeparatedSpace T.left := inferInstanceAs (QuasiSeparatedSpace Y)
  have fixed : b ∈ galoisFixedClasses K L T := by
    intro σ
    apply uniqueRoot
    let g := galoisTwist K L T σ
    exact ((schemePullbackClassHom g).map_zsmul m b).symm.trans
      ((congrArg (schemePullbackClass g) root).trans
        (schemePullbackClass_mem_galoisFixedClasses K L T a σ))
  obtain ⟨v, _, hv⟩ := surjOn_schemePullbackClass_galoisFixedClasses K L T constants point point_over fixed
  refine ⟨v, ?_, hv⟩
  apply injective_schemePullbackClass_of_globalSectionsIso (algebraMap K L) p constants
  exact ((schemePullbackClassHom pr).map_zsmul m v).trans
    ((congrArg (m • ·) hv).trans root)

/-- A generator of an infinite cyclic Picard group cannot acquire a unique geometric
root of order greater than one on a geometrically integral proper pointed scheme. -/
theorem no_unique_geometric_root_of_picard_generator
    {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) [IsProper p] [GeometricallyIntegral p]
    (point : Spec (.of K) ⟶ Y) (point_over : point ≫ p = 𝟙 _)
    (a : ofScheme Y) (gen : Function.Bijective (zmultiplesHom (ofScheme Y) a))
    (m : ℤ) (hm : 1 < m)
    (b : ofScheme (pullback p (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
    (root : m • b = schemePullbackClass (pullback.fst p _) a)
    (uniqueRoot : ∀ z, m • z = schemePullbackClass (pullback.fst p _) a → z = b) : False := by
  obtain ⟨v, hv, _⟩ := geometric_picard_root_descends p point point_over m a b root uniqueRoot
  obtain ⟨n, hn⟩ := gen.surjective v
  change n • a = v at hn
  have one : m*n = 1 := gen.injective (by
    change (m*n) • a = (1 : ℤ) • a
    rw [mul_zsmul, hn, hv, one_zsmul])
  exact (not_le.mpr hm) (Int.le_of_dvd (by decide : (0 : ℤ) < 1) ⟨n,one.symm⟩)

end FanoThreefolds.PanelB.DegreeBound
