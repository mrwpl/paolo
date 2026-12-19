import FanoThreefolds.NativeGenusNineConstructionSliceDegree

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (pol generator_and_number)
universe u
namespace FanoThreefolds.PanelE.GenusNine

/-- Invariants on the actual supplied smooth three-dimensional section of the
primitive Plücker Lagrangian Grassmannian over its original field. -/
theorem genusNineConstructionStatement_proved : GenusNineConstructionStatement.{u} := by
  intro k _ _ _ X j _ L _ ker sm dim
  obtain ⟨integral,⟨w⟩,sur⟩ := LinearAmbient.supplied_geometry j L ker sm dim
  letI := integral
  let s := j ≫ projToSpecCoeff k 13
  let i := j ≫ LinearAmbient.inclusion k
  let H := sectionTwist j 1
  let ω := canonicalBundle s
  let A := sheafDual ω
  letI : IsProper s := supplied_proper j
  let anti : A ≅ H := anticanonicalIsoOfTwist j w
  letI (a : ℤ) : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (sectionTwist j a) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (suppliedTwist_invertible j a)
  letI hw := (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatIsSheaf w.symm).toAlgebraicGeometry
  letI hA := (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatIsSheaf anti.symm).toAlgebraicGeometry
  have hH := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 (suppliedTwist_invertible j 1)
  have hp := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
    (FanoThreefolds.PanelE.API20261208.GenusEight.twistInv i 1)
  obtain ⟨gen',rho'⟩ := generator_and_number i dim sur hp
  have line := (X.picardClass_eq_iff (pol i 1) H hp hH).2 ⟨LinearAmbient.twistIsoOnSource j 1⟩
  have gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) := line ▸ gen'
  have base_eq : i ≫ projToSpecCoeff k 14 = s := by
    dsimp only [i,s]
    rw [Category.assoc,LinearAmbient.inclusion_over]
  have rho : MMP.Mori.picardNumber s = 1 := base_eq ▸ rho'
  have cube : selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 16 :=
    (LinearAmbient.supplied_hyperplane_degree j L ker sm dim).trans (TestSlice.ambient_degree_sixteen k)
  have vol : selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 16 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dim.le (fun _ => A) (fun _ => H) (fun _ => ⟨anti⟩)).trans cube
  have same := (X.picardClass_eq_iff A H ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA)
    hH).2 ⟨anti⟩
  refine ⟨supplied_projective_of_integral j,sm,integral,dim,inferInstance,suppliedTwist_invertible j 1,hw,hA,
    ⟨w⟩,⟨anti⟩,suppliedHyperplane_ample j,Scheme.Modules.isAmple_of_iso anti.symm (suppliedHyperplane_ample j),
    cube,vol,?_,hH,gen,rho,?_⟩
  · intro g
    rw [vol]
    omega
  · refine ⟨⟨by decide,X.picardClass H hH,same.trans (one_zsmul _).symm⟩,?_⟩
    rintro r ⟨_,c,hc⟩
    obtain ⟨n,hn⟩ := gen.surjective c
    change n • X.picardClass H hH = c at hn
    apply Int.le_of_dvd (by decide : 0 < (1 : ℤ))
    refine ⟨n,gen.injective ?_⟩
    change (1 : ℤ) • X.picardClass H hH = (r*n) • X.picardClass H hH
    rw [one_zsmul,mul_zsmul,hn,←hc,same]

end FanoThreefolds.PanelE.GenusNine
