import FanoThreefolds.NativeSpecialFamilyComparisonMembers

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison.GM
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]

def mapForm (h : R →+* S) {d : ℕ} (P : polyGrading R 10 d) : polyGrading S 10 d :=
  ⟨MvPolynomial.map h P.val,(MvPolynomial.mem_homogeneousSubmodule _ _).2
    (((MvPolynomial.mem_homogeneousSubmodule _ _).1 P.property).map h)⟩

def mapForms (h : R →+* S) (A : Forms R) : Forms S :=
  ⟨fun i => mapForm h (A.L i),mapForm h A.F⟩

variable {k : Type u} [Field k]

abbrev LineRing (k : Type u) [Field k] := MvPolynomial (Fin 1) k
abbrev parameter (k : Type u) [Field k] := Spec (.of (LineRing k))
abbrev lineMap (k : Type u) [Field k] : parameter k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (LineRing k)))
abbrev parameterPoint (h : LineRing k →+* k) : Spec (.of k) ⟶ parameter k :=
  Spec.map (CommRingCat.ofHom h)

theorem line_finiteType (k : Type u) [Field k] : LocallyOfFiniteType (lineMap k) := by
  rw [lineMap,HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k (LineRing k))

theorem parameter_over (h : LineRing k →+* k) (scalar : h.comp C = RingHom.id k) :
    parameterPoint h ≫ lineMap k = 𝟙 _ := by
  rw [parameterPoint,lineMap,← Spec.map_comp,← Spec.map_id,Spec.map_inj]
  ext c
  exact RingHom.congr_fun scalar c

theorem parameter_of_rational (p : Spec (.of k) ⟶ parameter k) (hp : p ≫ lineMap k = 𝟙 _) :
    ∃ h : LineRing k →+* k, h.comp C = RingHom.id k ∧ parameterPoint h = p := by
  let h := (Spec.preimage p).hom
  have eqn : Spec.map (CommRingCat.ofHom h) = p := Spec.map_preimage _
  rw [← eqn,lineMap,← Spec.map_comp,← Spec.map_id,Spec.map_inj] at hp
  exact ⟨h,RingHom.ext (fun c => ConcreteCategory.congr_hom hp c),eqn⟩

abbrev value (x : k) : LineRing k →+* k := eval (fun _ => x)

theorem value_scalar (x : k) : (value x).comp C = RingHom.id k :=
  RingHom.ext (fun c => MvPolynomial.eval_C (f := fun _ : Fin 1 => x) c)

def interpolate {d : ℕ} (P Q : polyGrading k 10 d) : polyGrading (LineRing k) 10 d :=
  (1 - X (0 : Fin 1) : LineRing k) • mapForm C P + (X (0 : Fin 1) : LineRing k) • mapForm C Q

/-- Only the linear system and the quadric move. The cone stays fixed. -/
def pencil (A B : Forms k) : Forms (LineRing k) :=
  ⟨fun i => interpolate (A.L i) (B.L i),interpolate A.F B.F⟩

private theorem evaluate_interpolate {d : ℕ} (P Q : polyGrading k 10 d) (x : k) :
    mapForm (value x) (interpolate P Q) = (1 - x) • P + x • Q := by
  apply Subtype.ext
  simp only [mapForm,interpolate,Submodule.coe_add,Submodule.coe_smul,smul_eq_C_mul,
    map_add,map_mul,map_sub,map_one,MvPolynomial.map_C,MvPolynomial.map_map,
    value_scalar,MvPolynomial.map_id]
  simp [value]

theorem pencil_zero (A B : Forms k) : mapForms (value 0) (pencil A B) = A := by
  simp only [mapForms,pencil,evaluate_interpolate,sub_zero,one_smul,zero_smul,add_zero]

theorem pencil_one (A B : Forms k) : mapForms (value 1) (pencil A B) = B := by
  simp only [mapForms,pencil,evaluate_interpolate,sub_self,zero_smul,one_smul,zero_add]

end
end FanoThreefolds.PanelF.SpecialFamilyComparison.GM
