import RationalCurves.AffineTestPoints

/-! Transport units to the actual structure sheaf of Spec, compatibly with
ring maps. These are the units used for the geometric radial seed. -/

open CategoryTheory AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R S : Type u} [CommRing R] [CommRing S]

def specUnit (v : Rˣ) : Γ(Spec (CommRingCat.of R),⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.toMonoidHom v

theorem specUnit_naturality (h : R →+* S) (v : Rˣ) :
    Units.map (Spec.map (CommRingCat.ofHom h)).appTop.hom.toMonoidHom (specUnit v) =
      specUnit (Units.map h.toMonoidHom v) := by
  apply Units.ext
  exact congrArg (fun q : R →+* Γ(Spec (CommRingCat.of S),⊤) => q (v : R))
    (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom h))).symm

theorem specUnit_one : specUnit (1 : Rˣ) = 1 := map_one _

end
end RationalCurves.JetAlgebra
