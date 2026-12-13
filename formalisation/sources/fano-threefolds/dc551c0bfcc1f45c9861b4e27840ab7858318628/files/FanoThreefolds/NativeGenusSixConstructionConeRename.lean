import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u

namespace FanoThreefolds.PanelE.GenusSix.Cone

/-- Adjoin the vertex coordinate to a quadratic form in the ten Plücker coordinates. -/
noncomputable def renameQuadric {k : Type u} [Field k]
    (F : MvPolynomial.homogeneousSubmodule (Fin 10) k 2) :
    MvPolynomial.homogeneousSubmodule (Fin 11) k 2 :=
  let V : Fin 10 → Fin 11 := Fin.succ
  let Q : MvPolynomial (Fin 11) k := MvPolynomial.rename V F.val
  let hF : F.val.IsHomogeneous 2 := F.property
  let hQ : Q.IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := V) hF
  ⟨Q, hQ⟩

end FanoThreefolds.PanelE.GenusSix.Cone
