module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

open AlgebraicGeometry
universe u v

namespace FanoThreefolds.PanelE.GenusSeven.Existence

/-- On an affine open, the kernel presenting the common closed cut corresponds under
the specified coordinate ring equivalence to the sum of the two chart ideals. -/
public theorem pivotKernel_of_sup {X : Scheme.{u}} (U : X.affineOpens)
    {R : Type v} [CommRing R] (e : R ≃+* Γ(X, U.1))
    (D E : X.IdealSheafData) (G H : Ideal R)
    (hD : D.ideal U = G.map e.toRingHom) (hE : E.ideal U = H.map e.toRingHom) :
    RingHom.ker (((D ⊔ E).subschemeι.app U.1).hom.comp e.toRingHom) = G ⊔ H := by
  have appKernel : RingHom.ker ((D ⊔ E).subschemeι.app U.1).hom = (D ⊔ E).ideal U :=
    (D ⊔ E).ker_subschemeι_app U
  have value : (D ⊔ E).ideal U = (G ⊔ H).map e.toRingHom := by
    change D.ideal U ⊔ E.ideal U = _
    rw [hD, hE, Ideal.map_sup]
  calc
    _ = (RingHom.ker ((D ⊔ E).subschemeι.app U.1).hom).comap e.toRingHom :=
      (RingHom.comap_ker _ _).symm
    _ = ((G ⊔ H).map e.toRingHom).comap e.toRingHom :=
      congrArg (fun I : Ideal (Γ(X, U.1)) => I.comap e.toRingHom) (appKernel.trans value)
    _ = G ⊔ H := Ideal.comap_map_of_bijective e.toRingHom e.bijective

end FanoThreefolds.PanelE.GenusSeven.Existence
