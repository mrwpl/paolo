import RationalCurves.EtaleChartBaseChange

/-!
# A single étale graph solution in polynomial parameters

The base of the chart is any D, with a marked section. Over the polynomial
ring on k blocks of free coordinates, lift the universal jet. Every family
over a D-algebra is the unique specialisation of this formula. This step
allows non-polynomial regular functions L in the étale neighbourhood.
-/

open Polynomial
universe v
namespace RationalCurves.Jets
noncomputable section

variable {D B I J S : Type*} [CommRing D] [CommRing B] [CommRing S] [Fintype I]
    [Algebra (MvPolynomial (I ⊕ J) D) B] [Algebra.FormallyEtale (MvPolynomial (I ⊕ J) D) B]

abbrev Parameters (k : ℕ) (I D : Type*) [CommRing D] := MvPolynomial (Fin k × I) D

def parameters (k : ℕ) (I D : Type*) [CommRing D] :
    Based (0 : I → Parameters k I D) k :=
  (blockEquiv 0 k).symm (fun q i => MvPolynomial.X (q,i))

omit [Fintype I] in
theorem parameters_eval {k : ℕ} (f : D →+* S) (b : Fin k → I → S) :
    basedMap (MvPolynomial.eval₂Hom f (fun x => b x.1 x.2)) (parameters k I D) =
      (blockEquiv 0 k).symm b := by
  apply Based.ext
  simp only [basedMap, parameters, block_map, MvPolynomial.eval₂Hom_X']

def origin (p : MvPolynomial (I ⊕ J) D) := MvPolynomial.eval (0 : I ⊕ J → D) p

variable (s : B →+* D)
  (hs : ∀ p : MvPolynomial (I ⊕ J) D, s (algebraMap _ B p) = origin p)

include hs in
omit [Fintype I] [Algebra.FormallyEtale (MvPolynomial (I ⊕ J) D) B] in
theorem origin_map (f : D →+* S) (p : MvPolynomial (I ⊕ J) D) :
    (f.comp s) (algebraMap _ B p) = MvPolynomial.eval₂Hom f 0 p := by
  rw [RingHom.comp_apply, hs]
  change f (MvPolynomial.eval₂Hom (RingHom.id D) 0 p) = _
  rw [MvPolynomial.map_eval₂Hom, RingHom.comp_id]
  simp

include hs in
theorem family_solution (L : J → I → B) (k : ℕ)
    (units : IsEmpty J ∨ ∀ n < k, IsUnit (n+1 : D)) :
    ∃ P, GraphLift MvPolynomial.C (MvPolynomial.C.comp s) (parameters k I D) L P ∧
      ∀ (S : Type v) [CommRing S] (f : D →+* S) (b : Fin k → I → S) (Q : (J → S[X]) × (B →+* Trunc S (k+1))),
        GraphLift f (f.comp s) ((blockEquiv 0 k).symm b) L Q ↔
          Q = mapLift (MvPolynomial.eval₂Hom f (fun x => b x.1 x.2)) P := by
  have hu : IsEmpty J ∨ ∀ n < k, IsUnit (n+1 : Parameters k I D) :=
    units.imp_right fun h n hn => by
      simpa using (h n hn).map (MvPolynomial.C : D →+* Parameters k I D)
  obtain ⟨P,hP,_⟩ := etale_graph MvPolynomial.C (MvPolynomial.C.comp s)
    (origin_map s hs MvPolynomial.C) (parameters k I D) L hu
  refine ⟨P,hP,fun S _ f b Q => ?_⟩
  let e := MvPolynomial.eval₂Hom f (fun x : Fin k × I => b x.1 x.2)
  have he : e.comp MvPolynomial.C = f := by ext; simp [e]
  have ev : e.comp (MvPolynomial.C.comp s) = f.comp s := by
    rw [← RingHom.comp_assoc, he]
  have hQ := graph_base_change e hP
  rw [he, ev, show basedMap e (parameters k I D) = _ from parameters_eval f b] at hQ
  have hu' : IsEmpty J ∨ ∀ n < k, IsUnit (n+1 : S) :=
    units.imp_right fun h n hn => by simpa using (h n hn).map f
  exact ⟨fun h => (etale_graph f (f.comp s) (origin_map s hs f)
    ((blockEquiv 0 k).symm b) L hu').unique h hQ, fun h => h.symm ▸ hQ⟩

end
end RationalCurves.Jets
