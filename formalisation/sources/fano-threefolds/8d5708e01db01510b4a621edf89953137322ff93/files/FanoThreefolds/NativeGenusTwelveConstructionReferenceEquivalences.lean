import FanoThreefolds.NativeGenusTwelveConstructionReferenceAlgebra

open MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

/-- Construct an algebra identification from a normalized matrix and inverse
coordinate formulas. The image of every matrix entry is retained. -/
theorem model_equiv (c : Column) (φ : R →+* S) (M : Frame S)
    (pivot : Normalized M c) (cond : Conditions M)
    (back : S →+* FrameRing R c) (backCoeff : back.comp φ = coefficient R c)
    (recover : M.map back = taut R c)
    (gen : ∀ g : S →+* S, g.comp φ = φ → M.map g = M → g = RingHom.id S) :
    ∃ e : FrameRing R c ≃+* S, e.toRingHom.comp (coefficient R c) = φ ∧
      (taut R c).map e.toRingHom = M := by
  let f := liftFrame c φ M pivot cond
  have fc : f.comp (coefficient R c) = φ := liftFrame_coefficient c φ M pivot cond
  have ft : (taut R c).map f = M := liftFrame_taut c φ M pivot cond
  have fb : f.comp back = RingHom.id S := by
    apply gen
    · rw [RingHom.comp_assoc, backCoeff, fc]
    · change (M.map back).map f = M
      rw [recover,ft]
  have bf : back.comp f = RingHom.id (FrameRing R c) := by
    apply frame_hom_ext c
    · rw [RingHom.comp_assoc, fc, backCoeff, RingHom.id_comp]
    · change ((taut R c).map f).map back = taut R c
      rw [ft,recover]
  exact ⟨RingEquiv.ofRingHom f back fb bf, fc, ft⟩

abbrev Vars (n : ℕ) := ULift.{u} (Fin n)

variable (R)

abbrev PRing := MvPolynomial (Vars.{u} 3) R
abbrev pX (i : Fin 3) : PRing R := X (ULift.up i)
abbrev pModel := pFrame (pX R 0) (pX R 1) (pX R 2)
def pBack : PRing R →+* FrameRing R p :=
  eval₂Hom (coefficient R p) (fun i => ![taut R p 1 4, taut R p 1 3, taut R p 2 3] i.down)

theorem pBack_pX (i : Fin 3) :
    pBack R (pX R i) = ![taut R p 1 4, taut R p 1 3, taut R p 2 3] i := by
  rw [pBack,pX,eval₂Hom_X']

/-- The normalized p-chart is affine three-space. -/
theorem p_equiv :
    ∃ e : FrameRing R p ≃+* PRing R, e.toRingHom.comp (coefficient R p) = C ∧
      (taut R p).map e.toRingHom = pModel R := by
  refine model_equiv p C (pModel R) (pFrame_normalized _ _ _) (pFrame_conditions _ _ _)
    (pBack R) ?_ ?_ ?_
  · apply RingHom.ext
    intro a
    change pBack R (C a) = coefficient R p a
    rw [pBack,eval₂Hom_C]
  · rw [pModel,pFrame_map,pBack_pX,pBack_pX,pBack_pX]
    exact (pFrame_recover (taut_normalized R p) (taut_conditions R p)).symm
  · intro g gc gm
    apply MvPolynomial.ringHom_ext
    · exact fun a => DFunLike.congr_fun gc a
    · rintro ⟨j⟩
      fin_cases j
      · exact congrArg (fun A : Frame (PRing R) => A 1 4) gm
      · exact congrArg (fun A : Frame (PRing R) => A 1 3) gm
      · exact congrArg (fun A : Frame (PRing R) => A 2 3) gm

abbrev QPoly := MvPolynomial (Vars.{u} 4) R
abbrev qVar (i : Fin 4) : QPoly R := X (ULift.up i)
def qEquation (_ : Fin 1) : QPoly R := relation (qVar R 0) (qVar R 1) (qVar R 2) (qVar R 3)
abbrev qIdeal := Ideal.span (Set.range (qEquation R))
abbrev QRing := QPoly R ⧸ qIdeal R
abbrev qCoef := (Ideal.Quotient.mk (qIdeal R)).comp C
abbrev qX (i : Fin 4) := Ideal.Quotient.mk (qIdeal R) (qVar R i)
abbrev qModel := qFrame (qX R 0) (qX R 1) (qX R 2) (qX R 3)

theorem relation_map (φ : R →+* S) (a b c d : R) :
    φ (relation a b c d) = relation (φ a) (φ b) (φ c) (φ d) := by simp [relation,map_ofNat]

theorem qX_relation : relation (qX R 0) (qX R 1) (qX R 2) (qX R 3) = 0 := by
  unfold qX
  rw [← relation_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0,rfl⟩)

def qBackRaw : QPoly R →+* FrameRing R q :=
  eval₂Hom (coefficient R q)
    (fun i => ![taut R q 0 2, taut R q 1 2, taut R q 2 2, taut R q 0 5] i.down)

def qBack : QRing R →+* FrameRing R q :=
  Ideal.Quotient.lift _ (qBackRaw R) (by
    have hz : qIdeal R ≤ RingHom.ker (qBackRaw R) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply RingHom.mem_ker.mpr
      rw [qEquation,relation_map]
      simp only [qBackRaw,qVar,eval₂Hom_X']
      exact (qFrame_recover (taut_normalized R q) (taut_conditions R q)).2
    exact fun _ h => RingHom.mem_ker.mp (hz h))

theorem qBack_qX (i : Fin 4) :
    qBack R (qX R i) = ![taut R q 0 2, taut R q 1 2, taut R q 2 2, taut R q 0 5] i := by
  change qBackRaw R (qVar R i) = _
  rw [qBackRaw,qVar,eval₂Hom_X']

/-- The normalized q-chart is the displayed hypersurface over the base. -/
theorem q_equiv :
    ∃ e : FrameRing R q ≃+* QRing R, e.toRingHom.comp (coefficient R q) = qCoef R ∧
      (taut R q).map e.toRingHom = qModel R := by
  refine model_equiv q (qCoef R) (qModel R) (qFrame_normalized _ _ _ _)
    (qFrame_conditions (qX_relation R)) (qBack R) ?_ ?_ ?_
  · apply RingHom.ext
    intro a
    change qBackRaw R (C a) = coefficient R q a
    rw [qBackRaw,eval₂Hom_C]
  · rw [qModel,qFrame_map,qBack_qX,qBack_qX,qBack_qX,qBack_qX]
    exact (qFrame_recover (taut_normalized R q) (taut_conditions R q)).1.symm
  · intro g gc gm
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · exact fun a => DFunLike.congr_fun gc a
    · rintro ⟨j⟩
      fin_cases j
      · exact congrArg (fun A : Frame (QRing R) => A 0 2) gm
      · exact congrArg (fun A : Frame (QRing R) => A 1 2) gm
      · exact congrArg (fun A : Frame (QRing R) => A 2 2) gm
      · exact congrArg (fun A : Frame (QRing R) => A 0 5) gm

variable {R}

def opposite (a b : Column) : Prop := ∀ j : Fin 3, (b j).rev = a j.rev

theorem opposite_ps : opposite p s := by intro j; fin_cases j <;> rfl
theorem opposite_qr : opposite q r := by intro j; fin_cases j <;> rfl

theorem opposite.symm {a b : Column} (h : opposite a b) : opposite b a := by
  intro j
  have e := congrArg Fin.rev (h j.rev)
  simpa using e.symm

theorem Normalized.mirror {M : Frame R} {a b : Column} (pivot : Normalized M a)
    (opp : opposite a b) : Normalized (Reference.mirror M) b := by
  intro i j
  simp only [Reference.mirror,Matrix.of_apply,opp j,pivot i.rev j.rev,Fin.rev_inj]

variable (R)

/-- The two remaining charts are obtained by reversing the rows and columns. -/
theorem opposite_equiv {a b : Column} (opp : opposite a b) :
    ∃ e : FrameRing R b ≃+* FrameRing R a,
      e.toRingHom.comp (coefficient R b) = coefficient R a ∧
      (taut R b).map e.toRingHom = mirror (taut R a) := by
  let back := liftFrame a (coefficient R b) (mirror (taut R b))
    ((taut_normalized R b).mirror opp.symm) (taut_conditions R b).mirror
  refine model_equiv b (coefficient R a) (mirror (taut R a))
    ((taut_normalized R a).mirror opp) (taut_conditions R a).mirror back
    (liftFrame_coefficient a (coefficient R b) (mirror (taut R b))
      ((taut_normalized R b).mirror opp.symm) (taut_conditions R b).mirror) ?_ ?_
  · have h : (taut R a).map back = mirror (taut R b) := liftFrame_taut a (coefficient R b)
      (mirror (taut R b)) ((taut_normalized R b).mirror opp.symm) (taut_conditions R b).mirror
    change mirror ((taut R a).map back) = _
    rw [h,mirror_mirror]
  · intro g gc gm
    apply frame_hom_ext a
    · rw [gc,RingHom.id_comp]
    · change mirror ((taut R a).map g) = mirror (taut R a) at gm
      have key := congrArg mirror gm
      rw [mirror_mirror,mirror_mirror] at key
      exact key

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
