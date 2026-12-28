import RationalCurves.SheafFrames

/-! Sheafification changes no sections in a compatible trivialization.
The argument uses local lifting and glues the actual coefficient functions. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {A B U : X.Opens} (P : X.PresheafOfModules)

/-- The associated module sheaf. -/
def associated : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P

def sheafUnit (V : X.Opens) : P.obj (op V) →ₗ[Γ(X,V)] Γ(associated P,V) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P).app
    (op V)).hom

theorem sheafUnit_res (h : B ≤ A) (t : P.obj (op A)) :
    (associated P).res h (sheafUnit P A t) =
      sheafUnit P B (P.map (homOfLE h).op t) :=
  (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P)
    (homOfLE h).op t).symm

theorem sheafUnit_local_eq (s t : P.obj (op A))
    (hst : sheafUnit P A s = sheafUnit P A t) (x : A) :
    ∃ V : X.Opens, ∃ h : V ≤ A, x.val ∈ V ∧ P.map (homOfLE h).op s = P.map (homOfLE h).op t := by
  obtain ⟨V, i, he, hx⟩ := CategoryTheory.Presheaf.equalizerSieve_mem
    (Opens.grothendieckTopology X) (toSheafify (Opens.grothendieckTopology X) P.presheaf)
      (X := op A) s t hst x.val x.property
  exact ⟨V, i.le, hx, he⟩

theorem sheafUnit_local_lift (s : Γ(associated P,A)) (x : A) :
    ∃ V : X.Opens, ∃ h : V ≤ A, x.val ∈ V ∧
      ∃ t : P.obj (op V), sheafUnit P V t = (associated P).res h s := by
  obtain ⟨V, i, ht, hx⟩ := CategoryTheory.Presheaf.imageSieve_mem
    (Opens.grothendieckTopology X) (toSheafify (Opens.grothendieckTopology X) P.presheaf)
      (U := op A) s x.val x.property
  exact ⟨V, i.le, hx, ht⟩

/-- Local free coordinates before sheafification, without a global basis hypothesis. -/
structure LocalCoordinates (U : X.Opens) (I : Type v) where
  coord : ∀ (V : X.Opens), V ≤ U → P.obj (op V) ≃ₗ[Γ(X,V)] (I → Γ(X,V))
  compat : ∀ {A B : X.Opens} (a : A ≤ U) (h : B ≤ A) (v : P.obj (op A)) (i : I),
    coord B (h.trans a) (P.map (homOfLE h).op v) i =
      restriction (X := X) h (coord A a v i)

variable {P} {I : Type v} (e : LocalCoordinates P U I)

include e in
theorem LocalCoordinates.injective (a : A ≤ U) : Function.Injective (sheafUnit P A) := by
  intro s t hst
  choose V h m eq using sheafUnit_local_eq P s t hst
  have hc : A ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩, m ⟨x,hx⟩⟩
  apply (e.coord A a).injective
  funext i
  refine X.sheaf.eq_of_locally_eq' V A (fun j => homOfLE (h j)) hc _ _ fun j => ?_
  exact (e.compat a (h j) s i).symm.trans
    ((congrArg (fun z => e.coord _ ((h j).trans a) z i) (eq j)).trans (e.compat a (h j) t i))

include e in
theorem LocalCoordinates.surjective (a : A ≤ U) : Function.Surjective (sheafUnit P A) := by
  intro s
  choose V h m t ht using sheafUnit_local_lift P s
  have hc : A ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩, m ⟨x,hx⟩⟩
  have H (j l : A) :
      P.map (homOfLE (inf_le_left : V j ⊓ V l ≤ V j)).op (t j) =
      P.map (homOfLE (inf_le_right : V j ⊓ V l ≤ V l)).op (t l) := by
    apply e.injective (inf_le_left.trans ((h j).trans a))
    rw [← sheafUnit_res, ← sheafUnit_res, ht, ht,
      Scheme.Modules.res_res, Scheme.Modules.res_res]
  have glue (i : I) : ∃ f : Γ(X,A), ∀ j,
      restriction (X := X) (h j) f = e.coord _ ((h j).trans a) (t j) i := by
    have comp : TopCat.Presheaf.IsCompatible X.presheaf V
        (fun j => e.coord _ ((h j).trans a) (t j) i) := by
      intro j l
      exact (e.compat ((h j).trans a) inf_le_left (t j) i).symm.trans
        ((congrArg (fun z => e.coord _ (inf_le_left.trans ((h j).trans a)) z i) (H j l)).trans
          (e.compat ((h l).trans a) inf_le_right (t l) i))
    exact (X.sheaf.existsUnique_gluing' V A (fun j => homOfLE (h j)) hc _ comp).exists
  choose f hf using glue
  let y := (e.coord A a).symm f
  have hy (j : A) : P.map (homOfLE (h j)).op y = t j := by
    apply (e.coord _ ((h j).trans a)).injective
    funext i
    rw [e.compat a (h j), show e.coord A a y = f from (e.coord A a).apply_symm_apply f, hf]
  refine ⟨y, ?_⟩
  let Q : TopCat.Sheaf Ab X := ⟨_, (associated P).isSheaf⟩
  refine Q.eq_of_locally_eq' V A (fun j => homOfLE (h j)) hc _ _ fun j => ?_
  exact (sheafUnit_res P (h j) y).trans (by rw [hy, ht])

def LocalCoordinates.unitEquiv (a : A ≤ U) : P.obj (op A) ≃ₗ[Γ(X,A)] Γ(associated P,A) :=
  LinearEquiv.ofBijective (sheafUnit P A) ⟨e.injective a, e.surjective a⟩

theorem LocalCoordinates.unitEquiv_res (a : A ≤ U) (h : B ≤ A) (s : P.obj (op A)) :
    (associated P).res h (e.unitEquiv a s) = e.unitEquiv (h.trans a) (P.map (homOfLE h).op s) :=
  sheafUnit_res _ h s

/-- Coordinates of a line presheaf on all subopens of a chart. -/
structure PreLine (P : X.PresheafOfModules) (U : X.Opens) where
  coord : ∀ (V : X.Opens), V ≤ U → P.obj (op V) ≃ₗ[Γ(X,V)] Γ(X,V)
  compat : ∀ {A B : X.Opens} (a : A ≤ U) (h : B ≤ A) (v : P.obj (op A)),
    coord B (h.trans a) (P.map (homOfLE h).op v) =
      restriction (X := X) h (coord A a v)

structure LineChart (L : X.Modules) (U : X.Opens) where
  coord : ∀ (V : X.Opens), V ≤ U → Γ(L,V) ≃ₗ[Γ(X,V)] Γ(X,V)
  compat : ∀ {A B : X.Opens} (a : A ≤ U) (h : B ≤ A) (v : Γ(L,A)),
    coord B (h.trans a) (L.res h v) = restriction (X := X) h (coord A a v)

def PreLine.localCoord (l : PreLine P U) : LocalCoordinates P U Unit where
  coord V h := (l.coord V h).trans (LinearEquiv.funUnique Unit _ _).symm
  compat a h x _ := l.compat a h x

def PreLine.chart (l : PreLine P U) : LineChart (associated P) U where
  coord V h := (l.localCoord.unitEquiv h).symm.trans (l.coord V h)
  compat a h v := by
    obtain ⟨x, rfl⟩ := (l.localCoord.unitEquiv a).surjective v
    rw [l.localCoord.unitEquiv_res]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact l.compat a h x

theorem PreLine.chart_unit (l : PreLine P U) (a : A ≤ U) (s : P.obj (op A)) :
    l.chart.coord A a (sheafUnit P A s) = l.coord A a s :=
  congrArg (l.coord A a) ((l.localCoord.unitEquiv a).symm_apply_apply s)

theorem PreLine.transition {V : X.Opens} (l : PreLine P U) (t : PreLine P V)
    (a : A ≤ U) (d : A ≤ V) (z : Γ(X,A))
    (he : ∀ v, t.coord _ d v = z * l.coord _ a v) (s : Γ(associated P,A)) :
    t.chart.coord _ d s = z * l.chart.coord _ a s := by
  obtain ⟨v,rfl⟩ := l.localCoord.surjective a s
  rw [chart_unit, chart_unit, he]

variable {L : X.Modules}

def LineChart.generator (l : LineChart L U) (a : A ≤ U) : Γ(L,A) := (l.coord _ a).symm 1

theorem LineChart.coord_generator (l : LineChart L U) (a : A ≤ U) :
    l.coord _ a (l.generator a) = 1 := (l.coord _ a).apply_symm_apply _

theorem LineChart.expand (l : LineChart L U) (a : A ≤ U) (s : Γ(L,A)) :
    l.coord _ a s • l.generator a = s := by
  apply (l.coord _ a).injective
  rw [map_smul, l.coord_generator, smul_eq_mul, mul_one]

theorem LineChart.generator_res (l : LineChart L U) (a : A ≤ U) (h : B ≤ A) :
    L.res h (l.generator a) = l.generator (h.trans a) := by
  apply (l.coord _ (h.trans a)).injective
  rw [l.compat a h, l.coord_generator, l.coord_generator, map_one]

theorem LineChart.isFrame (l : LineChart L U) :
    Scheme.Modules.IsFrame L U (l.generator le_rfl) := by
  intro A a
  simp only [l.generator_res le_rfl a]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨l.coord _ a, fun x => by rw [map_smul, l.coord_generator, smul_eq_mul, mul_one],
      l.expand a⟩

end
end RationalCurves
