import RationalCurves.LocalSheafification
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.ModuleDual

/-! The actual sheaf dual in a frame. A section before sheafification
is a compatible family of linear maps on all smaller opens. -/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.LineChart
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {A B U V : X.Opens} {L : X.Modules}

def localEval (p : LocalDualSections X L A) (v : Γ(L,A)) : Γ(X,A) :=
  p.val (Over.mk (𝟙 A)) v

theorem localEval_res (h : B ≤ A) (p : LocalDualSections X L A) (v : Γ(L,A)) :
    localEval (localDualRestrict L (homOfLE h) p) (L.res h v) =
      restriction (X := X) h (localEval p v) :=
  p.property (Over.mk (homOfLE h)) (Over.mk (𝟙 A)) (Over.homMk (homOfLE h)) v

variable (l : LineChart L U) (a : A ≤ U)

def dualGenerator : LocalDualSections X L A :=
  ⟨fun V => (l.coord _ (V.hom.le.trans a)).toLinearMap,
    fun _ W i x => l.compat (W.hom.le.trans a) i.left.le x⟩

theorem dual_expand (p : LocalDualSections X L A) :
    localEval p (l.generator a) • l.dualGenerator a = p := by
  apply Subtype.ext
  funext V
  apply LinearMap.ext
  intro x
  have hp : p.val V (l.generator (V.hom.le.trans a)) =
      restriction (X := X) V.hom.le (localEval p (l.generator a)) := by
    rw [← l.generator_res a V.hom.le]
    exact p.property V (Over.mk (𝟙 A)) (Over.homMk V.hom) _
  change restriction (X := X) V.hom.le (localEval p (l.generator a)) *
      l.coord _ (V.hom.le.trans a) x = p.val V x
  rw [← hp, mul_comm, ← smul_eq_mul, ← (p.val V).map_smul, l.expand]

def dualEquiv : LocalDualSections X L A ≃ₗ[Γ(X,A)] Γ(X,A) where
  toFun p := localEval p (l.generator a)
  map_add' _ _ := rfl
  map_smul' x p := by
    change X.presheaf.map (𝟙 A).op x * _ = x * _
    rw [op_id, X.presheaf.map_id]
    rfl
  invFun x := x • l.dualGenerator a
  left_inv := l.dual_expand a
  right_inv x := by
    change X.presheaf.map (𝟙 A).op x * l.coord _ a (l.generator a) = x
    rw [op_id, X.presheaf.map_id, l.coord_generator, mul_one]
    rfl

def dualPre : PreLine (moduleDualPresheaf L) U where
  coord _ h := l.dualEquiv h
  compat h i p := by
    change localEval (localDualRestrict L (homOfLE i) p) (l.generator (i.trans h)) = _
    rw [← l.generator_res h i]
    exact localEval_res _ p _

def dual : LineChart (moduleSheafDual L) U := l.dualPre.chart

theorem dual_change (t : LineChart L V) (d : A ≤ V) (z : Γ(X,A))
    (he : ∀ s, l.coord _ a s = z * t.coord _ d s) (p : Γ(moduleSheafDual L,A)) :
    t.dual.coord A d p = z * l.dual.coord A a p := by
  refine PreLine.transition l.dualPre t.dualPre a d z ?_ p
  intro s
  have ht := l.expand a (t.generator d)
  rw [he, t.coord_generator, mul_one] at ht
  let p : LocalDualSections X L A := s
  change localEval p (t.generator d) = z * localEval p (l.generator a)
  rw [← ht, ← smul_eq_mul]
  exact (p.val (Over.mk (𝟙 A))).map_smul z (l.generator a)

end
end RationalCurves.LineChart
