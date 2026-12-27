import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.HyperfiniteRows
import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Copies

/- Observation at each weight, comparison of length and legal scalar families. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

open FiniteModel

def firstSpace (z : Hy Board) : Z := hyMap boardD z
def secondSpace (z : Hy Board) : Z := hyMap boardB z

def capacity (H : Scale) (z : ℕ → Hy Board) (n : ℕ) :=
  res H (dim (firstSpace (z n))) + res H (dim (secondSpace (z n)))

/-- Each row is a pair of finite representations of moderate dimension.
Only a single bound must be respected across all the rows. -/
structure Deck (H : Scale) where
  z : ℕ → Hy Board
  left (n : ℕ) : H.Mod (dim (firstSpace (z n)))
  right (n : ℕ) : H.Mod (dim (secondSpace (z n)))
  weights : Weighting H (capacity H z)

def Short (z : Hy Board) : Prop :=
  hyMap (fun b => b.p.t) z < XTR.iterCap

def Wide (H : Scale) (z : ℕ → Hy Board) : Prop :=
  ∀ x, H.Mod x → ∃ n, x < dim (firstSpace (z n))

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace Deck

variable {H : Scale} (D : Deck H) {A : Wire H}

def dl (n : ℕ) : Factor H := ⟨firstSpace (D.z n), D.left n⟩

def dr (n : ℕ) : Factor H := ⟨secondSpace (D.z n), D.right n⟩

def cost (U : ∀ n, Zone ((D.dl n).wire A)) (V : ∀ n, Zone ((D.dr n).wire A))
    (n : ℕ) : H.R := len (U n) + len (V n)

end Deck

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace Factor

open FiniteModel

theorem on_line {H : Scale} (b : Factor H) :
    (b.wire (line H)).z = hyMap FiniteModel.frame b.z := by
  change spaceOf (amp b.z (P (std P751.Std.unit))) = _
  obtain ⟨j, u, hu⟩ := hy_single_germ b.z
  rw [← hu, ← germ_const j P751.Std.unit]
  simp only [spaceOf, amp, P, hyMap_germ, hyMap₂_germ, germ_eq]
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [P751.part, dite_eq_left (copy_size P751.Std.unit (u i)).1]
  exact Subtype.ext (frame_range (u i))

theorem line_dim {H : Scale} (b : Factor H) :
    dim (b.wire (line H)).z = dim b.z := by
  rw [b.on_line]
  obtain ⟨j, u, hu⟩ := hy_single_germ b.z
  rw [← hu]
  simp only [dim, hyMap_germ, germ_eq]
  exact Eventually.of_forall fun i => frame_dim (u i)

end Factor

end WriteObstruction

end

noncomputable section

open P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

variable {G : Scale}

/-- Rescale the measuring unit, preserving the distinguished exact observation. -/
def zoom (s : Obs G) (w : G.R) (hw : 0 < w) : Obs G :=
  if s = ⊤ then ⊤ else
    { q := s.q, le := s.le, unit := s.unit / w, pos := div_pos s.pos hw }

theorem zoom_q (s : Obs G) (w : G.R) (hw : 0 < w) : (zoom s w hw).q = s.q := by
  unfold zoom
  split
  · subst s
    rfl
  · rfl

theorem zoom_top (w : G.R) (hw : 0 < w) : zoom ⊤ w hw = ⊤ := by
  exact ite_eq_left rfl

private theorem exact_observation (z : G.R) : (⊤ : Obs G).Vanish z ↔ z = 0 := by
  change G.Tiny z.val ↔ z = 0
  constructor
  · intro h
    exact Subtype.ext (by_contra fun ne => nontiny_mem z.property ne h)
  · rintro rfl
    change G.Tiny 0
    simpa only [sub_zero] using (show G.Tiny (0 - 0) from eqMod_refl 0)

private theorem zoom_scale (s : Obs G) (w : G.R) (hw : 0 < w) (z : G.R) :
    s.Vanish (w * z) ↔ (zoom s w hw).Vanish z := by
  by_cases h : s = ⊤
  · subst s
    rw [zoom_top, exact_observation, exact_observation, mul_eq_zero]
    exact or_iff_right hw.ne'
  rw [P751.vanish, P751.vanish, zoom, ite_eq_right h]
  change s.q.Tiny (w.val * z.val / s.unit.val) ↔ s.q.Tiny (z.val / (s.unit.val / w.val))
  rw [div_div_eq_mul_div, mul_comm z.val]

theorem zoom_vanish (s : Obs G) (w : G.R) (hw : 0 < w) {x y : G.R}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s.Vanish (w*(x+y)) ↔ (zoom s w hw).Vanish x ∧ (zoom s w hw).Vanish y := by
  rw [zoom_scale s w hw, P751.vanish, P751.vanish, P751.vanish]
  change small _ (x.val + y.val) ↔ _
  constructor
  · intro h
    exact ⟨small_mono h hx (le_add_of_nonneg_right hy),
      small_mono h hy (le_add_of_nonneg_left hx)⟩
  · exact fun h => small_add h.1 h.2

private theorem real_identity_coded : Coded (I := HReal) (fun x => (x : Hy ℝ)) := by
  unfold Coded
  convert (Enc.data HReal).map (dyn (fun x : ℝ => x)) using 1
  funext x
  obtain ⟨j, f, rfl⟩ := hy_single_germ (x : Hy ℝ)
  rw [payFixed _ (show germ j f = germ j f from rfl), germ, Equiv.apply_symm_apply]
  change GermKit.g j f = GermKit.g j (fun i => dyn (fun x : ℝ => x) (GermKit.D.mk ℝ (f i)))
  simp only [dyn_mk]

theorem global_pair {I : Obj.{0}} [Testable I] {x y : I → G.R}
    (a : Global (I:=I) x) (b : Global (I:=I) y) :
    Global (I:=I) (fun i => x i + y i) := by
  obtain ⟨u, hu⟩ := a
  obtain ⟨v, hv⟩ := b
  have h : Coded (I := I) (fun i => (ieval u i : Hy ℝ) + ieval v i) :=
    (real_identity_coded.pull u).map₂ (real_identity_coded.pull v) (· + ·)
  obtain ⟨t, ht⟩ := h.arr
  refine ⟨t, fun i => ?_⟩
  rw [← ht]
  change G.Tiny ((ieval u i + ieval v i) - ((x i).val + (y i).val))
  rw [add_sub_add_comm]
  exact tiny_add (hu i) (hv i)

theorem chart_product {x y : Hy ℝ} (a : G.Mod x) (b : G.Mod y) :
    W2.ScaleExt.res G (x*y) = W2.ScaleExt.res G x * W2.ScaleExt.res G y := by
  let z := res G x * res G y
  have h : G.EqMod (x*y) z.val := by
    change G.Tiny (x*y - (res G x).val * (res G y).val)
    rw [show x*y - (res G x).val * (res G y).val =
      (x - (res G x).val) * y + (y - (res G y).val) * (res G x).val by ring]
    exact tiny_add (tiny_mul_mod (res_approx a) b)
      (tiny_mul_mod (res_approx b) (mod_mem (res G x).property))
  have back : G.EqMod (res G (x*y)).val (x*y) := by
    change G.Tiny ((res G (x*y)).val - x*y)
    rw [← neg_sub]
    exact tiny_neg (res_approx (mod_mul a b))
  apply Subtype.ext
  by_contra ne
  exact nontiny_mem (G.coefficient.sub_mem (res G (x*y)).property z.property)
    (sub_ne_zero.mpr ne) (eqMod_trans back h)

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace Deck

variable {H : Scale} (D : Deck H) {A : Wire H}

private theorem res_nonneg {x : Hy ℝ} (hx : H.Mod x) (hp : 0 ≤ x) : 0 ≤ res H x := by
  have h := P751.compare (mod_zero H) hx hp
  rwa [show res H 0 = 0 from res_val (0 : H.R)] at h

private theorem zone_bound (b : Factor H) (U : Zone (b.wire A))
    {c : Hy ℝ} (hc : H.Mod c) (ha : dim A.z ≤ c) :
    0 ≤ len U ∧ len U ≤ res H c * res H (dim b.z) := by
  refine ⟨res_nonneg U.mod (dpos U.z), ?_⟩
  rw [← chart_product hc b.mod]
  apply P751.compare U.mod (mod_mul hc b.mod)
  exact (dmono _ _ U.sub).trans ((b.wire_size A).trans
    (mul_le_mul_of_nonneg_right ha (dpos b.z)))

private theorem cost_bound (U : ∀ n, Zone ((D.dl n).wire A))
    (V : ∀ n, Zone ((D.dr n).wire A)) {c : Hy ℝ} (hc : H.Mod c) (ha : dim A.z ≤ c)
    (n : ℕ) : 0 ≤ D.cost U V n ∧ D.cost U V n ≤ res H c * capacity H D.z n := by
  obtain ⟨lu, hu⟩ := zone_bound (D.dl n) (U n) hc ha
  obtain ⟨lv, hv⟩ := zone_bound (D.dr n) (V n) hc ha
  rw [capacity, mul_add]
  exact ⟨add_nonneg lu lv, add_le_add hu hv⟩

theorem cost_bounded (U : ∀ n, Zone ((D.dl n).wire A))
    (V : ∀ n, Zone ((D.dr n).wire A)) : Bounded (capacity H D.z) (D.cost U V) :=
  ⟨res H (dim A.z), res_nonneg A.mod (dpos A.z), D.cost_bound U V A.mod le_rfl⟩

theorem cost_global {Q : Probe} {A : Q → Wire H}
    (U : ∀ q n, Zone ((D.dl n).wire (A q))) (V : ∀ q n, Zone ((D.dr n).wire (A q)))
    (ha : Plot A) (hu : ∀ n, Coded (I := Q.obj) (fun q => (U q n).z))
    (hv : ∀ n, Coded (I := Q.obj) (fun q => (V q n).z)) :
    Global (I := Q.obj) (fun q => D.weights.mass (D.cost (U q) (V q))) := by
  let _ : Testable Q.obj := Q.test
  obtain ⟨c, hp, hc, hmax⟩ := probe_bound (H := H) (I := Q.obj)
    (((wirePlot A).mp ha).map P751.Std.dim) (fun q => (A q).mod)
  refine D.weights.global (I := Q.obj) (fun q => D.cost (U q) (V q)) (res H c)
    (res_nonneg hc hp) (fun q => D.cost_bound (U q) (V q) hc (hmax q)) ?_
  intro n
  exact global_pair (I := Q.obj)
    (legalLen ((zonePlot (Q := Q) (fun q => U q n)).mpr (hu n)))
    (legalLen ((zonePlot (Q := Q) (fun q => V q n)).mpr (hv n)))

theorem full_cost :
    D.cost (A := line H) (fun _ => P751.full _) (fun _ => P751.full _) = capacity H D.z := by
  funext n
  change res H (dim ((D.dl n).wire (line H)).z) + res H (dim ((D.dr n).wire (line H)).z) = _
  rw [Factor.line_dim, Factor.line_dim]
  rfl

end Deck

end WriteObstruction

end
