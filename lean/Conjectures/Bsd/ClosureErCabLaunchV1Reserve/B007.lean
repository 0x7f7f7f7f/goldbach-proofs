import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdGet.{u} {I : Obj.{u}} (x : I) (j : Stage) (a : Sample → Type u)
    (h : Rep j I a := by solve_by_elim (maxDepth := 32) [rep_std,rep_readType,models_push,models_empty,rep_read,Rep.reidx]) :
    ∃ r : Reidx j, ∃ y : ∀ i, a (r i), Rep r.stage x y := h.exists_rep x

-- OAI.NumberTheory.EllipticRank.Oscillator.ReplayBook
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth HX HX.Obj

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V W : C.Obj}
variable {p : Concert}

set_option synthInstance.maxSize 2048 in
structure Replay (b : p.Book V) (W : C.Obj) where
  v : V.dim = V.volumeUnit
  w : W.dim = W.volumeUnit
  cut : Temp p.I → Lane p.I lanes → (fixed ℝ) → W.Sub
  legal : Legal cut
  dim (t l a) :
    W.volumeUnit⁻¹ * (cut t l a).dim = V.volumeUnit⁻¹ * ((b.flag t l).cut a).dim
  leak (t l a u k d) :
    W.volumeUnit⁻¹ * (cut t l a).leak (cut u k d) =
    V.volumeUnit⁻¹ * ((b.flag t l).cut a).leak ((b.flag u k).cut d)

namespace Replay

variable {b : p.Book V} (r : Replay b W)
variable {t : Temp p.I} {l : Lane p.I lanes} {a : (fixed ℝ)}

set_option synthInstance.maxSize 2048 in
theorem top (h : (b.flag t l).cut a = ⊤) : r.cut t l a = ⊤ := by
  have e := r.dim t l a
  rw [h,Sub.dim_top,r.v,inv_mul_cancel₀ V.volumeUnit_pos.ne'] at e
  refine Sub.eq_of_le_of_dim_ge le_top ?_
  rw [Sub.dim_top,r.w]
  apply le_of_eq
  apply mul_left_cancel₀ (inv_ne_zero W.volumeUnit_pos.ne')
  rw [e,inv_mul_cancel₀ W.volumeUnit_pos.ne']

set_option synthInstance.maxSize 2048 in
theorem bot (h : (b.flag t l).cut a = ⊥) : r.cut t l a = ⊥ := by
  have e := r.dim t l a
  rw [h,Sub.dim_bot,mul_zero,mul_eq_zero] at e
  symm
  exact Sub.eq_of_le_of_dim_ge bot_le (by rw [e.resolve_left (inv_ne_zero W.volumeUnit_pos.ne'), Sub.dim_bot])

set_option synthInstance.maxSize 2048 in
theorem grain {s} (h : (b.flag t l).On s) : Grained (r.cut t l) s where
  le {a d} i := by
    have e := r.leak t l a t l d
    rw [Sub.leak_eq_zero.mpr (h.le i), mul_zero, mul_eq_zero] at e
    exact Sub.leak_eq_zero.mp (e.resolve_left (inv_ne_zero W.volumeUnit_pos.ne'))
  full i := r.top (h.full i)
  empty i := r.bot (h.empty i)

set_option synthInstance.maxSize 2048 in
def flag (t : Temp p.I) (l : Lane p.I lanes) : W.Flag where
  cut := r.cut t l
  legal := (r.legal.app (legal_all t)).app (legal_all l)
  support := let ⟨_,g⟩ := (b.flag t l).support; ⟨_,r.grain g⟩

set_option synthInstance.maxSize 2048 in
theorem legal_flag : Legal r.flag := by
  (apply legal_fun; intro I t ht; apply plot_fun; intro wdI2 wdR2 l hl; have ht := ht.reindex wdR2; let t := fun i => t (wdR2 i))
  obtain ⟨s,ls,g⟩ := Flag.grains (x := fun i => b.flag (t i) (l i)) ((b.legal.map ht).app hl).asLegal
  apply Flag.plot_of s (fun i => r.grain (g i))
  change Plot (fun i => r.cut (t i) (l i))
  exact (r.legal.map ht).app hl

set_option synthInstance.maxSize 2048 in
theorem nowe (t l u k x) :
    (r.flag t l).nowe (r.flag u k) x = (b.flag t l).nowe (b.flag u k) x := by
  rw [Flag.nowe_eq,Flag.nowe_eq, div_eq_inv_mul, div_eq_inv_mul,
    Flag.owe_eq_val, Flag.owe_eq_val]
  rw [Flag.over_layer,Flag.over_layer,← Piece.integral_smul,← Piece.integral_smul]
  apply congrArg Piece.integral
  apply Piece.ext
  intro a
  rw [Piece.smul_val,Piece.smul_val,Flag.overDensity_val,Flag.overDensity_val]
  rw [Flag.cut_shift,Flag.cut_shift]
  exact r.leak ..

set_option synthInstance.maxSize 2048 in
theorem ntail (t l u k a) :
    (r.flag t l).ntail (r.flag u k) a = (b.flag t l).ntail (b.flag u k) a :=
  le_antisymm
    (Arena.Pt.tail_le_of_owe_le _ _ _ _ _ fun x _ => (r.nowe _ _ _ _ x).le)
    (Arena.Pt.tail_le_of_owe_le _ _ _ _ _ fun x _ => (r.nowe _ _ _ _ x).ge)

set_option synthInstance.maxSize 2048 in
theorem nd (t l u k) :
    (r.flag t l).nd (r.flag u k) = (b.flag t l).nd (b.flag u k) :=
  le_antisymm
    (Arena.Pt.d_le_of_owe_le _ _ _ _ (fun x _ => (r.nowe _ _ _ _ x).le)
      (fun x _ => (r.nowe _ _ _ _ x).le))
    (Arena.Pt.d_le_of_owe_le _ _ _ _ (fun x _ => (r.nowe _ _ _ _ x).ge)
      (fun x _ => (r.nowe _ _ _ _ x).ge))

variable [Testable (Lane p.I lanes)]
private theorem lane_eval (k : HPerm (Lane p.I lanes)) :
    Legal (fun l : Lane p.I lanes => k l) := by
  refine legal_fun fun _ _ x => ?_
  unfold HEquiv.eval
  exact plot_read _ _ _ (plot_push _ _ (legal_auto _ _) x)

set_option synthInstance.maxSize 2048 in
theorem distance (t u) (k : HPerm (Lane p.I lanes)) :
    (ravg fun l => ((r.flag t (k l)).d (r.flag u l))^2) / W.dim =
    (ravg fun l => ((b.flag t (k l)).d (b.flag u l))^2) / V.dim := by
  rw [r.w,r.v,div_eq_inv_mul,div_eq_inv_mul,
    ← ravg_mul _ (legal_fun fun _ _ x => (Scale.legal_pow 2).map
      (((Flag.legal_d.app (legal_all W)).map
        ((r.legal_flag.app (legal_all t)).map ((lane_eval k).map x))).app
          ((r.legal_flag.app (legal_all u)).map x))),
    ← ravg_mul _ (legal_fun fun _ _ x => (Scale.legal_pow 2).map
      (((Flag.legal_d.app (legal_all V)).map
        ((b.legal.app (legal_all t)).map ((lane_eval k).map x))).app
          ((b.legal.app (legal_all u)).map x)))]
  refine congrArg _ (funext fun l => ?_)
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← Flag.nd_sq, ← Flag.nd_sq,r.nd]

set_option synthInstance.maxSize 2048 in
theorem tail (t u a) :
    (ravg fun l => ((r.flag t l).tail (r.flag u l) a)^2) / W.dim =
    (ravg fun l => ((b.flag t l).tail (b.flag u l) a)^2) / V.dim := by
  rw [r.w,r.v,div_eq_inv_mul,div_eq_inv_mul,
    ← ravg_mul _ (legal_fun fun _ _ x => (Scale.legal_pow 2).map
      ((((Flag.legal_tail.app (legal_all W)).map ((r.legal_flag.app (legal_all t)).map x)).app
        ((r.legal_flag.app (legal_all u)).map x)).app (legal_all a).plot)),
    ← ravg_mul _ (legal_fun fun _ _ x => (Scale.legal_pow 2).map
      ((((Flag.legal_tail.app (legal_all V)).map ((b.legal.app (legal_all t)).map x)).app
        ((b.legal.app (legal_all u)).map x)).app (legal_all a).plot))]
  refine congrArg _ (funext fun l => ?_)
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← Flag.ntail_sq, ← Flag.ntail_sq,r.ntail]

set_option synthInstance.maxSize 2048 in
def book : p.Book W where
  flag := r.flag
  legal := r.legal_flag
  zero l := by
    exact HX.Obj.Flag.ext fun a => by
      rw [Flag.cut_zero]
      split
      · exact r.top (by rw [b.zero,Flag.cut_zero,ite_eq_left ‹_›])
      · exact r.bot (by rw [b.zero,Flag.cut_zero,ite_eq_right ‹_›])
  box t l := ⟨fun i => r.top ((b.box t l).low i),fun i => r.bot ((b.box t l).high i)⟩
  law mv mw ma := by rw [r.tail]; exact b.law mv mw ma
  cov mv g := by rw [r.distance]; exact b.cov mv g
  keep_pos s g w k := by rw [r.distance]; exact b.keep_pos s g w k
  keep_neg s g w k := by rw [r.distance]; exact b.keep_neg s g w k

end Replay
end OAI.NumberTheory.RankCircuits.XTR
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.DirSeries
section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.DirSeries
namespace OAI_S2Pin.NumberTheory.RankCircuits.DirSeries
open PNT Set Filter
open scoped Topology
variable {c : PP → ℂ} {σ τ : ℝ}
lemma summable_prime (h : 1 < σ) :
    Summable fun p : Nat.Primes ↦ Real.exp (-σ * logp p) :=
  OAI.NumberTheory.RankCircuits.DirSeries.summable_prime h

lemma summable_geo {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun n : ℕ+ ↦ Real.exp (-a * (n.val - b)) :=
  OAI.NumberTheory.RankCircuits.DirSeries.summable_geo ha b

lemma abs_of_power_bound (b : ℝ) (hs : 0 < σ) (hb : 1 < σ * b) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ q, c q ≠ 0 → b ≤ q.k ∧ ‖c q‖ ≤ C) : Abs c σ :=
  OAI.NumberTheory.RankCircuits.DirSeries.abs_of_power_bound b hs hb C hC hc

lemma finite_y_le (x : ℝ) : {q : PP | q.y ≤ x}.Finite :=
  OAI.NumberTheory.RankCircuits.DirSeries.finite_y_le x

lemma Abs.mono (h : Abs c σ) (hle : σ ≤ τ) : Abs c τ :=
  OAI.NumberTheory.RankCircuits.DirSeries.Abs.mono h hle

lemma Abs.diff (h : Abs c σ) (hlt : σ < τ) : Abs (DirSeries.diff c) τ :=
  OAI.NumberTheory.RankCircuits.DirSeries.Abs.diff h hlt

variable {s : ℂ}
lemma Abs.hasDerivAt (h : Abs c σ) (hs : σ < s.re) :
    HasDerivAt (total c) (-total (DirSeries.diff c) s) s :=
  OAI.NumberTheory.RankCircuits.DirSeries.Abs.hasDerivAt h hs

end OAI_S2Pin.NumberTheory.RankCircuits.DirSeries
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.HW.Variable
noncomputable section
namespace OAI_S2Pin.NumberTheory.RankCircuits.HW.VC
open OAI.NumberTheory.RankCircuits.HW.VC (X Y dy dx X_bij Y_bij bij_point)
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] (E : WeierstrassCurve F) (c : VariableChange F)

lemma negY_Y (x y : F) : negY (toAffine E) (X c x) (Y c x y) = Y c x (negY (toAffine (c • E)) x y) := by
  simp only [negY, X, Y, toAffine, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma equation (x y : F) : Equation (toAffine E) (X c x) (Y c x y) ↔ Equation (toAffine (c • E)) x y := by
  rw [equation_iff', equation_iff']
  refine Iff.trans ?_ (mul_eq_zero_iff_left (pow_ne_zero 6 c.u.ne_zero))
  apply iff_of_eq
  congr 1
  simp only [X, Y, toAffine, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma dy_Y (x y : F) : dy (toAffine E) (X c x) (Y c x y) = c.u^3 * dy (toAffine (c • E)) x y := by
  rw [dy, dy, negY_Y]
  unfold Y
  ring

lemma dx_Y (x y : F) :
    dx (toAffine E) (X c x) (Y c x y) = c.u^3 * (c.u * dx (toAffine (c • E)) x y + c.s * dy (toAffine (c • E)) x y) := by
  simp only [dx, dy, negY, X, Y, toAffine, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma slope_Y [DecidableEq F] {x y x' y' : F}
    (h : Equation (toAffine (c • E)) x y) (h' : Equation (toAffine (c • E)) x' y') (hne : ¬(x = x' ∧ y = negY (toAffine (c • E)) x' y')) :
    slope (toAffine E) (X c x) (X c x') (Y c x y) (Y c x' y') = c.u * slope (toAffine (c • E)) x x' y y' + c.s := by
  by_cases hx : x = x'
  · subst x'
    have hy : y ≠ negY (toAffine (c • E)) x y' := fun e => hne ⟨rfl, e⟩
    obtain rfl := Y_eq_of_Y_ne h h' rfl hy
    rw [slope_of_Y_ne rfl (by rw [negY_Y]; exact (Y_bij c _).1.ne hy), slope_of_Y_ne rfl hy]
    change dx (toAffine E) _ _ / dy (toAffine E) _ _ = _ * (dx (toAffine (c • E)) _ _ / dy (toAffine (c • E)) _ _) + _
    rw [dx_Y, dy_Y]
    have : dy (toAffine (c • E)) x y ≠ 0 := sub_ne_zero.mpr hy
    field_simp
  · rw [slope_of_X_ne ((X_bij c).1.ne hx), slope_of_X_ne hx,
      show X c x - X c x' = c.u^2 * (x-x') by unfold X; ring]
    have := sub_ne_zero.mpr hx
    unfold Y
    field_simp
    ring

lemma addX_X (x x' l : F) :
    addX (toAffine E) (X c x) (X c x') (c.u*l+c.s) = X c (addX (toAffine (c • E)) x x' l) := by
  simp only [addX, X, toAffine, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma addY_Y (x x' y l : F) :
    addY (toAffine E) (X c x) (X c x') (Y c x y) (c.u*l+c.s) =
      Y c (addX (toAffine (c • E)) x x' l) (addY (toAffine (c • E)) x x' y l) := by
  rw [addY, addY, negAddY, negAddY, addX_X, ← negY_Y]
  congr 1
  unfold X Y
  ring

variable [E.IsElliptic]

lemma ns (x y : F) : Nonsingular (toAffine E) (X c x) (Y c x y) ↔ Nonsingular (toAffine (c • E)) x y := by
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular, equation]

def point : Point (toAffine (c • E)) → Point (toAffine E)
  | .zero => .zero
  | .some x y h => .some _ _ ((ns E c x y).mpr h)

variable [DecidableEq F]

lemma point_add (p q : Point (toAffine (c • E))) : point E c (p + q) = point E c p + point E c q := by
  have hz : point E c 0 = 0 := rfl
  rcases p with _|⟨x,y,h⟩
  · rw [← Point.zero_def, hz, zero_add, zero_add]
  rcases q with _|⟨x',y',h'⟩
  · rw [← Point.zero_def, hz, add_zero, add_zero]
  by_cases he : x = x' ∧ y = negY (toAffine (c • E)) x' y'
  · obtain ⟨rfl, he⟩ := he
    rw [Point.add_of_Y_eq rfl he, hz, point, point,
      Point.add_of_Y_eq rfl (by rw [negY_Y, he])]
  rw [Point.add_some he, point, point, point, Point.add_some, Point.some.injEq,
    slope_Y E c h.1 h'.1 he, addX_X, addY_Y]
  · exact ⟨rfl, rfl⟩

  · rw [negY_Y]
    rintro ⟨hx,hy⟩
    obtain rfl := (X_bij c).1 hx
    exact he ⟨rfl, (Y_bij c _).1 hy⟩

def equiv : Point (toAffine (c • E)) ≃+ Point (toAffine E) where
  toEquiv := Equiv.ofBijective (point E c) (bij_point E c)
  map_add' := point_add E c

end OAI_S2Pin.NumberTheory.RankCircuits.HW.VC
end

-- OAI.NumberTheory.RankCircuits.Arithmetic
-- Reused 10 checked declarations from Conjectures.Bsd.LfunctionRational.Part20

-- OAI.NumberTheory.RankCircuits.NSA.ShelfQueue
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel
open Filter Transfer

universe u v

theorem test₂ {α : Type u} {β : Type v} {x : Hy α} {y : Hy β}
    {i j} {a : Sample → α} {b : Sample → β}
    (hx : Rep i x a) (hy : Rep j y b) (p : α → β → Prop) :
    (Truth (OAI.NumberTheory.RankCircuits.NSA.Lift.map₂ (fun x y => p x y) x y)) ↔ ∀ᶠ w in full, p (a (trim i w)) (b (trim j w)) := by
  let r := Reidx.grow (Stage.le_joint_left i j)
  let s := Reidx.grow (Stage.le_joint_right i j)
  replace hx := hx.reidx r
  replace hy := hy.reidx s
  have h : Tr (i.joint j) (Truth (OAI.NumberTheory.RankCircuits.NSA.Lift.map₂ (fun x y => p x y) x y)) (fun t => p (a (r t)) (b (s t))) := rep_truth (Lift.rep_map₂ p hx hy)
  refine h.trans (eventually_congr ((r.eqv.and s.eqv).mono ?_))
  intro w e
  exact iff_of_eq (congrArg₂ p (congrArg a e.1) (congrArg b e.2))

theorem repr_idx : Rep .first idx Sample.idx := rep_germ ..

def scrolls (s : Plane.Sample) :=
  s.tape.flatten.map (List.take (max s.idx (horizonCount s.idx)))

def queue (j : Plane.Stage) : Hy (List (List Letter)) :=
  germ (.bare j) fun s => scrolls s.head

def capacity : (fixed ℕ) := germ .first fun s => s.head.budget

theorem repr_queue (j : Plane.Stage) :
    Rep (.bare j) (queue j) (fun s => scrolls s.head) := rep_germ ..

theorem repr_capacity : Rep .first capacity (fun s => s.head.budget) := rep_germ ..

theorem capacity_large (n : ℕ) : std n ≤ capacity := by
  have h := repr_capacity
  have t : Tr .first (std n ≤ capacity) (fun i => n ≤ i.head.budget) := ple (rep_std .first n) h
  exact t.mpr (plane (Plane.budget_ge fun _ => n))

theorem capacity_small (f : ℕ → ℕ) : (OAI.NumberTheory.RankCircuits.NSA.Lift.map (fun b => f b) capacity) ≤ idx := by
  have h := repr_capacity; have r := repr_idx
  have t : Tr .first ((OAI.NumberTheory.RankCircuits.NSA.Lift.map (fun b => f b) capacity) ≤ idx)
      (fun i => f i.head.budget ≤ i.idx) := ple (Lift.rep_map f h) r
  exact t.mpr (idx_ge _)

theorem queue_short (j : Plane.Stage) : (Truth (OAI.NumberTheory.RankCircuits.NSA.Lift.map₂ (fun l c => l.length ≤ c) (queue j) capacity)) := by
  apply (test₂ (repr_queue j) repr_capacity (fun l c => l.length ≤ c)).mpr
  apply plane (p := fun s => (scrolls (Plane.trim j s)).length ≤ s.budget)
  filter_upwards [Plane.short] with s h
  simpa only [scrolls,List.length_map] using (Plane.trim_prefix j s).length_le.trans h

theorem queue_bound (j : Plane.Stage) :
    (Truth (OAI.NumberTheory.RankCircuits.NSA.Lift.map₂ (fun l h => ∀ b ∈ l, b.length ≤ h) (queue j) horizonN)) := by
  have r := repr_idx
  have t : Rep .first horizonN (fun i => max i.idx (horizonCount i.idx)) := by
    unfold horizonN
    exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r)
  apply (test₂ (repr_queue j) t (fun l h => ∀ b ∈ l, b.length ≤ h)).mpr
  exact .of_forall fun _ _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact List.length_take_le ..

theorem queue_mono {i j : Plane.Stage} (h : i ≤ j) :
    (Truth (OAI.NumberTheory.RankCircuits.NSA.Lift.map₂ (fun l m => l <+: m) (queue i) (queue j))) := by
  apply (test₂ (repr_queue i) (repr_queue j) (· <+: ·)).mpr
  apply plane (p := fun s => scrolls (Plane.trim i s) <+: scrolls (Plane.trim j s))
  filter_upwards [Plane.Stage.le_iff.mp h] with s hs
  rw [← Plane.trim_trim hs]
  exact (Plane.trim_prefix ..).map _

theorem queue_hits (x : Hy Letter) : ∃ j, (Truth (OAI.NumberTheory.RankCircuits.NSA.Lift.map₂ (fun x l => x ∈ l.flatten) x (queue j))) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  let ask (s : Plane.Sample) :=
    (List.range (max s.idx (horizonCount s.idx))).map fun z => a ⟨s,z⟩
  refine ⟨j.horizon.next, ?_⟩
  have p := (test₂ h (repr_queue j.horizon.next) (fun x l => x ∈ l.flatten)).mpr (by
    filter_upwards [plane (Plane.capture j.horizon ask), j.small] with w hw hz
    refine List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hw, ?_⟩
    rw [List.take_of_length_le]
    · exact List.mem_map_of_mem (List.mem_range.mpr hz)
    · simp only [ask,List.length_map,List.length_range]
      exact le_rfl)
  exact p

end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Slow
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter Growth

private theorem small_bot {x : Hy ℝ} :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 x 1 ↔ (⊥ : Scale).Tiny x := by
  unfold Scale.Tiny
  rw [Scale.v_bot]
  exact Iff.rfl

private theorem small_recip {g x : Hy ℝ} (p : 0 < x) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much g 1 x ↔
      OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much g x⁻¹ 1 := by
  constructor
  · intro h k
    exact h (by simpa [p.ne'] using Grow.mul k (Grow.refl x))
  · intro h k
    exact h (by simpa [p.ne'] using Grow.mul k (Grow.refl x⁻¹))

def Slow : Filter (fixed ℝ) where
  sets := {s | ∃ c : (fixed ℝ), ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 c 1)) ∧ ∀ ε, 0 < ε → ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 ε 1)) → c ≤ ε → ε ∈ s}
  univ_sets := ⟨0, small_bot.mpr (Scale.tiny_zero _), fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨c,h,u⟩ sub
    exact ⟨c,h,fun ε p t r => sub (u ε p t r)⟩
  inter_sets := by
    rintro _ _ ⟨c,h,u⟩ ⟨d,g,v⟩
    exact ⟨max c d,small_bot.mpr ((small_bot.mp h).max (small_bot.mp g)),fun ε p t r =>
      ⟨u ε p t ((le_max_left _ _).trans r),v ε p t ((le_max_right _ _).trans r)⟩⟩

def Swell : Filter (fixed ℝ) := Slow.map (·⁻¹)

theorem eventually_slow_iff {P : (fixed ℝ) → Prop} :
    (∀ᶠ ε in Slow, P ε) ↔ ∃ c : (fixed ℝ), ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 c 1)) ∧ ∀ ε, 0 < ε → ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 ε 1)) → c ≤ ε → P ε :=
  Iff.rfl

instance : Slow.NeBot := by
  rw [neBot_iff]
  intro eq
  obtain ⟨c,h,u⟩ := (eventually_slow_iff (P := fun _ => False)).mp (eq.symm ▸ eventually_bot)
  obtain ⟨ε,p,t⟩ := Scale.exists_tiny ⊥
  exact u (max c ε) (p.trans_le (le_max_right ..)) (small_bot.mpr ((small_bot.mp h).max t)) (le_max_left ..)

instance : Swell.NeBot := by unfold Swell; infer_instance

private theorem upper_seq_tiny (c : ℕ → (fixed ℝ)) (h : ∀ i, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (c i) 1)) :
    ∃ b : (fixed ℝ), ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 b 1)) ∧ ∀ i, c i ≤ b := by
  let v := (⊥ : Scale).v
  obtain ⟨b,hb⟩ := saturation (I := (fixed ℝ)) (fun i b => c i ≤ b ∧ |b| < (v ^ i)⁻¹)
    (fun i => legal_fun fun _ _ q =>
      (legal_and.map (legal_truth.map (Lift.plot_map₂ (fun a b : ℝ => a ≤ b) (legal_all (c i)).plot q))).app
        (legal_truth.map (Lift.plot_map₂ (fun a b : ℝ => a < b) (legal_abs.map q) (legal_all (v ^ i)⁻¹).plot))) (by
      intro n
      obtain ⟨j,_,m⟩ := Finset.exists_max_image (Finset.range (n+1)) c (by simp)
      have t := small_bot.mp (h j)
      exact ⟨c j, fun i hi => ⟨m _ (Finset.mem_range.mpr (by omega)), Scale.tiny_iff.mp t _⟩⟩)
  have t : (⊥ : Scale).Tiny b := Scale.tiny_iff.mpr (fun n => (hb n).2)
  exact ⟨b,small_bot.mpr t,fun n => (hb n).1⟩

instance : CountableInterFilter Slow where
  countable_sInter_mem := by
    intro S h m
    rcases S.eq_empty_or_nonempty with e | hs
    · rw [e, Set.sInter_empty]
      exact Slow.univ_sets
    obtain ⟨f,rfl⟩ := h.exists_eq_range hs
    choose c hc u using fun i => (eventually_slow_iff (P := (· ∈ f i))).mp (m _ ⟨i,rfl⟩)
    obtain ⟨b,t,hb⟩ := upper_seq_tiny c hc
    refine ⟨b,t,fun ε p q e => Set.mem_sInter.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    exact u i ε p q ((hb i).trans e)

instance : CountableInterFilter Swell := by unfold Swell; infer_instance

theorem slow_pos : ∀ᶠ ε in Slow, 0 < ε := ⟨0,small_bot.mpr (Scale.tiny_zero _),fun _ p _ _ => p⟩
theorem slow_tiny : ∀ᶠ ε in Slow, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 ε 1) := ⟨0,small_bot.mpr (Scale.tiny_zero _),fun _ _ q _ => q⟩
theorem slow_ge {c : (fixed ℝ)} (h : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 c 1)) : ∀ᶠ ε in Slow, c ≤ ε := ⟨_,h,fun _ _ _ => id⟩

theorem via_slow {P : (fixed ℝ) → Prop} (h : ∀ᶠ ε in Slow, P ε⁻¹) : ∀ᶠ q in Swell, P q := h
theorem via_swell {P : (fixed ℝ) → Prop} (h : ∀ᶠ q in Swell, P q⁻¹) : ∀ᶠ ε in Slow, P ε :=
  by simpa only [Swell, eventually_map, inv_inv] using h

theorem swell_pos : ∀ᶠ q in Swell, 0 < q := via_slow (slow_pos.mono fun _ p => inv_pos.mpr p)
theorem swell_inf : ∀ᶠ q in Swell, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 1 q) :=
  via_slow ((slow_pos.and slow_tiny).mono fun _ h => (small_recip (inv_pos.mpr h.1)).mpr (by rw [inv_inv]; exact h.2))

theorem swell_le {c : (fixed ℝ)} (hc : 0 < c) (h : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 1 c)) : ∀ᶠ q in Swell, q ≤ c := by
  apply via_slow
  filter_upwards [slow_pos, slow_ge ((small_recip hc).mp h)] with ε p g
  exact (inv_le_comm₀ p hc).mpr g

theorem swell_tiny {x : (fixed ℝ)} (h : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 x 1)) : ∀ᶠ q in Swell, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q x 1) := by
  obtain ⟨k,hk⟩ := saturation (I := (fixed ℝ))
    (fun n q => 2 ^ n < q ∧ max 2 |q| ^ n * |x| < |(1:(fixed ℝ))|)
    (fun n => legal_fun fun _ _ q => by
      have a := legal_truth.map (Lift.plot_map₂ (fun a b : ℝ => a < b) (legal_all ((2 : Hy ℝ) ^ n)).plot q)
      have b := Lift.plot_map₂ (fun a b : ℝ => max a b) (legal_all (2 : Hy ℝ)).plot (legal_abs.map q)
      have e := Lift.plot_map (fun a : ℝ => a ^ n) b
      have f := Lift.plot_map₂ (fun a b : ℝ => a * b) e (legal_all |x|).plot
      exact (legal_and.map a).app (legal_truth.map
        (Lift.plot_map₂ (fun a b : ℝ => a < b) f (legal_all |(1 : Hy ℝ)|).plot)))
    (by
      intro n
      refine ⟨2 ^ (n+1), fun m hmn => ⟨pow_lt_pow_right₀ (by norm_num) (by omega), ?_⟩⟩
      have two : (⊥ : Scale).Mod 2 := by simpa only [one_add_one_eq_two] using (Scale.mod_one ⊥).add (Scale.mod_one ⊥)
      have a := two.pow (n+1)
      have b := (two.max a.abs).pow m
      have r := (small_bot.mp h).abs.mul_mod b
      have t := OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt (small_bot.mpr r)
      rw [mul_comm, abs_mul, abs_abs, abs_of_nonneg (by positivity : 0 ≤ max (2 : Hy ℝ) |2^(n+1)| ^ m)] at t
      exact t)
  have pk : 0 < k := lt_trans (by norm_num) (hk 0).1
  have g : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 1 k) := by
    rintro ⟨n,hn⟩
    norm_num [abs_of_pos pk] at hn
    exact (hk n).1.not_ge hn
  have t : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much k x 1) := by
    rintro ⟨n,hn⟩
    exact (hk n).2.not_ge hn
  filter_upwards [swell_pos,swell_le pk g] with q p w
  exact fun a => t (Grow.change a (Grow.base_of_le (by rwa [abs_of_pos p,abs_of_pos pk])))

theorem swell_lt (G : Scale) (h : ⊥ < G) : ∀ᶠ q in Swell, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q 1 G.v) := by
  have m := Scale.lt_def.mp h
  rw [Scale.v_bot] at m
  filter_upwards [swell_tiny ((small_recip G.v_pos).mp m)] with q e
  exact (small_recip G.v_pos).mpr e

theorem slow_tiny' {x : (fixed ℝ)} (h : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 x 1)) : ∀ᶠ ε in Slow, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (ε⁻¹) x 1) :=
  by simpa only [Swell, eventually_map] using (swell_tiny h)

theorem slow_lt (G : Scale) (h : ⊥ < G) : ∀ᶠ ε in Slow, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (ε⁻¹) 1 G.v) :=
  by simpa only [Swell, eventually_map] using (swell_lt G h)

end OAI.NumberTheory.RankCircuits.NSA
end
end


-- OAI.NumberTheory.RankCircuits.Pas.Mahler.Band
section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix hiding zpow_add

variable {R ι : Type*} [Fintype ι] {m d : ℕ}

section
variable [Ring R] {z : ι → ℤ}

omit [Fintype ι] in
lemma IsMahler.eval_vec {f : ℤ → R} (hf : IsMahler m f) (z : ι → ℤ) :
    Pas.icast R (binM m z) *ᵥ (fun j : Fin m => mcoeff f j) = fun i => f (z i) := by
  funext i
  simpa only [mulVec, dotProduct, icast_apply, binM_apply, zsmul_eq_mul] using
    (hf.newton (z i)).symm

lemma recover_vec {B : Matrix (Fin m) ι ℤ} {c : ℤ} (hinv : B * binM m z = c • 1)
    {f : ℤ → R} (hf : IsMahler m f) :
    icast R B *ᵥ (fun i => f (z i)) = c • (fun j : Fin m => mcoeff f j) := by
  rw [← hf.eval_vec, mulVec_mulVec, ← icast_mul, hinv, icast_zsmul, icast_one,
    smul_mulVec, one_mulVec]

lemma conjugate_band [DecidableEq ι] {B : Matrix (Fin m) ι ℤ} {c : ℤ}
    (hinv : B * binM m z = c • 1)
    {f : ℤ → R} (hf : IsMahler d f) (i j : Fin m) (h : j.val + d ≤ i.val) :
    (icast R B * diagonal (fun a => f (z a)) * icast R (binM m z)) i j = 0 := by
  let g (x : ℤ) := f x * ((Ring.choose x j : ℤ) : R)
  have hg : IsMahler (j.val + d) g :=
    (hf.mul ((isMahler_choose j).cast R)).mono (by omega)
  have hv := congrFun (recover_vec hinv (hg.mono (show j.val + d ≤ m by omega))) i
  rw [Pi.smul_apply, hg.coeff_eq_zero h, smul_zero] at hv
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [diagonal_mul]
  exact hv

end

omit [Fintype ι] in
lemma map_icast {κ S : Type*} [Ring R] [Ring S] (q : R →+* S) (A : Matrix ι κ ℤ) :
    (icast R A).map q = icast S A := by
  ext i j; simp [icast_apply]

section
variable [CommRing R]
open fwdDiff

lemma diff_iter_unit (u : Rˣ) (d : ℕ) (x : ℤ) :
    Δ_[1] ^[d] (fun z : ℤ => (↑(u^z) : R)) x = (↑(u^x) : R) * (u-1 : R)^d := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, zpow_add, zpow_one,
      Units.val_mul, ← sub_mul, pow_succ', ← mul_assoc, mul_sub, mul_one]

lemma isMahler_unit_mod (I : Ideal R) (u : Rˣ) (hu : (u-1 : R) ∈ I) (d : ℕ) :
    IsMahler d (fun z => Ideal.Quotient.mk (I^d) (↑(u^z) : R)) := by
  funext x
  rw [diff_iter_map, diff_iter_unit, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hu _)

lemma conjugate_unit_mem [DecidableEq ι] {z : ι → ℤ}
    {B : Matrix (Fin m) ι ℤ} {c : ℤ} (hinv : B * binM m z = c • 1)
    (I : Ideal R) (u : Rˣ) (hu : (u-1 : R) ∈ I) (a b : ℤ) (i j : Fin m) :
    (icast R B * diagonal (fun t => (↑(u^(a*z t + b)) : R)) *
      icast R (binM m z)) i j ∈ I ^ (i.val - j.val) := by
  by_cases h : j.val ≤ i.val
  · let q := Ideal.Quotient.mk (I ^ (i.val - j.val))
    have hd (f : ι → R) : (diagonal f).map q = diagonal (fun t => q (f t)) := by
      ext; simp [diagonal_apply, apply_ite q]
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    show q _ = _
    rw [← Matrix.map_apply (f := q), Matrix.map_mul, Matrix.map_mul, map_icast, map_icast, hd]
    exact conjugate_band hinv ((isMahler_unit_mod I u hu (i.val-j.val)).affine a b) i j (by omega)
  rw [show i.val - j.val = 0 by omega]
  simp

end

section
variable [Ring R] [DecidableEq ι]

lemma interp_comm_col {f : ℤ → R} (hf : IsMahler d f) (z : ι → ℤ) (i : ι)
    (j : Fin m) (h : j.val + d ≤ m) :
    ((icast R (interpM m z) * diagonal (fun a : Fin m => f a) -
      diagonal (fun a => f (z a)) * icast R (interpM m z)) *
      icast R (pasM m)) i j = 0 := by
  rw [Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero, Matrix.mul_assoc, Matrix.mul_assoc,
    ← icast_mul, interpM_mul_pasM, diagonal_mul, Matrix.mul_apply]
  simp only [diagonal_mul]
  have hg : IsMahler m (fun x => f x * ((Ring.choose x j : ℤ) : R)) :=
    (hf.mul ((isMahler_choose j).cast R)).mono (by omega)
  exact hg.interp_mul (z i)

end

end OAI.NumberTheory.RankCircuits.Pas
end

-- OAI.NumberTheory.RankCircuits.Pas.Mahler.Newton
section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

variable {m : ℕ}

lemma reverse_scaled_inverse {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {d : ℤ} (hd : d ≠ 0)
    {A : Matrix ι κ ℤ} {B : Matrix κ ι ℤ} (h : A * B = d • 1) :
    B * A = d • 1 := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hb : (d : ℚ)⁻¹ • icast ℚ B * icast ℚ A = 1 := by
    apply (Matrix.mul_eq_one_comm_of_equiv e).mp
    rw [Matrix.mul_smul, ← icast_mul, h, icast_zsmul, icast_one,
      ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hdq]
  rw [Matrix.smul_mul, ← icast_mul, inv_smul_eq_iff₀ hdq, Int.cast_smul_eq_zsmul] at hb
  rw [← icast_one, ← icast_zsmul] at hb
  ext i j
  exact (Int.cast_injective (α := ℚ)) (congrFun (congrFun hb i) j)

def twinJoin {α : Type*} (a b : Fin m → α) (i : Fin (2*m)) : α :=
  let p := (twinEquiv m).symm i
  (if p.1 then b else a) p.2

lemma twinJoin_first {α : Type*} (a b : Fin m → α) (i : Fin m) :
    twinJoin a b (fstRow i) = a i := by simp [twinJoin, fstRow]

lemma twinJoin_second {α : Type*} (a b : Fin m → α) (i : Fin m) :
    twinJoin a b (sndRow i) = b i := by simp [twinJoin, sndRow]

private lemma pas_surj (u : Fin m → ℤ) :
    ∃ v : Fin m → ℤ, ∀ i, ∑ j, pasM m i j * v j = u i := by
  refine ⟨diffM m *ᵥ u, fun i => ?_⟩
  show (pasM m *ᵥ diffM m *ᵥ u) i = _
  rw [mulVec_mulVec, pasM_mul_diffM, one_mulVec]

private lemma block_inv {ι : Type*} [DecidableEq ι]
    (e : Fin (2*m) ≃ ι) (N : Matrix ι (Fin (2*m)) ℤ)
    {d : ℤ} (g : Fin m → ℤ) (hg : ∀ i, g i ∣ d)
    (h11 : ∀ i j, N (e (fstRow i)) (fstRow j) = pasM m i j)
    (h12 : ∀ i j, N (e (fstRow i)) (sndRow j) = 0)
    (h22 : ∀ i j, N (e (sndRow i)) (sndRow j) = g i * pasM m i j) :
    ∃ B : Matrix (Fin (2*m)) ι ℤ, N * B = d • 1 := by
  choose c hc using hg
  have H (u : ι → ℤ) : ∃ v : Fin (2*m) → ℤ, ∀ i, ∑ j, N i j * v j = u i * d := by
    obtain ⟨a, ha⟩ := pas_surj (fun i => u (e (fstRow i)))
    let loss (i) := ∑ j, N (e (sndRow i)) (fstRow j) * a j
    obtain ⟨b, hb⟩ := pas_surj (fun i => c i * (u (e (sndRow i)) - loss i))
    refine ⟨twinJoin (fun j => a j * d) b, fun i => ?_⟩
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [sum_twin]
    simp only [twinJoin_first, twinJoin_second, ← mul_assoc, ← Finset.sum_mul]
    induction k using twinCases with
    | h₁ i => simp [h11, h12, ha]
    | h₂ i =>
      simp_rw [h22, mul_assoc (g i), ← Finset.mul_sum, hb, ← mul_assoc, ← hc]
      show loss i * d + d * (u (e (sndRow i)) - loss i) = _
      ring
  choose b hb using fun j : ι => H (fun i => (1 : Matrix ι ι ℤ) i j)
  refine ⟨of (fun i j => b j i), ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm d]
  exact hb j i

structure NewtonData {ι κ : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder κ]
    [Fintype κ] (E : Matrix ι κ ℤ) (e : κ ≃ ι) (d : ℤ) where
  U : Matrix κ κ ℤ
  N : Matrix ι κ ℤ
  B : Matrix κ ι ℤ
  upper : ∀ i j, j < i → U i j = 0
  lower : ∀ i j, i < j → N (e i) j = 0
  factor : E * U = N
  right : N * B = d • 1
  left : B * N = d • 1

private lemma block_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℤ) (e : Fin (2*m) ≃ ι) {d : ℤ} (hd : d ≠ 0)
    (g : Fin m → ℤ) (hg : ∀ i, g i ∣ d)
    (f : Fin (2*m) → ℤ → ℤ) (hf : ∀ j, IsMahler (j.val + 1) (f j))
    (h11 : ∀ i j, f (fstRow j) (z (e (fstRow i))) = pasM m i j)
    (h12 : ∀ i j, f (sndRow j) (z (e (fstRow i))) = 0)
    (h22 : ∀ i j, f (sndRow j) (z (e (sndRow i))) = g i * pasM m i j) :
    Nonempty (NewtonData (binM (2*m) z) e d) := by
  let U : Matrix (Fin (2*m)) (Fin (2*m)) ℤ := of (fun i j => mcoeff (f j) i)
  let N := of (fun i j => f j (z i))
  obtain ⟨B, hB⟩ := block_inv e N g hg h11 h12 h22
  refine ⟨⟨U, N, B, fun i j h => (hf j).coeff_eq_zero h, ?_, ?_, hB,
    reverse_scaled_inverse e.symm hd hB⟩⟩
  · intro i j hij
    change f j (z (e i)) = 0
    induction i using twinCases <;> induction j using twinCases <;>
      simp only [Fin.lt_def, val_fstRow, val_sndRow] at hij
    · rw [h11, pasM_apply, Nat.choose_eq_zero_of_lt hij, Nat.cast_zero]
    · rw [h12]
    · omega
    · rw [h22, pasM_apply, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · ext i j
    simpa only [N, U, Matrix.mul_apply, binM_apply, of_apply, smul_eq_mul] using
      (((hf j).mono j.isLt).newton (z i)).symm

private def pos (m : ℕ) (t : ℤ) (r : Bool) (x : ℤ) : ℤ :=
  if r then m - 1 + t - x else x - t

private lemma pos_index (t : ℤ) (r : Bool) (i : Fin m) :
    pos m t r ((orient r i : ℤ) + t) = i := by
  cases r
  · simp [pos, orient]
  · change (m : ℤ) - 1 + t - (i.rev + t) = _
    have := Fin.val_rev i
    omega

private lemma pos_mahler (m j : ℕ) (t : ℤ) (r : Bool) :
    IsMahler (j+1) (fun x => Ring.choose (pos m t r x) j) := by
  cases r
  · exact (isMahler_choose j).shift (-t)
  · refine ((isMahler_choose j).affine (-1) (m-1+t)).congr (fun x => ?_)
    congr 1
    simp [pos]; omega

private lemma g_dvd {t u : ℤ} {k : ℕ} (h : m ≤ (t-u).natAbs)
    (hk : (t-u).natAbs + 2*m ≤ k) (r : Bool) (i : Fin m) :
    Ring.choose (pos m t r (i+u)) m ∣ denom k := by
  cases r <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] <;>
    apply choose_dvd_denom <;> omega

theorem twin_newton (t : Bool → ℤ) (h : m ≤ (t true - t false).natAbs)
    {k : ℕ} (hk : (t true - t false).natAbs + 2*m ≤ k)
    (b : Bool) (rev : Bool → Bool) :
    Nonempty (NewtonData (binM (2*m) (twinNode t)) (twinOrder b rev) (denom k)) := by
  let p (b) := pos m (t b) (rev b)
  let G (x) := Ring.choose (p b x) m
  let g (i : Fin m) := G (orient (rev (!b)) i + t (!b))
  let f : Fin (2*m) → ℤ → ℤ := twinJoin (fun j x => Ring.choose (p b x) j)
    (fun j x => G x * Ring.choose (p (!b) x) j)
  have he : (t b - t (!b)).natAbs = (t true - t false).natAbs := by
    cases b <;> simp
    omega
  refine block_data _ _ (denom_pos k).ne' g (fun i =>
    g_dvd (t := t b) (u := t (!b)) (he.symm ▸ h) (by rw [he]; exact hk) _ _) f ?_ ?_ ?_ ?_
  · intro j
    induction j using twinCases with
    | h₁ j => rw [val_fstRow]; unfold f; rw [twinJoin_first]; exact pos_mahler ..
    | h₂ j =>
      rw [val_sndRow]
      unfold f; rw [twinJoin_second]
      exact ((pos_mahler m m (t b) (rev b)).mul
        (pos_mahler m j (t (!b)) (rev (!b)))).mono (by omega)
  · simp only [f, twinJoin_first, twinOrder_first, twinNode, p, pos_index, pasM_apply,
      Ring.choose_natCast, implies_true]
  · intro i j
    simp only [f, twinJoin_second, twinOrder_first, twinNode, G, p, pos_index,
      Ring.choose_natCast, Nat.choose_eq_zero_of_lt i.isLt, Nat.cast_zero, zero_mul]
  · simp only [f, twinJoin_second, twinOrder_second, twinNode, p, pos_index, g, pasM_apply,
      Ring.choose_natCast, implies_true]

theorem twin_inverse (t : Bool → ℤ) (h : m ≤ (t true - t false).natAbs)
    {k : ℕ} (hk : (t true - t false).natAbs + 2*m ≤ k) :
    ∃ B : Matrix (Fin (2*m)) (Twin m) ℤ,
      binM (2*m) (twinNode (m := m) t) * B = denom k • 1 ∧
      B * binM (2*m) (twinNode (m := m) t) = denom k • 1 := by
  obtain ⟨D⟩ := twin_newton t h hk false (fun _ => false)
  have hB : binM (2*m) (twinNode (m := m) t) * (D.U * D.B) = denom k • 1 := by
    rw [← Matrix.mul_assoc, D.factor, D.right]
  exact ⟨_, hB, reverse_scaled_inverse (twinEquiv m) (denom_pos k).ne' hB⟩

end OAI.NumberTheory.RankCircuits.Pas

end

-- OAI.NumberTheory.RankCircuits.Torque.Prism.Rail
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Pas

structure Route where
  first : Bool
  rev : Bool → Bool

namespace Route

instance : Inhabited Route := ⟨⟨false, fun _ => false⟩⟩

def natural : Route := ⟨false, fun _ => false⟩

variable {m : ℕ}

def pos (r : Route) : Twin m ≃ Fin (2*m) :=
  (twinOrder r.first r.rev).symm

lemma pos_apply (r : Route) (b : Bool) (i : Fin m) :
    (r.pos (b,i)).val = (if b = r.first then 0 else m) + (orient (r.rev b) i).val := by
  have e (z) : orient z (orient z i) = i := by cases z <;> simp [orient]
  unfold pos
  split
  · subst b
    have h := twinOrder_first r.first r.rev (orient (r.rev r.first) i)
    rw [e] at h
    rw [← h, Equiv.symm_apply_apply, val_fstRow, zero_add]
  · rename_i ne
    have he : b = !r.first := by revert ne; cases b <;> cases r.first <;> decide
    subst b
    have h := twinOrder_second r.first r.rev (orient (r.rev (!r.first)) i)
    rw [e] at h
    rw [← h, Equiv.symm_apply_apply, val_sndRow]

@[simp] lemma pos_natural : natural.pos = twinEquiv m := by
  apply Equiv.ext
  rintro ⟨(_|_),i⟩
  · apply Fin.ext
    rw [pos_apply, ← fstRow, val_fstRow]
    simp [natural, orient]
  · apply Fin.ext
    rw [pos_apply, ← sndRow, val_sndRow]
    simp [natural, orient]

end Route

def offsets (g : ℤ) (b : Bool) : ℤ := if b then g else 0

@[simp] lemma offsets_false (g : ℤ) : offsets g false = 0 := rfl
@[simp] lemma offsets_true (g : ℤ) : offsets g true = g := rfl

def twinZ {m : ℕ} (g : ℤ) : Twin m → ℤ := twinNode (offsets g)

@[simp] lemma twinZ_false {m} (g : ℤ) (i : Fin m) : twinZ g (false,i) = i := by
  simp [twinZ, twinNode]

@[simp] lemma twinZ_true {m} (g : ℤ) (i : Fin m) : twinZ g (true,i) = i + g := rfl

structure Rail (S : Type*) (m : ℕ) where
  strip : Port S (Twin m)
  gap : S → ℤ
  stable : strip.Free gap

namespace Rail

variable {S : Type*} {m : ℕ} (R : Rail S m)

def bit := R.strip.sub .fst

def page := R.strip.sub .snd

lemma get_eq (s : S) : R.strip.get s = (R.bit.get s,R.page.get s) := rfl

lemma orth : R.bit.Orth R.page := Port.fst_orth_snd.inside R.strip

@[simp] lemma bit_put (s : S) (a : Twin m) : R.bit.get (R.strip.put s a) = a.1 := by
  change (R.strip.get _).1 = _
  rw [Port.get_put]
@[simp] lemma page_put (s : S) (a : Twin m) : R.page.get (R.strip.put s a) = a.2 := by
  change (R.strip.get _).2 = _
  rw [Port.get_put]

lemma put_bit (s : S) (b) : R.bit.put s b = R.strip.put s (b, R.page.get s) := rfl

lemma put_page (s : S) (i) : R.page.put s i = R.strip.put s (R.bit.get s, i) := rfl

@[simp] lemma gap_put (s a) : R.gap (R.strip.put s a) = R.gap s := R.stable ..

@[simp] lemma gap_put_bit (s b) : R.gap (R.bit.put s b) = R.gap s := R.gap_put ..

@[simp] lemma gap_put_page (s i) : R.gap (R.page.put s i) = R.gap s := R.gap_put ..

def Fits (k : ℕ) : Prop :=
  ∀ s, m ≤ (R.gap s).natAbs ∧ (R.gap s).natAbs + 2*m ≤ k

def node (s : S) : ℤ := twinZ (R.gap s) (R.strip.get s)

@[simp] lemma node_put (s a) : R.node (R.strip.put s a) = twinZ (R.gap s) a := by simp [node, Port.get_put]

lemma node_eq (s) : R.node s = R.page.get s + (if R.bit.get s then R.gap s else 0) := rfl

def index (s : S) := twinEquiv m (R.strip.get s)

@[simp] lemma index_put (s a) : R.index (R.strip.put s a) = twinEquiv m a := by simp [index, Port.get_put]

def pos (r : S → Route) (s : S) := (r s).pos (R.strip.get s)

@[simp] lemma pos_natural : R.pos (fun _ => .natural) = R.index := by
  funext s
  simp [pos, index]

lemma pos_put {r} (h : R.strip.Free r) (s a) : R.pos r (R.strip.put s a) = (r s).pos a := by
  rw [pos, h, Port.get_put]

def Affine (v : S → ℤ) : Prop :=
  ∀ s, ∃ a b : ℤ, ∀ i, v (R.strip.put s i) = a * R.node (R.strip.put s i) + b

lemma affine_node : R.Affine R.node := fun _ => ⟨1, 0, by simp⟩

lemma affine_free {v : S → ℤ} (h : R.strip.Free v) : R.Affine v :=
  fun s => ⟨0, v s, fun _ => by rw [h, zero_mul, zero_add]⟩

def Ordered {α : Type*} [Preorder α] (r : S → Route) (v : S → α) : Prop :=
  ∀ s t, R.strip.Fiber s t → R.pos r s ≤ R.pos r t → v s ≤ v t

def fromPair (b : Port S Bool) (p : Port S (Fin m)) (o : b.Orth p)
    (gap : S → ℤ) (bg : b.Free gap) (pg : p.Free gap) : Rail S m :=
  ⟨b.pair p o, gap, bg.pair pg o⟩

@[simp] lemma bit_fromPair (b p o gap bg pg) :
    (fromPair b p o gap bg pg : Rail S m).bit = b := b.pair_sub_fst p o
@[simp] lemma page_fromPair (b p o gap bg pg) :
    (fromPair b p o gap bg pg : Rail S m).page = p := b.pair_sub_snd p o

end Rail
end OAI.NumberTheory.RankCircuits.Prism

end
end

-- OAI.NumberTheory.RankCircuits.Torque.Sticky.Rank
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sticky

inductive Bin
| main
| store
deriving DecidableEq, Repr

open Bin

def IsSign (x : ℝ) := x = 1 ∨ x = -1

lemma IsSign.abs {x} (h : IsSign x) : |x| = 1 := by rcases h with rfl | rfl <;> simp
lemma IsSign.square {x} (h : IsSign x) : x^2 = 1 := by rcases h with rfl | rfl <;> norm_num
lemma IsSign.le {x} (h : IsSign x) : x ≤ 1 := (le_abs_self _).trans h.abs.le
lemma IsSign.ge {x} (h : IsSign x) : -1 ≤ x := (abs_le.mp h.abs.le).1

abbrev Label := Bin → ℝ → ℝ → ℝ

structure Card where
  b : Bin → ℝ
  m : Bin → ℝ

theorem Card.ext {a b : Card} (hb : a.b = b.b) (hm : a.m = b.m) : a = b := by
  cases a
  cases b
  cases hb
  cases hm
  rfl

def Card.stripe (A : Card) (k : ℝ) : Label := fun i v z => k*v + A.b i + A.m i*z

structure Dir where
  d : ℝ
  m : Bin → ℝ
  sign : IsSign d
  slope (i) : IsSign (m i)

def Dir.b (D : Dir) : Bin → ℝ
  | main => D.d
  | store => -D.d

namespace Card

structure Sorted (A : Card) (D : Dir) (h : ℝ) : Prop where
  gap : |A.m main| + |A.m store| ≤ D.d * (A.b main - A.b store)
  slope (i) : h ≤ D.m i * A.m i

def rank (A : Card) (D : Dir) (h : ℝ) : Card :=
  ⟨fun i => A.b i - h * D.b i, fun i => A.m i - h * D.m i⟩

lemma Sorted.weaken {A : Card} {D h h'} (q : A.Sorted D h) (l : h' ≤ h) :
    A.Sorted D h' := ⟨q.gap, fun i => l.trans (q.slope i)⟩

lemma Sorted.slope_eq {A : Card} {D} (q : A.Sorted D 0) (i) :
    |A.m i| = D.m i * A.m i := by
  rw [← abs_of_nonneg (q.slope i)]
  rw [abs_mul, (D.slope i).abs, one_mul]

lemma Sorted.after {A : Card} {D h} (q : A.Sorted D h) (l : 0 ≤ h) :
    (A.rank D h).Sorted D 0 := by
  have sm i : 0 ≤ D.m i * (A.rank D h).m i := by
    dsimp [rank]
    linear_combination q.slope i + h*(D.slope i).square
  have ab i : |(A.rank D h).m i| = |A.m i| - h := by
    calc
      _ = |D.m i * (A.rank D h).m i| := by rw [abs_mul, (D.slope i).abs, one_mul]
      _ = _ := by
        rw [abs_of_nonneg (sm i), (q.weaken l).slope_eq]
        dsimp [rank]
        linear_combination -h*(D.slope i).square
  refine ⟨?_, sm⟩
  rw [ab, ab]
  dsimp [rank, Dir.b]
  linear_combination q.gap + 2*h*D.sign.square

def lift (A : Card) (c : ℝ) : Card :=
  ⟨fun i => A.b i + c, A.m⟩

end Card

def bump (s t h : ℝ) : Bin → ℝ
  | main => s*(t+2*h)
  | store => 0

namespace Card

def pulse (A : Card) (s t h : ℝ) : Card :=
  ⟨fun i => A.b i + bump s t h i, fun i => A.m i + s*h⟩

def revert (A : Card) (s t h : ℝ) : Card :=
  ⟨fun i => A.b i - bump s t h i, A.m⟩

def kick (A : Card) (s t h : ℝ) (D : Dir) :=
  ((A.pulse s t h).rank D h).revert s t h

lemma b_kick (A : Card) (s t h D i) :
    (A.kick s t h D).b i = A.b i - h*D.b i := by
  dsimp [kick, revert, rank, pulse]
  ring

lemma m_kick (A : Card) (s t h D i) :
    (A.kick s t h D).m i = A.m i + s*h - h*D.m i := rfl

end Card

def halfSum (f g : Label) : Label := fun i v z => (f i v z + g i v z) / 2

end OAI.NumberTheory.RankCircuits.Sticky
end
end

-- OAI.NumberTheory.RankCircuits.Torque.Velocity.Kit
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

abbrev UnitSeg (t : ℝ) : Prop := 0 ≤ t ∧ t ≤ 1

lemma UnitSeg.compl {t} (h : UnitSeg t) : UnitSeg (1-t) :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
lemma half : UnitSeg (1/2) := by constructor <;> norm_num

def fold {P} [Lattice P] (s : ℝ) (x y : P) : P :=
  if s < 0 then x ⊓ y else x ⊔ y
@[simp] lemma fold_self {P} [Lattice P] (s : ℝ) (x : P) :
    fold s x x = x := by simp [fold]

class Kit (P : Type*) [Lattice P] [Zero P] where

  D : P → P → ℝ

  seg : P → P → ℝ → P

  shift : P → ℝ → P

  tr : P → ℝ
  D_nn (x y : P) : 0 ≤ D x y
  D_zero {x y : P} : D x y = 0 ↔ x = y
  D_sym (x y : P) : D x y = D y x
  cat (x y z : P) {t} : UnitSeg t →
    D (seg x y t) z ≤ (1-t) * D x z + t * D y z - t*(1-t) * D x y
  D_seg (x y : P) {s t} : UnitSeg s → UnitSeg t →
    D (seg x y s) (seg x y t) = (s-t)^2 * D x y
  seg_mono {x y u v : P} {t} : UnitSeg t → x ≤ u → y ≤ v → seg x y t ≤ seg u v t
  sorting (x y u v : P) : D (x ⊓ y) (u ⊓ v) + D (x ⊔ y) (u ⊔ v) ≤ D x u + D y v
  D_top (x y : P) : D x (x ⊔ y) + D (x ⊔ y) y = D x y
  D_bot (x y : P) : D x (x ⊓ y) + D (x ⊓ y) y = D x y
  D_sort (x y : P) : D (x ⊓ y) (x ⊔ y) = D x y
  fold_seg (x y : P) {t} : UnitSeg t →
    fold (t-1/2) (seg x y t) (seg x y (1-t)) = seg (x ⊓ y) (x ⊔ y) t
  D_shift (x y : P) (c : ℝ) :
    D (shift x c) y = D x y + 2*c*(tr x - tr y) + c^2
  tr_shift (x : P) (c : ℝ) : tr (shift x c) = tr x + c
  tr_zero : tr (0:P) = 0
  tr_strict {x y : P} : x < y → tr x < tr y

  D_taylor (x y : P) (c : ℝ) :
    |D (shift x c ⊔ y) y - D (x ⊔ y) y - 2*c*(tr (x ⊔ y) - tr y)| ≤ c^2

  D_tail (x y : P) (ε : ℝ) (h : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T, D (shift x (-t) ⊔ y) y ≤ ε

export Kit (D seg shift tr D_nn D_zero D_sym cat D_seg seg_mono sorting D_top D_bot
  D_sort fold_seg D_shift tr_shift tr_zero tr_strict D_taylor D_tail)

variable {P : Type*} [Lattice P] [Zero P] [Kit P]

@[simp] lemma D_self (x : P) : D x x = 0 := D_zero.mpr rfl

lemma eq_of_D {x y : P} (h : D x y ≤ 0) : x = y := D_zero.mp (le_antisymm h (D_nn ..))

lemma D_triangle (x y z : P) : D x z ≤ 2 * (D x y + D y z) := by
  rw [D_sym y z]
  linear_combination 4 * (cat x z y half) + 4 * (D_nn (seg x z (1/2)) y)

lemma D_quad (x y z w : P) :
    D x y + D z w ≤ D x z + D x w + D y z + D y w := by
  let m := seg x y (1/2)
  have h := D_triangle z m w
  rw [D_sym z m] at h
  unfold m at h
  linear_combination h + 2 * cat x y z half + 2 * cat x y w half

lemma D_mid (x y z w : P) :
    2 * D (seg x y (1/2)) (seg z w (1/2)) ≤ D x z + D y w := by
  have h := cat x y (seg z w (1/2)) half
  rw [D_sym x (seg ..), D_sym y (seg ..)] at h
  have hx := cat z w x half
  rw [D_sym z x, D_sym w x] at hx
  have hy := cat z w y half
  rw [D_sym z y, D_sym w y] at hy
  have q := D_quad x w y z
  rw [D_sym w y, D_sym w z] at q
  linear_combination 2*h + hx + hy + q/2

lemma D_fold (x y z w : P) (t : ℝ) :
    D (fold t x y) (fold t z w) ≤ D x z + D y w := by
  refine le_trans ?_ (sorting x y z w)
  unfold fold
  split
  · exact le_add_of_nonneg_right (D_nn ..)
  · exact le_add_of_nonneg_left (D_nn ..)

lemma D_shift₂ (x y : P) (a b : ℝ) :
    D (shift x a) (shift y b) =
      D x y + 2*(a-b)*(tr x - tr y) + (a-b)^2 := by
  rw [D_shift, D_sym x, D_shift, D_sym y x, tr_shift]
  ring

@[simp] lemma shift_zero (x : P) : shift x 0 = x := by
  apply eq_of_D
  simp [D_shift]

lemma shift_add (x : P) (a b : ℝ) : shift (shift x a) b = shift x (a+b) := by
  apply eq_of_D
  rw [D_shift₂, D_shift, D_self, tr_shift]
  exact le_of_eq (by ring)

lemma tr_sq_le (x y : P) : (tr x - tr y)^2 ≤ D x y := by
  have h := D_nn (shift x (tr y - tr x)) y
  rw [D_shift] at h
  linear_combination h

lemma tr_mono {x y : P} (h : x ≤ y) : tr x ≤ tr y :=
  (StrictMono.monotone fun _ _ => tr_strict) h

def pair (x y : P) : ℝ := (D x 0 + D y 0 - D x y) / 2

lemma pair_sym (x y : P) : pair x y = pair y x := by unfold pair; rw [D_sym x y, add_comm]

@[simp] lemma pair_self (x : P) : pair x x = D x 0 := by
  unfold pair
  rw [D_self]
  ring

@[simp] lemma pair_zero (x : P) : pair x 0 = 0 := by simp [pair]

@[simp] lemma zero_pair (x : P) : pair 0 x = 0 := by rw [pair_sym, pair_zero]

lemma pair_shift (x y : P) (a : ℝ) :
    pair (shift x a) y = pair x y + a*tr y := by
  unfold pair
  rw [D_shift, D_shift, tr_zero]
  ring

lemma pair_diff_mono {x y u v : P} (h : x ≤ y) (g : u ≤ v) :
    pair y u - pair x u ≤ pair y v - pair x v := by
  have k := sorting x y v u
  rw [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr g, sup_eq_left.mpr g] at k
  unfold pair
  linear_combination k/2

lemma pair_mono {x y u : P} (h : x ≤ y) (g : 0 ≤ u) :
    pair x u ≤ pair y u := by
  simpa using pair_diff_mono h g
lemma pair_pos {x : P} (hx : 0 < x) : 0 < pair x x := by
  rw [pair_self]
  exact (D_nn ..).lt_of_ne (Ne.symm (mt D_zero.mp hx.ne'))

lemma pair_disjoint {x y : P} (h : x ⊓ y = 0) : pair x y = 0 := by
  have g := D_bot x y
  rw [h, D_sym 0 y] at g
  unfold pair
  rw [g]
  ring

lemma pair_orth_sup (x y : P) :
    pair (x ⊔ y) (x ⊔ y) + pair x y = pair (x ⊔ y) y + pair x (x ⊔ y) := by
  unfold pair
  rw [D_self]
  linear_combination (D_top x y)/2

def Runs (f : ℝ → P) (k : ℝ) : Prop :=
  ∀ s t, D (f s) (f t) = (s-t)^2 * k

theorem runs_shift (x : P) : Runs (shift x) 1 := by
  intro s t
  rw [D_shift₂, D_self]
  ring

lemma Runs.seg_eq {f : ℝ → P} {k} (h : Runs f k) (x y : ℝ) {t : ℝ} (ht : UnitSeg t) :
    seg (f x) (f y) t = f ((1-t)*x+t*y) := by
  apply eq_of_D
  refine le_trans (cat _ _ _ ht) (le_of_eq ?_)
  rw [h, h, h]
  ring

lemma Runs.reparam {f : ℝ → P} {k} (h : Runs f k) (a b : ℝ) :
    Runs (fun t => f (a+t*b)) (b^2*k) := by
  intro x y
  rw [h]
  ring

lemma Runs.parallel {f g : ℝ → P} {k k'} (hf : Runs f k) (hg : Runs g k') {M : ℝ}
    (h : ∀ t, D (f t) (g t) ≤ M) (a b : ℝ) :
    D (f a) (g a) = D (f b) (g b) := by
  let d (x : ℝ) := D (f x) (g x)
  let R := ⨆ x, d x
  have hb : BddAbove (Set.range d) := ⟨M, Set.forall_mem_range.mpr h⟩
  have e (x) : d x = R := by
    have q : R ≤ (d x + R)/2 := by
      refine ciSup_le fun t => ?_
      let y := 2*t-x
      have m := D_mid (f x) (f y) (g x) (g y)
      rw [hf.seg_eq _ _ half, hg.seg_eq _ _ half, show (1-1/2)*x+1/2*y=t by unfold y; ring] at m
      change 2 * d t ≤ d x + d y at m
      linear_combination (m + le_ciSup hb y)/2
    exact le_antisymm (le_ciSup hb x) (by linarith only [q])
  exact (e a).trans (e b).symm

lemma Runs.parallel_shift {f g : ℝ → P} {k k'} (hf : Runs f k) (hg : Runs g k') {M : ℝ}
    (h : ∀ t, D (f t) (g t) ≤ M) (a b t : ℝ) :
    D (f (a+t)) (g (b+t)) = D (f a) (g b) := by
  have v := (hf.reparam a 1).parallel (hg.reparam b 1)
    (M := 2 * (M + (a-b)^2*k'))
  simp only [mul_one] at v
  simpa only [add_zero] using v (fun r => by
    refine le_trans (D_triangle _ (g (a+r)) _) ?_
    rw [hg (a+r) (b+r), show a+r-(b+r)=a-b by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (h _) le_rfl) (by norm_num)) t 0

lemma Runs.folded {f : ℝ → P} {k} (hf : Runs f k) :
    Runs (fun t => fold t (f t) (f (-t))) k := by
  intro a b
  obtain ⟨r, hr, ha, hb⟩ : ∃ r : ℝ, 0 < r ∧ |a| ≤ r ∧ |b| ≤ r :=
    ⟨|a|+|b|+1, by positivity, by linarith only [abs_nonneg b], by linarith only [abs_nonneg a]⟩
  let t x := (x+r)/(2*r)
  have pos : 0 < 2*r := by positivity
  have ht {x} (h : |x| ≤ r) : UnitSeg (t x) := by
    rcases abs_le.mp h with ⟨h₁,h₂⟩
    exact ⟨div_nonneg (by linarith only [h₁]) pos.le,
      (div_le_iff₀ pos).mpr (by linarith only [h₂])⟩
  have e {x} (h : |x| ≤ r) :
      fold x (f x) (f (-x)) =
      seg (f (-r) ⊓ f r) (f (-r) ⊔ f r) (t x) := by
    have p : t x - 1/2 < 0 ↔ x < 0 := by
      rw [sub_neg]
      unfold t
      rw [div_lt_iff₀ pos]
      constructor <;> intro g <;> linarith only [g]
    rw [← fold_seg _ _ (ht h), hf.seg_eq _ _ (ht h), hf.seg_eq _ _ (ht h).compl,
      show (1-t x)* -r+t x*r=x by unfold t; field_simp; ring,
      show (1-(1-t x))* -r+(1-t x)*r= -x by unfold t; field_simp; ring]
    simp only [fold, p]
  dsimp only
  rw [e ha, e hb, D_seg _ _ (ht ha) (ht hb), D_sort, hf]
  unfold t
  field_simp
  ring

end OAI.NumberTheory.RankCircuits.Velo

end
end

-- OAI.NumberTheory.RankCircuits.Window.Echo.Approx
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

namespace Echo

open UnitAddTorus

variable {d : Type*} [Fintype d]

private lemma mFourier_apply_add (n : d → ℤ) (x y : (UnitAddTorus d)) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp [mFourier, fourier_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

private lemma coboundary {p : C((UnitAddTorus d), ℂ)} (hp : p ∈ Submodule.span ℂ (Set.range mFourier)) :
    ∃ F : Finset (d → ℤ), ∀ x y : (UnitAddTorus d),
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ g : C((UnitAddTorus d), ℂ), ∀ z, p (z+y) - p z = g (z+x) - g z := by
  classical
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨n, rfl⟩ := h
    refine ⟨{n}, fun x y h => ?_⟩
    by_cases hx : mFourier n x = 1
    · exact ⟨0, by simp [mFourier_apply_add, h n (by simp) hx]⟩
    refine ⟨((mFourier n y - 1) / (mFourier n x - 1)) • mFourier n, fun z => ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mFourier_apply_add]
    field_simp [sub_ne_zero.mpr hx]
  | zero => exact ⟨∅, fun _ _ _ => ⟨0, by simp⟩⟩
  | add p q _ _ ih jh =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨H, hH⟩ := jh
    refine ⟨F ∪ H, fun x y h => ?_⟩
    obtain ⟨f, hf⟩ := hF x y (fun n hn => h n (Finset.mem_union_left _ hn))
    obtain ⟨g, hg⟩ := hH x y (fun n hn => h n (Finset.mem_union_right _ hn))
    refine ⟨f+g, fun z => ?_⟩
    simp only [ContinuousMap.add_apply]
    linear_combination hf z + hg z
  | smul a p _ ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F, fun x y h => ?_⟩
    obtain ⟨f, hf⟩ := hF x y h
    exact ⟨a • f, fun z => by simp only [ContinuousMap.smul_apply, ← smul_sub, hf]⟩

private lemma some_step (f : C((UnitAddTorus d), ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset (d → ℤ), ∀ x y : (UnitAddTorus d),
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ k : ℤ, (f (k • x + y)).re < (f (k • x)).re + ε := by
  have : f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨p, hp, hp'⟩ := Metric.mem_closure_iff.mp this (ε/3) (by positivity)
  have herr (z : (UnitAddTorus d)) : |(f z).re - (p z).re| < ε/3 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt
      (by rw [← dist_eq_norm]
          exact (ContinuousMap.dist_apply_le_dist z).trans_lt hp')
  obtain ⟨F, hF⟩ := coboundary hp
  refine ⟨F, fun x y h => ?_⟩
  obtain ⟨g, hg⟩ := hF x y h
  let r (k : ℤ) := (g (k • x)).re
  have hr : BddAbove (Set.range r) :=
    ⟨‖g‖, Set.forall_mem_range.mpr fun k =>
      (Complex.re_le_norm _).trans (g.norm_coe_le_norm _)⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty r)
    (sub_lt_self _ (show 0 < ε/3 by positivity))
  refine ⟨k, ?_⟩
  have hk' := le_csSup hr (Set.mem_range_self (k+1))
  simp only [r, add_smul, one_smul] at hk hk'
  have hstep := congrArg Complex.re (hg (k • x))
  simp only [Complex.sub_re] at hstep
  linarith only [hk, hk', hstep, abs_lt.mp (herr (k • x)), abs_lt.mp (herr (k • x + y))]

lemma approx_gen {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset (d → ℤ), ∀ x y : (UnitAddTorus d),
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ k : ℤ, dist (k • x) y < ε := by
  classical
  obtain ⟨s, -, hs, hcov⟩ := (isCompact_univ (X := (UnitAddTorus d))).finite_cover_balls
    (show 0 < ε/3 by positivity)
  let f (t : Finset (UnitAddTorus d)) : C((UnitAddTorus d), ℂ) :=
    ⟨fun z => Metric.infDist z ↑t,
     Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  choose F hF using fun t => some_step (f t) (show 0 < ε/3 by positivity)
  refine ⟨hs.toFinset.powerset.biUnion F, fun x y h => ?_⟩
  let t := hs.toFinset.filter fun z => ∃ k : ℤ, dist (k • x) z < ε/3
  have ht := Finset.mem_powerset.mpr (show t ⊆ hs.toFinset from Finset.filter_subset _ _)
  obtain ⟨k, hk⟩ := hF t x y (fun n hn => h n (Finset.mem_biUnion.mpr ⟨t, ht, hn⟩))
  change Metric.infDist (k • x + y) ↑t < Metric.infDist (k • x) ↑t + ε/3 at hk
  obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (k • x)))
  have hz'' : z ∈ (t : Set (UnitAddTorus d)) :=
    Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hz, k, hz'⟩
  have : Metric.infDist (k • x + y) ↑t < ε/3 + ε/3 :=
    hk.trans (add_lt_add_left ((Metric.infDist_le_dist_of_mem hz'').trans_lt hz') _)
  obtain ⟨w, hw, hw'⟩ := (Metric.infDist_lt_iff ⟨z, hz''⟩).mp this
  obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨l-k, ?_⟩
  rw [← dist_add_left (k • x), sub_smul, add_sub_cancel]
  linarith only [hl, hw', dist_triangle_right (l • x) (k • x + y) w]

end Echo

end OAI.NumberTheory.RankCircuits.Window

end
end

-- OAI.NumberTheory.RankCircuits.Window.Heat.Clip
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

def clip (a x : ℝ) : ℝ := (|a+x| - |a-x|) / 2

lemma clip_comm (a x : ℝ) : clip a x = clip x a := by
  rw [clip, clip, add_comm, abs_sub_comm]

lemma clip_zero (a : ℝ) : clip a 0 = 0 := by simp [clip]

lemma clip_neg (a x : ℝ) : clip a (-x) = -clip a x := by
  rw [clip, clip, sub_neg_eq_add, ← sub_eq_add_neg]
  linarith

lemma clip_neg_left (a x : ℝ) : clip (-a) x = -clip a x := by
  rw [clip_comm, clip_neg, clip_comm]

lemma clip_scale {s : ℝ} (hs : 0 ≤ s) (a x : ℝ) :
    clip (s*a) (s*x) = s * clip a x := by
  rw [clip, clip, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hs]
  ring

lemma clip_sub_le (a x y : ℝ) : |clip a x - clip a y| ≤ |x-y| := by
  have h₁ := abs_le.mp (abs_abs_sub_abs_le_abs_sub (a+x) (a+y))
  have h₂ := abs_le.mp (abs_abs_sub_abs_le_abs_sub (a-y) (a-x))
  rw [show a+x-(a+y)=x-y by ring] at h₁
  rw [show a-y-(a-x)=x-y by ring] at h₂
  rw [clip, clip, abs_le]
  constructor <;> linarith

lemma clip_sub_left_le (a b x : ℝ) : |clip a x - clip b x| ≤ |a-b| := by
  rw [clip_comm a, clip_comm b]
  exact clip_sub_le ..

lemma clip_le (a x : ℝ) : |clip a x| ≤ |x| := by
  simpa [clip_zero] using clip_sub_le a x 0

lemma clip_le_left (a x : ℝ) : |clip a x| ≤ |a| := by
  rw [clip_comm]; exact clip_le ..

lemma clip_of_abs_le {a x : ℝ} (h : |x| ≤ a) : clip a x = x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [clip, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

lemma clip_eq_min_max {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : clip a x = min a (max (-a) x) := by
  unfold clip
  rw [abs_eq_max_neg, abs_eq_max_neg]
  grind

lemma clip_wave (a x y : ℝ) :
    clip (a+y) x + clip (a-y) x = clip a (x+y) + clip a (x-y) := by
  unfold clip
  ring_nf

lemma continuous_clip : Continuous fun p : ℝ × ℝ => clip p.1 p.2 := by
  unfold clip; fun_prop

lemma measurable_clip : Measurable fun p : ℝ × ℝ => clip p.1 p.2 :=
  continuous_clip.measurable

end OAI.NumberTheory.RankCircuits.Window

end
end

-- OAI.NumberTheory.RankCircuits.Window.Integral
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

lemma int_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → β} (h : MeasurePreserving φ μ ν)
    (g : β → E) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq] at *
  exact (integral_map h.measurable.aemeasurable hg).symm

variable {f g : α → ℝ} {c : ℝ}

lemma intable_of_bound (g : α → ℝ) (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x| ≤ g x) : Integrable f μ := by
  exact hg.mono' hf (Eventually.of_forall h)

lemma intable_c [IsFiniteMeasure μ]
    (hf : AEStronglyMeasurable f μ) (c : ℝ) (h : ∀ x, |f x| ≤ c) : Integrable f μ :=
  intable_of_bound _ (integrable_const c) hf h

lemma abs_int_bound (g : α → ℝ) (hg : Integrable g μ)
    (h : ∀ x, |f x| ≤ g x) (h' : ∫ x, g x ∂μ ≤ c) :
    |∫ x, f x ∂μ| ≤ c := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hg (Eventually.of_forall h)).trans h'

variable [IsProbabilityMeasure μ]

lemma abs_int_le (h : ∀ x, |f x| ≤ c) :
    |∫ x, f x ∂μ| ≤ c :=
  abs_int_bound (fun _ => c) (integrable_const c) h (by simp)

lemma abs_int_sub_le (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, |f x - g x| ≤ c) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ c := by
  rw [← integral_sub hf hg]
  exact abs_int_le h

lemma abs_int_sub_const_bound {a : ℝ} (g : α → ℝ) (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x - a| ≤ g x)
    (h' : ∫ x, g x ∂μ ≤ c) : |(∫ x, f x ∂μ) - a| ≤ c := by
  have hi := intable_of_bound g hg (hf.sub (aestronglyMeasurable_const (b := a))) h
  have hi' : Integrable f μ := by simpa using hi.add (integrable_const a)
  have hb := abs_int_bound (f := fun x => f x - a) g hg h h'
  simpa only [integral_sub hi' (integrable_const a), integral_const,
    probReal_univ, one_smul] using hb

lemma abs_int_sub_const {a : ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x - a| ≤ c) :
    |(∫ x, f x ∂μ) - a| ≤ c :=
  abs_int_sub_const_bound (fun _ => c) (integrable_const c) hf h (by simp)

end OAI.NumberTheory.RankCircuits.Window

end
end

-- OAI.NumberTheory.RankCircuits.Window.Kernel
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

def width : ℝ := 1 / 10

def tent (x : ℝ) : ℝ := max (width - |x|) 0

abbrev PPIdx := Nat.Primes × Bool

def ppow (q : PPIdx) : ℕ := if q.2 then 2 else 1

def logp (p : Nat.Primes) : ℝ := log (p.val : ℝ)

def shift (q : PPIdx) : ℝ := ppow q * logp q.1

def weight (q : PPIdx) : ℝ := logp q.1 * exp (-shift q / 2)

lemma width_pos : 0 < width := by norm_num [width]

lemma width_lt_half : width < (1:ℝ)/2 := by norm_num [width]

lemma half_le_logp (p : Nat.Primes) : (1:ℝ)/2 ≤ logp p := by
  have : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
  exact this.trans (log_le_log (by norm_num) (by exact_mod_cast p.property.two_le))

lemma logp_pos (p : Nat.Primes) : 0 < logp p := by linarith [half_le_logp p]

lemma logp_le_shift (q : PPIdx) : logp q.1 ≤ shift q :=
  le_mul_of_one_le_left (logp_pos q.1).le (by unfold ppow; split <;> norm_num)

lemma width_lt_shift (q : PPIdx) : width < shift q :=
  width_lt_half.trans_le ((half_le_logp q.1).trans (logp_le_shift q))

lemma weight_pos (q : PPIdx) : 0 < weight q :=
  mul_pos (logp_pos _) (exp_pos _)

lemma finite_logp_le (x : ℝ) : Set.Finite {p : Nat.Primes | logp p ≤ x} := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp x)
  refine Set.Finite.of_injOn ?_ Subtype.val_injective.injOn (Set.finite_Iic n)
  intro p (hp : logp p ≤ x)
  have : (p.val : ℝ) ≤ n :=
    calc
      _ = exp (logp p) := (exp_log (by exact_mod_cast p.property.pos)).symm
      _ ≤ exp x := exp_le_exp.mpr hp
      _ ≤ n := hn.le
  change p.val ≤ n
  exact_mod_cast this

lemma finite_shift_le (x : ℝ) : Set.Finite {q | shift q ≤ x} :=
  ((finite_logp_le x).prod (Set.finite_univ : Set.Finite (Set.univ : Set Bool))).subset
    (fun q h => ⟨(logp_le_shift q).trans h, trivial⟩)

variable (S : Set Nat.Primes)

lemma patch_finite (d : ℝ) : Set.Finite {q : PPIdx | q.1 ∈ S ∧ |d - shift q| ≤ 1} :=
  (finite_shift_le (d+1)).subset (by
    rintro q ⟨-, h⟩
    change shift q ≤ d + 1
    linarith [(abs_le.mp h).1])

def patch (d : ℝ) : Finset PPIdx := (patch_finite S d).toFinset

lemma mem_patch {d : ℝ} {q : PPIdx} : q ∈ patch S d ↔ q.1 ∈ S ∧ |d - shift q| ≤ 1 :=
  Set.Finite.mem_toFinset _

def kernel (f : PPIdx → ℝ) (d : ℝ) : ℝ :=
  ∑ q ∈ patch S d, weight q * tent (d - shift q) * f q

def tentMoment : ℝ :=
  (∫ x in Set.Ioc 0 width, exp (x/2)) * (∫ x in Set.Ioc 0 width, exp (-x/2))

def Z (d : ℝ) : ℝ :=
  kernel S (fun _ => 1) d - tentMoment * (exp (d/2) + exp (-d/2))

def ppAngle (θ : Nat.Primes → ℝ) (q : PPIdx) : ℝ := ppow q * θ q.1

def K (θ : Nat.Primes → ℝ) : ℝ → ℝ :=
  kernel S (fun q => 2 * cos (ppAngle θ q))

def polyBound (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ x, 0 ≤ x → |f x| ≤ C * (1+x)^n

def lap (f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0:ℝ), exp (-σ*x) * f x

structure KernelFacts : Prop where
  patch_mass : ∃ C : ℝ, 0 < C ∧ ∀ d, ∑ q ∈ patch S d, weight q ≤ C * exp (d/2)
  poly_Z : polyBound (Z S)
  lap_Z : ∃ C : ℝ, 0 < C ∧ ∀ᶠ σ in 𝓝[>] 0, |lap (Z S) σ| ≤ C

structure RadialScores (θ : Nat.Primes → ℝ) (r : ℕ) : Prop where
  poly_K : polyBound (K S θ)
  lap_K : ∀ c : ℝ, c < r → ∀ᶠ σ in 𝓝[>] 0, σ * lap (K S θ) σ ≤ -(width^2) * c

lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _

lemma tent_le (x : ℝ) : tent x ≤ width :=
  max_le (by linarith [abs_nonneg x]) width_pos.le

lemma tent_eq_zero {x : ℝ} (h : width ≤ |x|) : tent x = 0 :=
  max_eq_right (by linarith)

lemma patch_mem_of_small {d : ℝ} {q : PPIdx} (hp : q.1 ∈ S)
    (h : |d - shift q| < width) : q ∈ patch S d :=
  (mem_patch S).mpr ⟨hp, by linarith [width_lt_half]⟩

lemma kernel_eq_sum (f : PPIdx → ℝ) (d : ℝ) (s : Finset PPIdx)
    (hs : ∀ q ∈ s, q.1 ∈ S)
    (hs' : ∀ q : PPIdx, q.1 ∈ S → |d - shift q| < width → q ∈ s) :
    kernel S f d = ∑ q ∈ s, weight q * tent (d - shift q) * f q := by
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro q hm hn
    rw [tent_eq_zero (not_lt.mp (mt (hs' q ((mem_patch S).mp hm).1) hn))]
    simp
  · intro q hm hn
    rw [tent_eq_zero (not_lt.mp (mt (patch_mem_of_small S (hs q hm)) hn))]
    simp

lemma kernel_eq_near (f : PPIdx → ℝ) {d d' : ℝ} (hd : |d - d'| ≤ 1 / 2) :
    kernel S f d = ∑ q ∈ patch S d', weight q * tent (d - shift q) * f q := by
  apply kernel_eq_sum _ _ _ _ (fun q h => ((mem_patch S).mp h).1)
  intro q hp h
  refine (mem_patch S).mpr ⟨hp, ?_⟩
  rw [abs_lt] at h
  rw [abs_le] at hd ⊢
  constructor <;> linarith [width_lt_half]

lemma continuous_kernel (f : PPIdx → ℝ) : Continuous (kernel S f) := by
  refine continuous_iff_continuousAt.mpr fun d => ?_
  refine ContinuousAt.congr (f := fun x =>
    ∑ q ∈ patch S d, weight q * tent (x - shift q) * f q) ?_ ?_
  · unfold tent
    fun_prop
  · filter_upwards [Metric.ball_mem_nhds d (show (0:ℝ) < 1/2 by norm_num)] with x h
    rw [Metric.mem_ball, Real.dist_eq] at h
    exact (kernel_eq_near S f h.le).symm

lemma continuous_Z : Continuous (Z S) :=
  (continuous_kernel _ _).sub (by fun_prop)

lemma continuous_K (θ : Nat.Primes → ℝ) : Continuous (K S θ) :=
  continuous_kernel _ _

end OAI.NumberTheory.RankCircuits.Window

end
end

-- OAI.NumberTheory.RankCircuits.Window.Thin.Behrend
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter Real
open scoped Topology
namespace Thin

def Avoid {p : ℕ} (s : Finset (ZMod p)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
    (a : ZMod p) * x + b * y = (a+b) * z → x = y

private lemma map_lt {n d : ℕ} {x : Fin n → ℕ} (hx : ∀ i, x i < d) :
    Behrend.map d x < d ^ n := by
  induction n with
  | zero => rw [Behrend.map_zero, pow_zero]; exact Nat.zero_lt_one
  | succ n ih =>
    rw [Behrend.map_succ', pow_succ]
    calc
      _ < d + Behrend.map d (x ∘ Fin.succ) * d := by gcongr; exact hx 0
      _ = (Behrend.map d (x ∘ Fin.succ) + 1) * d := by ring
      _ ≤ _ := Nat.mul_le_mul_right d (ih (fun i => hx i.succ))

private lemma sphere_rigid {n d k a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {x y z : Fin n → ℕ}
    (hx : x ∈ Behrend.sphere n d k) (hy : y ∈ Behrend.sphere n d k)
    (hz : z ∈ Behrend.sphere n d k)
    (he : a • x + b • y = (a+b) • z) :
    x = y := by
  have hs {v} (hv : v ∈ Behrend.sphere n d k) : ∑ i, (v i:ℝ)^2 = k := by
    exact_mod_cast (Finset.mem_filter.mp hv).2
  have hid (i) : (a:ℝ)*b * ((x i:ℝ) - y i)^2 =
      ((a:ℝ)+b)*a * (x i:ℝ)^2 + ((a:ℝ)+b)*b * (y i:ℝ)^2 -
        ((a:ℝ)+b)^2 * (z i:ℝ)^2 := by
    have hh : (a:ℝ) * x i + b * (y i:ℝ) = ((a:ℝ)+b) * z i := by
      exact_mod_cast congrFun he i
    linear_combination -congrArg (fun t : ℝ => t^2) hh
  have hsum : ∑ i, (a:ℝ)*b * ((x i:ℝ) - y i)^2 = 0 := by
    simp_rw [hid]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hs hx, hs hy, hs hz]
    ring
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hsum
    i (Finset.mem_univ _)
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hi).resolve_left (by positivity)))

private lemma behrend_aux (n d p : ℕ) (hp : (8*d)^n ≤ p) :
    ∃ s : Finset (ZMod p), Avoid s ∧ (d:ℝ)^n / (n * (d:ℝ)^2) ≤ s.card := by
  obtain ⟨k, hk⟩ := Behrend.exists_large_sphere n d
  let T := Behrend.sphere n d k
  let f (x : Fin n → ℕ) : ZMod p := Behrend.map (8*d) x
  have hd {x} (hx : x ∈ T) := Behrend.mem_box.mp (Behrend.sphere_subset_box hx)
  have hf : Set.InjOn f {x | ∀ i, x i < 8*d} := by
    intro x hx y hy h
    have hv := congrArg ZMod.val h
    simp only [f,
      ZMod.val_natCast_of_lt ((map_lt hx).trans_le hp),
      ZMod.val_natCast_of_lt ((map_lt hy).trans_le hp)] at hv
    exact Behrend.map_injOn hx hy hv
  refine ⟨T.image f, ?_, ?_⟩
  · intro x hx' y hy' z hz' a b ha hb hab he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    apply congrArg f
    apply sphere_rigid ha hb hx hy hz
    apply hf
    · intro i
      change a * x i + b * y i < _
      calc
        _ < a*d + b*d := add_lt_add
          (Nat.mul_lt_mul_of_pos_left (hd hx i) ha) (Nat.mul_lt_mul_of_pos_left (hd hy i) hb)
        _ ≤ _ := by rw [← add_mul]; gcongr
    · intro i
      exact (Nat.mul_lt_mul_of_pos_left (hd hz i) (Nat.add_pos_left ha b)).trans_le
        (Nat.mul_le_mul_right d hab)
    · simp only [f, map_add, map_nsmul, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
      exact he
  · have hf' : Set.InjOn f (T : Set _) := by
      apply hf.mono
      intro x hx i
      exact (hd hx i).trans_le (by omega)
    rw [Finset.card_image_of_injOn hf']
    push_cast at hk
    exact hk

lemma behrend (A K : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∃ (p : ℕ) (s : Finset (ZMod p)) (L : ℝ),
      p.Prime ∧ X^A < p ∧ Avoid s ∧ 0 ≤ L ∧ L^K ≤ X ∧
      (p:ℝ)^2 ≤ s.offDiag.card * L := by
  let r := 5*K+1
  let n := r * (A+3)
  have hr : 1 ≤ r := Nat.succ_pos _
  have hn : 3 ≤ n := by unfold n; nlinarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht : Tendsto (fun X : ℝ => X ^ (r:ℝ)⁻¹) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  let C : ℝ := 2 * 8^n * n
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (2 * (n:ℝ))),
    ht.eventually (eventually_ge_atTop (32 * C^2))] with X hX hy hy'
  let y := X ^ (r:ℝ)⁻¹
  change _ ≤ y at hy
  change _ ≤ y at hy'
  have hyr : y^r = X := rpow_inv_natCast_pow (by linarith) (by omega)
  have hy1 : 1 ≤ y := one_le_rpow hX (by positivity)
  let d := ⌈y⌉₊
  have hd : y ≤ d := Nat.le_ceil _
  have hy0 : 0 < y := by linarith
  have hd' : (d:ℝ) ≤ 2*y := (Nat.ceil_lt_add_one hy0.le).le.trans (by linarith)
  have hd0 : (0:ℝ) < d := hy0.trans_le hd
  have : 0 < d := by exact_mod_cast hd0
  obtain ⟨p,hp,hp₁,hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul ((8*d)^n) (by positivity)
  obtain ⟨s,hs,hcard⟩ := behrend_aux n d p hp₁.le
  refine ⟨p,s,y^5,hp,?_,hs,by positivity,?_,?_⟩
  · calc
      X^A ≤ X^(A+3) := by gcongr; omega
      _ = y^n := by rw [← hyr, ← pow_mul]
      _ ≤ (8 * (d:ℝ))^n := by gcongr; linarith
      _ < _ := by exact_mod_cast hp₁
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ hy1 (Nat.le_succ _)).trans_eq hyr
  have hs2 : (2:ℝ) ≤ s.card := by
    apply le_trans _ hcard
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 2 * n * (d:ℝ)^2 := by ring
      _ ≤ (d:ℝ) * d^2 := by gcongr; exact hy.trans hd
      _ = (d:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (hy1.trans hd) hn
  have hoff : (s.card:ℝ)^2 ≤ s.offDiag.card * 2 := by
    have : 2 ≤ s.card := by exact_mod_cast hs2
    rw [Finset.offDiag_card, Nat.cast_sub (by nlinarith), Nat.cast_mul]
    nlinarith only [hs2]
  have hp' : (p:ℝ) ≤ s.card * C * (2*y)^2 := calc
    _ ≤ 2 * (8 * (d:ℝ))^n := by exact_mod_cast hp₂
    _ = 2 * 8^n * (d:ℝ)^n := by rw [mul_pow]; ring
    _ ≤ 2 * 8^n * (s.card * (n * (d:ℝ)^2)) := by
      gcongr 1
      exact (div_le_iff₀ (by positivity)).mp hcard
    _ = s.card * C * (d:ℝ)^2 := by unfold C; ring
    _ ≤ _ := by unfold C; gcongr
  calc
    _ ≤ (s.card * C * (2*y)^2)^2 := by gcongr
    _ = (s.card:ℝ)^2 * (16*C^2) * y^4 := by ring
    _ ≤ s.offDiag.card * 2 * (16*C^2) * y^4 := by gcongr 2
    _ = s.offDiag.card * (32*C^2) * y^4 := by ring
    _ ≤ s.offDiag.card * y * y^4 := by gcongr 2
    _ = _ := by ring

end Thin

end OAI.NumberTheory.RankCircuits.Window

end
end

-- OAI.NumberTheory.RankCircuits.Window.Thin.Spacing
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

variable {ι : Type*}

def Spaced (s : Finset ι) (x : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 100 < |x i - x j|

structure Separated (s : Finset ι) (x : ι → ℝ) : Prop where
  spaced : Spaced s x
  avoid : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j →
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
      10 < |a * x i + b * x j - ((a:ℝ)+b) * x k|

lemma Spaced.subset {s t : Finset ι} {x : ι → ℝ}
    (hs : Spaced s x) (ht : t ⊆ s) : Spaced t x :=
  fun i hi j hj => hs i (ht hi) j (ht hj)

lemma Separated.subset {s t : Finset ι} {x : ι → ℝ}
    (hs : Separated s x) (ht : t ⊆ s) : Separated t x :=
  ⟨hs.spaced.subset ht, fun i hi j hj k hk => hs.avoid i (ht hi) j (ht hj) k (ht hk)⟩

end OAI.NumberTheory.RankCircuits.Window

end
end

-- OAI.NumberTheory.RankCircuits.NSA.StrongSat
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Filter
def tinyHorizon : (fixed ℕ) := (Lift.map (fun i => rootCount i) idx)
private theorem repHor : Rep .first horizonN (fun s => max s.idx (horizonCount s.idx)) := by
  unfold horizonN
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty repr_idx)

private theorem repr_root : Rep .first tinyHorizon (fun s => rootCount s.idx) :=
  Lift.rep_map rootCount repr_idx
theorem le_tinyHorizon (n : (fixed ℕ)) (h : (Truth (Lift.map₂ (fun η H => η.1^(η.2+1) ≤ H) (Lift.map₂ Prod.mk n idx) horizonN))) :
    n ≤ tinyHorizon := by
  obtain ⟨r,a,ha⟩ := (rep_std .first ℕ).exists_rep n
  have e := rep_truth (Lift.rep_map₂ (fun z : ℕ × ℕ => fun b => z.1^(z.2+1) ≤ b)
      (Lift.rep_map₂ Prod.mk ha (repr_idx.reidx r)) (repHor.reidx r))
  exact (ple ha (repr_root.reidx r)).mpr ((e.mp h).mono fun _ g => le_rootCount g)
theorem tinyHorizon_le : tinyHorizon ≤ horizonN := by
  apply (ple repr_root repHor).mpr
  exact .of_forall fun i => le_trans (Nat.le_self_pow (Nat.succ_ne_zero i.idx) _) (root_pow i.idx)
private theorem sat_nat (P : Requests → Hy (Set ℕ)) (h : ∀ a : Finset Requests,
    ∃ x : (fixed ℕ), x < tinyHorizon ∧ ∀ k ∈ a, (Truth (Lift.map₂ (fun x p => x ∈ p) x (P k)))) :
    ∃ x : (fixed ℕ), x < tinyHorizon ∧ ∀ k, (Truth (Lift.map₂ (fun x p => x ∈ p) x (P k))) := by
  classical
  choose J A rep using fun k => exists_rep_hy (P k)
  let cond (w : World) k := A k (trim (J k) w)
  obtain ⟨i,hi⟩ := source.after fun k => (J k).coord
  have cond_eq (s) (x y : Outer) (e : ∀ j < i, x j = y j) :
      cond ⟨s,x⟩ = cond ⟨s,y⟩ :=
    funext fun k => congrArg _ (trim_congr (J k) _ _ _ fun j hj => e j (hj.trans_lt (hi k)))
  let Sat (n : ℕ) (C : Requests → Set ℕ) (a : Finset Requests) (v : ℕ) :=
    v < rootCount n ∧ ∀ k ∈ a, v ∈ C k
  let pick (n C a) : ℕ := if e : ∃ v, Sat n C a v then e.choose else 0
  let z (w : World) := pick w.idx (cond w) (w.outer i)
  have sz (w) : z w < rootCount w.idx := by
    unfold z pick
    split
    · rename_i e; exact e.choose_spec.1
    · exact rootCount_pos _
  let j : Stage :=
    ⟨.first,z,i,fun _ => 1,fun w => by simpa using sz w, fun s x y e => by
      change pick s.idx _ (x i) = pick s.idx _ (y i)
      rw [cond_eq s x y (fun _ h => e _ h.le), e i le_rfl]⟩
  refine ⟨germ j Sample.z, ?_, fun k => ?_⟩
  · have := (test₂ (rep_germ j Sample.z) repr_root (· < ·)).mpr (.of_forall sz)
    exact this
  · have win : ∀ᶠ w in full, ∃ v, Sat w.idx (cond w) (w.outer i) v := by
      refine source.fresh i (fun a x => ∀ᶠ s in Plane.full, ∃ v, Sat s.idx (cond ⟨s,x⟩) a v)
        ?_ ∅ ?_
      · intro a x y e
        simp only [fun s => cond_eq s x y e]
      intro a _
      change ∀ᶠ w in full, ∃ v, Sat w.idx (cond w) a v
      obtain ⟨x,l,u⟩ := h a
      obtain ⟨jx,b,r⟩ := exists_rep_hy x
      have conc : ∀ᶠ w in full, ∀ k' ∈ a, b (trim jx w) ∈ cond w k' := by
        refine (eventually_all_finite a.finite_toSet).mpr fun k' g => ?_
        apply (test₂ r (rep k') (· ∈ ·)).mp
        have z' := u k' g
        exact z'
      filter_upwards [(test₂ r repr_root (· < ·)).mp l, conc]
      exact fun w h g => ⟨_,h,g⟩
    have sees : ∀ᶠ w in full, k ∈ w.outer i :=
      source.fresh i (fun a _ => ∀ᶠ _ in Plane.full, k ∈ a) (fun _ _ _ _ => .rfl)
        {k} (fun _ g => .of_forall fun _ => .of_forall fun _ => g (Finset.mem_singleton_self _))
    have := (test₂ (rep_germ j Sample.z) (rep k) (· ∈ ·)).mpr (by
      filter_upwards [win,sees] with w e g
      change z w ∈ cond w k
      simp only [z,pick,dite_eq_left e]; exact e.choose_spec.2 k g)
    exact this
private def memSet (p : Hy (Set ℕ)) (x : (fixed ℕ)) : Prop := (Truth (Lift.map₂ (fun x p => x ∈ p) x p))
set_option maxHeartbeats 1200000 in
theorem strong_sat {I : Obj} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon)
    (P : (ℕ → ℕ) → IPred I) (h : ∀ a : Finset (ℕ → ℕ), ∃ i, ∀ k ∈ a, i ∈ P k) :
    ∃ i, ∀ k, i ∈ P k := by
  obtain ⟨i₀,-⟩ := h ∅
  obtain ⟨f,hf⟩ : ∃ f : (Arr (fixed ℕ) I), ∀ i, ∃ n < tinyHorizon, f n = i := by
    obtain ⟨r,A,ha⟩ := (rep_std .first (Type _)).exists_rep I
    have hn := rep_std r.stage ℕ
    refine (tr_ex _ _ _ (fun i (g : ℕ → A i) => ∀ y, ∃ n < rootCount (r i).idx, g n = y)
      (rep_arr hn ha) ?_).mpr ?_
    · intro g q G hg
      apply tr_all _ _ _ _ (ha.reidx q)
      intro y s Y hy
      apply tr_ex _ _ _ _ (rep_std s.stage ℕ)
      intro n w N hN
      apply tr_and _ _ _ _ (plt hN ((((repr_root.reidx r).reidx q).reidx s).reidx w))
      exact (rep_ieval (rep_std w.stage ℕ) (((ha.reidx q).reidx s).reidx w)
        ((hg.reidx s).reidx w) hN).eq_iff (hy.reidx w)
    · filter_upwards [(rep_finite ha).mp hf.out,(ple (rep_hcard ha) (repr_root.reidx r)).mp hc,
        (tr_nonempty _ _ ha).mp ⟨i₀⟩] with i hfin le ne
      letI := Fintype.ofFinite (A i)
      rw [Nat.card_eq_fintype_card] at le
      let e := (Fintype.equivFin (A i)).symm
      exact ⟨fun n => if h : n < _ then e ⟨n,h⟩ else ne.some,
        fun j => ⟨_,(e.symm j).isLt.trans_le le, by simp⟩⟩
  have make (k) : ∃ q : Hy (Set ℕ), ∀ x, memSet q x ↔ f x ∈ P k := by
    obtain ⟨j,A,ha⟩ := exists_rep_hy I
    obtain ⟨r,F,hF⟩ := (rep_arr (rep_std j ℕ) ha).exists_rep f
    obtain ⟨s,B,hB⟩ := (rep_arr (ha.reidx r) (rep_std r.stage Prop)).exists_rep (P k)
    let X (i : Sample) : Set ℕ := {n | B i (F (s i) n)}
    refine ⟨germ s.stage X, fun x => ?_⟩
    obtain ⟨w,Y,hY⟩ := (rep_std s.stage ℕ).exists_rep x
    have u := ((ha.reidx r).reidx s).reidx w
    have g := rep_ieval (rep_std w.stage ℕ) u ((hF.reidx s).reidx w) hY
    exact (rep_truth (Lift.rep_map₂ (fun n (p : Set ℕ) => n ∈ p) hY ((rep_germ _ X).reidx w))).trans
      (rep_truth (rep_ieval u (rep_std w.stage Prop) (hB.reidx w) g)).symm
  choose Q e using make
  obtain ⟨n,_,hn⟩ := sat_nat Q (fun a => by
    obtain ⟨i,hi⟩ := h a
    obtain ⟨n,l,rfl⟩ := hf i
    exact ⟨n,l,fun k g => (e _ _).mpr (hi k g)⟩)
  exact ⟨_,fun k => (e _ _).mp (hn k)⟩
theorem testable_of_tiny {I : Obj} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon) : Testable I := by
  refine ⟨hf,1,?_⟩
  have h := hc.trans tinyHorizon_le
  obtain ⟨j,a,b,A,B⟩ := pair_rep_hy (hcard I) horizonN
  apply (rep_under B A 1).mpr
  simpa only [pow_one] using (ple A B).mp h
abbrev ShelfGrid := (ProdObj (HFin horizonN) (HFin horizonN))
set_option maxHeartbeats 1200000 in
theorem shelf_cover : ∃ f : (ℕ → ℕ) → (Arr ShelfGrid (fixed Letter)), ∀ x, ∃ k i, f k i = x := by
  suffices aux : ∀ k : Plane.Stage, ∃ f : (Arr ShelfGrid (fixed Letter)),
      ∀ x : Hy Letter, (Truth (Lift.map₂ (fun x l => x ∈ l.flatten) x (queue k))) → ∃ i, f i = x by
    choose f h using aux
    exact ⟨f, fun x => let ⟨k,g⟩ := queue_hits x; ⟨k,h k x g⟩⟩
  intro k
  have g : capacity ≤ idx := (ple repr_capacity repr_idx).mpr (idx_ge id)
  have c := g.trans ((ple repr_idx repHor).mpr (.of_forall fun _ => le_max_left ..))
  let r := Reidx.grow (Stage.le_joint_left (.bare k) .first)
  let s := Reidx.grow (Stage.le_joint_right (.bare k) .first)
  have H := repHor.reidx s
  have C := repr_capacity.reidx s
  have Q := (repr_queue k).reidx r
  have hg := rep_prod (rep_hfin H) (rep_hfin H)
  refine (tr_ex _ _ _ (fun i (f : Fin (max (s i).idx (horizonCount (s i).idx)) ×
      Fin (max (s i).idx (horizonCount (s i).idx)) → Letter) =>
      ∀ x, x ∈ (scrolls (r i).head).flatten → ∃ y, f y = x) (rep_arr hg (rep_std _ Letter)) ?_).mpr ?_
  · intro f u F hF
    apply tr_all _ _ _ _ (rep_std u.stage Letter)
    intro x v X hX
    apply tr_arrow _ _ _ _ (rep_truth (Lift.rep_map₂
      (fun x (l : List (List Letter)) => x ∈ l.flatten) hX ((Q.reidx u).reidx v)))
    apply tr_ex _ _ _ _ ((hg.reidx u).reidx v)
    intro y w Y hY
    exact (rep_ieval (((hg.reidx u).reidx v).reidx w) (rep_std w.stage Letter)
      ((hF.reidx v).reidx w) hY).eq_iff (hX.reidx w)
  filter_upwards [(rep_truth (Lift.rep_map₂ (fun (l : List (List Letter)) m => l.length ≤ m) Q C)).mp (queue_short k),
    (rep_truth (Lift.rep_map₂ (fun (l : List (List Letter)) m => ∀ b ∈ l, b.length ≤ m) Q H)).mp (queue_bound k),
    (ple C H).mp c] with z h b c
  let q := scrolls (r z).head
  let default : Letter := ⟨0,(0 : ℕ)⟩
  refine ⟨fun p => (((q[p.1.val]?).getD [])[p.2.val]?).getD default, fun x hx => ?_⟩
  obtain ⟨m,hm,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i,hi,ri⟩ := List.getElem_of_mem hm
  obtain ⟨j,hj,rj⟩ := List.getElem_of_mem hx
  exact ⟨⟨⟨i,hi.trans_le (h.trans c)⟩,⟨j,hj.trans_le (b m hm)⟩⟩,
    by simp [q,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,ri,rj]⟩
universe u v
set_option maxHeartbeats 1200000 in
private theorem partial_choose {I : Obj.{u}} [Testable I] {J : Obj.{v}} [Testable J]
    (x : J) (p : I → J → Prop) (hp : Legal p) :
    ∃ f : (Arr I J), ∀ i j, p i j → p i (f i) := by
  let L i := ppred (p i)
  have : Legal L := legal_fun fun _ _ hi => plot_ppred (legal_all J).plot (hp.map hi)
  obtain ⟨F,e⟩ := this.internal
  have e' i j : p i j ↔ j ∈ F i := by
    rw [← congrFun e i]
    exact (mem_ppred (hp.app (legal_all i)) j).symm
  simp only [e']
  classical
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy I J
  obtain ⟨r,D,hD⟩ := (rep_arr ha (rep_arr hb (rep_std j Prop))).exists_rep F
  have A := ha.reidx r
  have B := hb.reidx r
  refine (tr_ex _ _ _ (fun s (g : a (r s) → b (r s)) => ∀ i y, D s i y → D s i (g i))
    (rep_arr A B) ?_).mpr ?_
  · intro f u U hU
    apply tr_all _ _ _ _ (A.reidx u)
    intro i v V hV
    apply tr_all _ _ _ _ ((B.reidx u).reidx v)
    intro y w W hW
    have a' := ((A.reidx u).reidx v).reidx w
    have b' := ((B.reidx u).reidx v).reidx w
    have p' := rep_std w.stage Prop
    have e := rep_ieval a' (rep_arr b' p') (((hD.reidx u).reidx v).reidx w) (hV.reidx w)
    have g := rep_ieval a' b' ((hU.reidx v).reidx w) (hV.reidx w)
    exact tr_arrow _ _ _ _ (rep_truth (rep_ieval b' p' e hW)) (rep_truth (rep_ieval b' p' e g))
  filter_upwards [(tr_nonempty _ _ B).mp ⟨x⟩] with s ne
  refine ⟨fun i => if h : ∃ j, D s i j then h.choose else ne.some, fun i j g => ?_⟩
  dsimp
  rw [dite_eq_left (show ∃ j, D s i j from ⟨j,g⟩)]
  exact Exists.choose_spec _
def LetterSized (J : Obj) := (Truth (Lift.map (fun J => Nonempty (J ↪ Letter)) J))
theorem letterSized_of_finite {J : Obj} (h : HFinite J) : LetterSized J := by
  unfold LetterSized
  obtain ⟨j,a,A⟩ := exists_rep_hy J
  apply (rep_truth (Lift.rep_map (fun J => Nonempty (J ↪ Letter)) A)).mpr
  filter_upwards [(rep_finite A).mp h.out] with t h
  let J := a t
  let := Fintype.ofFinite J
  let e := Fintype.equivFin J
  refine ⟨fun j => ⟨0,(e j).val⟩, fun j k g => e.injective (Fin.ext ?_)⟩
  exact eq_of_heq (Sigma.mk.inj g).2
set_option maxHeartbeats 1200000 in
theorem squeeze {I : Obj.{u}} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon)
    {J : Obj.{v}} (hj : LetterSized J) (p : I → J → Prop)
    (hp : Legal p) (h : ∀ i, ∃ j, p i j) :
    ∃ f : (Arr I J), ∀ i, p i (f i) := by
  classical
  cases isEmpty_or_nonempty I
  · rename_i he
    have hn : ¬Nonempty I := not_nonempty_iff.mpr he
    obtain ⟨f⟩ := arr_nonempty (fun i : I => (hn ⟨i⟩).elim : I → J)
    exact ⟨f,isEmptyElim⟩
  obtain ⟨x,-⟩ := h Classical.ofNonempty
  obtain ⟨r,surj⟩ : ∃ r : (Arr (fixed Letter) J), ∀ y, ∃ x, r x = y := by
    obtain ⟨j,a,A⟩ := exists_rep_hy J
    refine (tr_ex _ _ _ (fun i (f : Letter → a i) => ∀ y, ∃ z, f z = y)
      (rep_arr (rep_std j Letter) A) ?_).mpr ?_
    · intro f u U hU
      apply tr_all _ _ _ _ (A.reidx u)
      intro y v V hV
      apply tr_ex _ _ _ _ (rep_std v.stage Letter)
      intro z w W hW
      exact (rep_ieval (rep_std w.stage Letter) (((A.reidx u).reidx v).reidx w)
        ((hU.reidx v).reidx w) hW).eq_iff (hV.reidx w)
    filter_upwards [(rep_truth (Lift.rep_map (fun J => Nonempty (J ↪ Letter)) A)).mp hj,
      (tr_nonempty _ _ A).mp ⟨x⟩] with i hi ne
    obtain ⟨e⟩ := hi
    exact ⟨_,(Function.leftInverse_invFun e.injective).surjective⟩
  have := testable_of_tiny hf hc
  obtain ⟨book,cov⟩ := shelf_cover
  obtain ⟨base⟩ : Nonempty ShelfGrid := by
    apply (tr_nonempty _ _ (rep_prod (rep_hfin repHor) (rep_hfin repHor))).mpr
    filter_upwards [(plt (rep_std .first 0) repHor).mp (horizonN_gt 0)] with i g
    exact ⟨⟨0,g⟩,⟨0,g⟩⟩
  have tryOne k : ∃ f : (Arr I J), ∀ i j, p i (r (book k j)) → p i (f i) := by
    have l := legal_ieval_const (book k)
    have u := legal_ieval_const r
    obtain ⟨f,g⟩ := partial_choose base (fun i j => p i (r (book k j)))
      (legal_fun fun _ _ a => plot_fun fun _ s _ b =>
       (hp.map (a.reindex s)).app (u.map (l.map b)))
    obtain ⟨b,e⟩ := (show Legal (fun i => r (book k (f i))) from
      legal_fun fun _ _ a => u.map (l.map ((legal_ieval_const f).map a))).internal
    exact ⟨b,fun i j h => (congrFun e i) ▸ g i j h⟩
  choose get G using tryOne
  have more (a : Finset (ℕ → ℕ)) :
      ∃ f : (Arr I J), ∀ i k, k ∈ a → p i (get k i) → p i (f i) := by
    induction a using Finset.induction_on with
    | empty => exact ⟨get id, by simp⟩
    | insert k _ _ ih =>
      obtain ⟨f,g⟩ := ih
      obtain ⟨b,e⟩ := (show Legal (fun i => if p i (get k i) then get k i else f i) from
        legal_fun fun _ _ a => plot_ite ((hp.map a).app ((legal_ieval_const (get k)).map a))
          ((legal_ieval_const (get k)).map a) ((legal_ieval_const f).map a)).internal
      refine ⟨b,fun i z m a => ?_⟩
      rw [← congrFun e i]
      split
      · assumption
      · rcases Finset.mem_insert.mp m with rfl|q
        · contradiction
        exact g _ _ q a
  by_contra! fail
  let P k := ppred fun i => ¬ p i (get k i)
  have e k i : i ∈ P k ↔ ¬ p i (get k i) := mem_ppred
    (legal_fun fun _ _ a => legal_not.map ((hp.map a).app ((legal_ieval_const (get k)).map a))) i
  obtain ⟨i,g⟩ := strong_sat hf hc P (fun a => by
    obtain ⟨f,w⟩ := more a
    obtain ⟨i,no⟩ := fail f
    exact ⟨i, fun k m => (e k i).mpr (no ∘ w i k m)⟩)
  obtain ⟨j,hj⟩ := h i
  obtain ⟨x,rfl⟩ := surj j
  obtain ⟨k,y,rfl⟩ := cov x
  exact (e k i).mp (g k) (G k i y hj)
theorem standard_book {α : Type u} [Nonempty α] (e : α ↪ Letter) :
    ∃ l : Hy (List α), (Truth (Lift.map₂ (fun l c => l.length ≤ c) l capacity)) ∧
      ∀ x : α, (Truth (Lift.map (fun l => x ∈ l) l)) := by
  let decode (b : Scroll) :=
    Function.invFun e (b.head?.getD (e Classical.ofNonempty))
  let j := Stage.bare Plane.Stage.first.next
  let l (s : Sample) := s.head.tape.flatten.map decode
  refine ⟨germ j l, ?_, ?_⟩
  · have := (test₂ (rep_germ j l) repr_capacity (fun l c => l.length ≤ c)).mpr
      (by
        filter_upwards [plane Plane.short] with w h
        simp only [l,List.length_map]
        exact (Plane.trim_prefix _ w.head).length_le.trans h)
    exact this
  intro x
  apply (rep_truth (Lift.rep_map (fun l => x ∈ l) (rep_germ j l))).mpr
  change ∀ᶠ w in full, x ∈ l (trim j w)
  filter_upwards [plane (Plane.capture .first (fun _ => [e x]))] with w g
  exact List.mem_map.mpr ⟨_,g,Function.leftInverse_invFun e.injective x⟩
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Whisk.Test
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter Growth ShelfModel

namespace Whisk
universe u v

structure Test where
  run : (fixed ℝ) → Prop
private theorem Test.ext {a b : Test} (e : a.run = b.run) : a = b := by
  cases a; cases b; congr

def check : Filter (fixed ℝ) := pure 2 ⊔ Swell

def Approximates {I : Sort*} (f : I → Test) (e : I → (fixed ℝ)) : Prop :=
  ∀ᶠ q in check, ∀ i, (f i).run q ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q (e i) 1)

def space : Space where
  Carrier := Test
  plot f := ∃ e, Plot e ∧ Approximates f e
  empty h _ := ⟨fun _ => 0, (legal_auto (0 : Hy ℝ)).plot, Eventually.of_forall fun _ i => (h ⟨i⟩).elim⟩
  reindex := by
    rintro I J x ⟨e,he,h⟩ r
    exact ⟨_,he.reindex r,h.mono fun _ u j => u (r j)⟩
  patch := by
    classical
    rintro I p x y z ⟨e,le,he⟩ ⟨d,ld,hd⟩ h k
    refine ⟨fun i => if i ∈ p then e i else d i, plot_ite ((plot_prop _).mpr ⟨p, fun _ => Iff.rfl⟩) le ld, ?_⟩
    refine (he.and hd).mono ?_
    rintro q ⟨xe,yd⟩ i
    beta_reduce
    split
    · rename_i hi; rw [h _ hi]; exact xe _
    · rename_i hi; rw [k _ hi]; exact yd _

instance : Law Test space where code := id

theorem witness {I : Obj} [Testable I] {f : I → Test} (lf : Legal f) :
    ∃ d, Legal d ∧ Approximates f d := by
  obtain ⟨J,r,s,eq⟩ := Testable.exists_retract (A := I)
  have w : Plot (fun j => f (r j)) := lf.map (plot_arr r)
  change ∃ e, Plot e ∧ Approximates (fun j => f (r j)) e at w
  obtain ⟨e,le,h⟩ := w
  have : Legal e := le.asLegal
  exact ⟨fun i => e (s i),legal_fun fun _ _ a => this.map ((legal_ieval_const s).map a),h.mono fun q e i => by simpa only [eq] using e (s i)⟩

theorem overspill {p : (fixed ℝ) → Prop} (lf : Legal (Test.mk p)) (h : p 2) : ∀ᶠ q in Swell, p q := by
  have h0 := horizonN_gt 0
  obtain ⟨i⟩ : Nonempty (HFin horizonN) :=
    (tr_nonempty _ _ (rep_hfin repHor)).mpr
      (((plt (rep_std .first 0) repHor).mp h0).mono fun _ g => ⟨⟨0,g⟩⟩)
  obtain ⟨d,_,b⟩ := witness (f := fun _ : HFin horizonN => Test.mk p) (legal_fun fun _ _ _ => lf.plot)
  obtain ⟨e,s⟩ := eventually_sup.mp b
  filter_upwards [s,swell_tiny (((eventually_pure.mp e) i).mp h)] with q e t using (e i).mpr t

namespace Test

def const (p : Prop) : Test := ⟨fun _ => p⟩

def both (a b : Test) : Test := ⟨fun q => a.run q ∧ b.run q⟩

def either (a b : Test) : Test := ⟨fun q => a.run q ∨ b.run q⟩

theorem legal_const : Legal const := by
  classical
  (apply legal_fun; intro I p lp)
  exact ⟨fun i => if p i then 0 else 1, plot_ite lp (legal_auto (0 : Hy ℝ)).plot (legal_auto (1 : Hy ℝ)).plot, Eventually.of_forall (by
    intro q i
    change p i ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q ((if p i then 0 else 1)) 1)
    split
    · exact iff_of_true (by assumption) (fun k => one_ne_zero (Grow.eq_zero k))
    · exact iff_of_false (by assumption) (fun k => k (Grow.refl _)))⟩

private theorem small_of_le {q x y : Hy ℝ} (h : |x| ≤ |y|)
    (k : Growth.Much q y 1) : Growth.Much q x 1 :=
  fun a => k (Grow.trans a (Grow.of_abs_le h))

private theorem small_abs {q x : Hy ℝ} :
    Growth.Much q |x| 1 ↔ Growth.Much q x 1 :=
  ⟨small_of_le (abs_abs x).ge,small_of_le (abs_abs x).le⟩

theorem legal_both : Legal both := by
  (apply legal_fun; intro I a la; apply plot_fun; intro wdI2 wdR2 b lb; have la := la.reindex wdR2; let a := fun i => a (wdR2 i))
  obtain ⟨e,le,he⟩ := witness la.asLegal
  obtain ⟨d,ld,hd⟩ := witness lb.asLegal
  refine ⟨fun i => max |e i| |d i|,Lift.plot_map₂ (fun a b : ℝ => max a b)
    (legal_abs.map (le.map (plot_id _))) (legal_abs.map (ld.map (plot_id _))),(he.and hd).mono ?_⟩
  rintro q ⟨xe,yd⟩ i
  change (a i).run q ∧ (b i).run q ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q (max |e i| |d i|) 1)
  rw [xe,yd]
  have aux {x y : Hy ℝ} (h : |x| ≤ |y|) (a : Growth.Much q y 1) :
      Growth.Much q x 1 := small_of_le h a
  rcases le_total |e i| |d i| with h|h
  · rw [max_eq_right h]
    exact ⟨fun a => small_abs.mpr a.2,fun a => ⟨aux h (small_abs.mp a),small_abs.mp a⟩⟩
  · rw [max_eq_left h]
    exact ⟨fun a => small_abs.mpr a.1,fun a => ⟨small_abs.mp a,aux h (small_abs.mp a)⟩⟩

theorem legal_either : Legal either := by
  (apply legal_fun; intro I a la; apply plot_fun; intro wdI2 wdR2 b lb; have la := la.reindex wdR2; let a := fun i => a (wdR2 i))
  obtain ⟨e,le,he⟩ := witness la.asLegal
  obtain ⟨d,ld,hd⟩ := witness lb.asLegal
  refine ⟨fun i => min |e i| |d i|,Lift.plot_map₂ (fun a b : ℝ => min a b)
    (legal_abs.map (le.map (plot_id _))) (legal_abs.map (ld.map (plot_id _))),(he.and hd).mono ?_⟩
  rintro q ⟨xe,yd⟩ i
  change (a i).run q ∨ (b i).run q ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q (min |e i| |d i|) 1)
  rw [xe,yd]
  have aux {x y : Hy ℝ} (h : |x| ≤ |y|) (a : Growth.Much q y 1) :
      Growth.Much q x 1 := small_of_le h a
  rcases le_total |e i| |d i| with h|h
  · rw [min_eq_left h]
    exact ⟨fun a => small_abs.mpr (a.elim id (aux h)),fun a => Or.inl (small_abs.mp a)⟩
  · rw [min_eq_right h]
    exact ⟨fun a => small_abs.mpr (a.elim (aux h) id),fun a => Or.inr (small_abs.mp a)⟩

def all {ι : Sort u} (f : ι → Test) : Test := ⟨fun q => ∀ i, (f i).run q⟩

def some {ι : Sort u} (f : ι → Test) : Test := ⟨fun q => ∃ i, (f i).run q⟩

variable {I : Probe}

private theorem sigma {J : I → Obj.{u}} (hJ : Plot J) [∀ i, Testable (J i)]
    {f : ∀ i, Obj.El (J i) → Test} (lf : Plot f) :
    ∃ e : ∀ i, (Arr (J i) ((fixed ℝ))), Legal e ∧
    ∀ᶠ q in check, ∀ i j, (f i j).run q ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q (e i j) 1) := by
  obtain ⟨J,rfl⟩ := hJ.internal
  have : Legal f := lf.asLegal
  have l : Legal (fun p : ISigma J => f (ISigma.fst p) (ISigma.snd p)) := by
    apply legal_fun
    intro W p hp
    have h := plot_push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) (fun ρ => Sigma ρ.2)
      (legal_auto (push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Type u) (Arr I (fixed (Type u)))
        (push PUnit.{1} (fun _ => Type 3) (fixed (Type 3)) empty I.obj) J) W) hp
    exact (this.map (plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × Sigma ρ.2)
      (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) h)).app
      (plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × Sigma ρ.2)
        (fun ρ => ρ.1.2 ρ.2.1) (fun ρ => ρ.2.2) h)
  obtain ⟨d,ld,hd⟩ := witness l
  obtain ⟨d,rfl⟩ := ld.internal
  refine ⟨curryISigma d,legal_curry d,hd.mono fun q e i j => ?_⟩
  rw [eval_curry]
  simpa only [ISigma.apply_mk] using e (ISigma.mk i j)

section

variable {J : Obj.{u}}

private theorem stat_fits (φ : ∀ A : Type u, (A → ℝ) → ℝ) (d : Arr J (fixed ℝ)) :
    Fits ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → ℝ)) (fun _ => ℝ) (fun η => φ η.1.2 η.2) (push ((_ : PUnit.{1}) × Type u) (fun η => η.2 → ℝ) (Arr J (fixed ℝ)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty J) d) (fixed ℝ) := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy J
  obtain ⟨r,D,hD⟩ := (rep_arr ha (rep_std j ℝ)).exists_rep d
  exact fits _ _ _ _ _ _ (models_push _ (fun η => η.2 → ℝ) (Arr J (fixed ℝ)) _ d _ _
    (models_push _ (fun _ => Type u) (fixed (Type u)) _ J _ _ models_empty (ha.reidx r)) hD) (rep_std r.stage ℝ)

private def stat (φ : ∀ A : Type u, (A → ℝ) → ℝ) (d : Arr J (fixed ℝ)) : Hy ℝ :=
  read ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → ℝ)) (fun _ => ℝ) (fun η => φ η.1.2 η.2) (push ((_ : PUnit.{1}) × Type u) (fun η => η.2 → ℝ) (Arr J (fixed ℝ)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty J) d) (fixed ℝ) (stat_fits φ d)

private theorem rep_stat (φ : ∀ A : Type u, (A → ℝ) → ℝ) {j : Stage} {a : Sample → Type u} (ha : Rep j J a)
    {d : Arr J (fixed ℝ)} {D : ∀ i, a i → ℝ} (hd : Rep j d D) :
    Rep j (stat φ d) (fun i => φ (a i) (D i)) :=
  rep_read ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → ℝ)) (fun _ => ℝ) (fun η => φ η.1.2 η.2) (push ((_ : PUnit.{1}) × Type u) (fun η => η.2 → ℝ) (Arr J (fixed ℝ)) (push PUnit.{1} (fun _ => Type u) (fixed (Type u)) empty J) d) (fixed ℝ) (stat_fits φ d) (fun i => ⟨⟨PUnit.unit,a i⟩,D i⟩)
    (models_push _ (fun η => η.2 → ℝ) (Arr J (fixed ℝ)) _ d _ _
      (models_push _ (fun _ => Type u) (fixed (Type u)) _ J _ _ models_empty ha) hd)

private theorem plot_stat (φ : ∀ A : Type u, (A → ℝ) → ℝ) {P : Probe} {L : P → Obj.{u}} (hl : Plot L)
    {e : ∀ i, Arr (L i) (fixed ℝ)} (he : Plot e) : Plot (fun i => stat φ (e i)) :=
  plot_read ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → ℝ)) (fun _ => ℝ) (fun η => φ η.1.2 η.2)
    (A := fun _ => fixed ℝ) (h := fun i => stat_fits φ (e i))
    (plot_push ((_ : PUnit.{1}) × Type u) (fun η => η.2 → ℝ) (A := fun i => Arr (L i) (fixed ℝ))
      (plot_push PUnit.{1} (fun _ => Type u) (A := fun _ => fixed (Type u)) (legal_auto empty P) hl) he)

private def peak (d : Arr J (fixed ℝ)) : (fixed ℝ) := stat (fun _ y => sSup (insert (0:ℝ) (Set.range fun j => min |y j| 1))) d

private theorem rep_peak {j : Stage} {a : Sample → Type u} (ha : Rep j J a)
    {d : Arr J (fixed ℝ)} {D : ∀ i, a i → ℝ} (hd : Rep j d D) :
    Rep j (peak d) (fun i => sSup (insert (0:ℝ) (Set.range fun j => min |D i j| 1))) :=
  rep_stat (fun _ y => sSup (insert (0:ℝ) (Set.range fun j => min |y j| 1))) ha hd

private theorem plot_peak {P : Probe} {L : P → Obj.{u}} (hl : Plot L)
    {e : ∀ i, Arr (L i) (fixed ℝ)} (he : Plot e) : Plot (fun i => peak (e i)) :=
  plot_stat (fun _ y => sSup (insert (0:ℝ) (Set.range fun j => min |y j| 1))) hl he

private def valley (d : Arr J (fixed ℝ)) : (fixed ℝ) := stat (fun _ y => sInf (insert (1:ℝ) (Set.range fun j => |y j|))) d

private theorem rep_valley {j : Stage} {a : Sample → Type u} (ha : Rep j J a)
    {d : Arr J (fixed ℝ)} {D : ∀ i, a i → ℝ} (hd : Rep j d D) :
    Rep j (valley d) (fun i => sInf (insert (1:ℝ) (Set.range fun j => |D i j|))) :=
  rep_stat (fun _ y => sInf (insert (1:ℝ) (Set.range fun j => |y j|))) ha hd

private theorem plot_valley {P : Probe} {L : P → Obj.{u}} (hl : Plot L)
    {e : ∀ i, Arr (L i) (fixed ℝ)} (he : Plot e) : Plot (fun i => valley (e i)) :=
  plot_stat (fun _ y => sInf (insert (1:ℝ) (Set.range fun j => |y j|))) hl he

private theorem peak_tiny (q) (d : (Arr J ((fixed ℝ)))) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q (peak d) 1) ↔ ∀ j, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q (d j) 1) := by
  have eq (x) : peak d ≤ x ↔ 0 ≤ x ∧ ∀ j, min |d j| 1 ≤ x := by
    obtain ⟨j,a,b,hA,hb⟩ := pair_rep_hy J x
    obtain ⟨r,D,hd⟩ := (rep_arr hA (rep_std j ℝ)).exists_rep d
    have A := hA.reidx r
    have X := hb.reidx r
    refine (ple (rep_peak A hd) X).trans (Iff.trans ?_ (tr_and _ _ _ _ (ple (pz _) X)
      (tr_all _ _ _ (fun i a => min |D i a| 1 ≤ b (r i)) A ?_)).symm)
    · apply eventually_congr
      refine .of_forall fun i => ?_
      rw [csSup_le_iff _ (Set.insert_nonempty ..)]
      · simp
      · exact ⟨1,by simp [upperBounds]⟩
    · intro y w Y hy
      have t := rep_ieval (A.reidx w) (rep_std _ ℝ) (hd.reidx w) hy
      have absd := pmax t (pn t)
      exact ple (pmin absd (po _)) (X.reidx w)

  obtain ⟨h,g⟩ := (eq _).mp le_rfl
  constructor
  · intro a j
    have hp : |peak d| < |(1 : Hy ℝ)| := OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt a
    rw [abs_of_nonneg h,abs_one] at hp
    have l := (min_le_iff.mp (g j)).resolve_right hp.not_ge
    exact small_of_le (l.trans (le_abs_self _)) a
  intro e
  by_contra a
  have ge : Grow q 1 (peak d) := Classical.byContradiction a
  have po : 0 < peak d := h.lt_of_ne fun he => one_ne_zero (Grow.eq_zero (he.symm ▸ ge))
  have z : Grow q (peak d) (peak d / 2) := by
    simpa only [add_halves] using Grow.add (g:=q) (Grow.refl (peak d / 2)) (Grow.refl _)
  have hh : peak d ≤ peak d / 2 := (eq _).mpr ⟨by positivity,fun j => by
    apply min_le_of_left_le
    by_contra! u
    exact e j (Grow.trans (Grow.trans ge z) (Grow.of_abs_le (by rw [abs_of_pos (half_pos po)]; exact u.le)))⟩
  exact (half_lt_self po).not_ge hh

private theorem valley_tiny [Testable J] (q) (d : (Arr J ((fixed ℝ)))) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q (valley d) 1) ↔ ∃ j, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q (d j) 1) := by
  have eq (x) : x ≤ valley d ↔ x ≤ 1 ∧ ∀ j, x ≤ |d j| := by
    obtain ⟨j,a,b,hA,hb⟩ := pair_rep_hy J x
    obtain ⟨r,D,hd⟩ := (rep_arr hA (rep_std j ℝ)).exists_rep d
    have A := hA.reidx r
    have X := hb.reidx r
    refine (ple X (rep_valley A hd)).trans (Iff.trans ?_ (tr_and _ _ _ _ (ple X (po _))
      (tr_all _ _ _ (fun i a => b (r i) ≤ |D i a|) A ?_)).symm)
    · apply eventually_congr
      refine .of_forall fun i => ?_
      rw [le_csInf_iff _ (Set.insert_nonempty ..)]
      · simp
      · exact ⟨0,by simp [lowerBounds]⟩
    · intro y w Y hy
      have t := rep_ieval (A.reidx w) (rep_std _ ℝ) (hd.reidx w) hy
      have absd := pmax t (pn t)
      exact ple (X.reidx w) absd

  have a := (eq 0).mpr ⟨zero_le_one,fun _ => abs_nonneg _⟩
  constructor
  · intro h
    have k : valley d < 1 := lt_of_not_ge fun he => h (Grow.of_abs_le (by
      rw [abs_one,abs_of_nonneg a]; exact he))
    have fin : HFinite J := Testable.finite
    obtain ⟨j,e⟩ : ∃ j, |d j| = valley d := by
      obtain ⟨j,A,hA⟩ := exists_rep_hy J
      obtain ⟨r,D,hD⟩ := (rep_arr hA (rep_std j ℝ)).exists_rep d
      have ha := hA.reidx r
      have v := rep_valley ha hD
      refine (tr_ex _ _ _ (fun i x => |D i x| = sInf (insert (1:ℝ) (Set.range fun j => |D i j|))) ha ?_).mpr ?_
      · intro x w X hX
        have c := rep_ieval (ha.reidx w) (rep_std _ ℝ) (hD.reidx w) hX
        exact (pmax c (pn c)).eq_iff (v.reidx w)
      filter_upwards [(rep_finite ha).mp fin.out,(plt v (po _)).mp k] with i hi l
      have z := (Set.insert_nonempty ..).csInf_mem ((Set.finite_range fun j => |D i j|).insert 1)
      exact Or.resolve_left z l.ne
    exact ⟨j,small_abs.mp (e.symm ▸ h)⟩

  · rintro ⟨j,e⟩
    exact small_of_le (by rw [abs_of_nonneg a]; exact ((eq _).mp le_rfl).2 j) e

end

theorem legal_all : Legal (fun (J : Obj.{u}) [Testable J] => @all J) := by
  apply legal_fun
  intro I J lJ
  apply plot_fun
  intro W r t ht
  apply plot_fun
  intro P s
  have u := (lJ.reindex r).reindex s
  letI tt : ∀ i, Testable (J (r (s i))) := fun i => t (s i)
  intro f lf

  obtain ⟨e,le,h⟩ := sigma (I := P) (J := fun i => J (r (s i))) u (f:=f) lf
  refine ⟨fun i => peak (e i),plot_peak u (le.map (plot_id _)),h.mono fun q b i => ?_⟩
  beta_reduce
  rw [peak_tiny]
  exact forall_congr' (b i)

theorem legal_all_prop : Legal (fun J : Prop => @all J) := by
  classical
  have eq (p : Prop) (f : p → Test) :
      all f = if h : p then f h else const True := by
    apply Test.ext
    funext q
    apply propext
    split
    · exact ⟨fun k => k (by assumption), fun e _ => e⟩
    · exact ⟨fun _ => trivial, fun _ a => (by assumption : ¬p) a |>.elim⟩
  simp_rw [show (fun J : Prop => @all J) = fun J f => _ from
    funext fun _ => funext (eq _)]
  exact legal_fun fun _ _ l => plot_fun fun _ r _ h =>
    plot_dite (l.reindex r) h (plot_fun fun _ _ _ _ => (legal_const.app (legal_auto True)).plot)

theorem legal_some : Legal (fun (J : Obj.{u}) [Testable J] => @some J) := by
  apply legal_fun
  intro I J lJ
  apply plot_fun
  intro W r t ht
  apply plot_fun
  intro P s
  have u := (lJ.reindex r).reindex s
  letI tt : ∀ i, Testable (J (r (s i))) := fun i => t (s i)
  intro f lf

  obtain ⟨e,le,h⟩ := sigma (I := P) (J := fun i => J (r (s i))) u (f:=f) lf
  refine ⟨fun i => valley (e i),plot_valley u (le.map (plot_id _)),h.mono fun q b i => ?_⟩
  beta_reduce
  rw [valley_tiny]
  exact exists_congr (b i)

theorem legal_some_prop : Legal (fun J : Prop => @some J) := by
  classical
  have eq (p : Prop) (f : p → Test) :
      some f = if h : p then f h else const False := by
    apply Test.ext
    funext q
    apply propext
    split
    · exact ⟨fun ⟨_,k⟩ => k, fun e => ⟨by assumption,e⟩⟩
    · exact ⟨fun ⟨w,_⟩ => (by assumption : ¬p) w, fun n => False.elim n⟩
  simp_rw [show (fun J : Prop => @some J) = fun J f => _ from
    funext fun _ => funext (eq _)]
  exact legal_fun fun _ _ l => plot_fun fun _ r _ h =>
    plot_dite (l.reindex r) h (plot_fun fun _ _ _ _ => (legal_const.app (legal_auto False)).plot)
end Test
end Whisk
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Down.Swell
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

open ScaleSeq Growth Filter ShelfModel

private lemma tiny_big (n : ℕ) : std n < tinyHorizon := by
  apply (std_lt_idx n).trans_le
  apply le_tinyHorizon
  have b := Grow.trans_much (Grow.base_of_le (x := Q 2) le_rfl) (Q_below 2)
  have h : Q 2 ≤ horizonH := (le_abs_self _).trans
    ((Much.abs_lt b).le.trans_eq (abs_of_pos horizon_inf.1))
  have hr : Rep .first (Q 2) (fun i => ((2 ^ (2 ^ (i.idx ^ (2+1))) : ℕ) : ℝ)) :=
    phnat (α := ℝ) (ppow (rep_std .first (2 : ℕ))
      (ppow (rep_std .first (2 : ℕ)) (pnp (2+1) repr_idx)))
  apply (rep_truth (Lift.rep_map₂ (fun η H => η.1^(η.2+1) ≤ H)
    (Lift.rep_map₂ Prod.mk repr_idx repr_idx) repHor)).mpr
  filter_upwards [(ple hr (phnat (α := ℝ) repHor)).mp h,
    (plt (rep_std .first 1) repr_idx).mp (std_lt_idx 1)] with i g hp
  rw [Nat.cast_le] at g
  apply le_trans _ g
  let t := i.idx
  change 1 < t at hp
  change t ^ (t+1) ≤ 2 ^ (2 ^ (t ^ (2+1)))
  calc
    _ ≤ (2 ^ t) ^ (t + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      apply le_trans _ Nat.lt_two_pow_self.le
      exact (Nat.mul_le_mul_left _ (show t + 1 ≤ t ^ 2 by nlinarith)).trans_eq (by ring)

lemma swell_many {P : (fixed ℝ) → (ℕ → ℕ) → Prop} (h : ∀ k, ∀ᶠ q in Swell, P q k) :
    ∀ᶠ q in Swell, ∀ k, P q k := by
  change ∀ k, ∀ᶠ x in Slow, P (x⁻¹) k at h
  choose c tiny enough using fun k => eventually_slow_iff.mp (h k)
  let I := HFin tinyHorizon
  have bound : hcard I ≤ tinyHorizon := by simp [I]
  have := testable_of_tiny (by unfold I; infer_instance) bound
  let v := (⊥ : Scale).v
  let gap (i : I) : (fixed ℝ) := (v ^ hval i)⁻¹
  have lg : Legal gap := by
    apply legal_fun
    intro J x u
    have a : Plot (fun i => hval (x i)) :=
      plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun _ => ℕ) (fun ρ => ↑ρ.2)
        (plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
          (legal_auto (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty tinyHorizon) J) u)
    exact Lift.plot_map (fun x : ℝ => x⁻¹)
      (Lift.plot_map₂ (fun (x : ℝ) (n : ℕ) => x ^ n) (legal_all v).plot a)
  let A (k : ℕ → ℕ) (i : I) := c k ≤ gap i ∧ |gap i| < (v ^ k 0)⁻¹
  let T k := ppred (A k)
  have e k i : i ∈ T k ↔ A k i := mem_ppred (legal_fun fun _ _ l =>
    (legal_and.map (legal_truth.map (Lift.plot_map₂ (fun a b : ℝ => a ≤ b)
      (legal_all (c k)).plot (lg.map l)))).app
    (legal_truth.map (Lift.plot_map₂ (fun a b : ℝ => a < b)
      (legal_abs.map (lg.map l)) (legal_all (v ^ k 0)⁻¹).plot))) i
  have vp : 1 < v := lt_of_lt_of_le (by norm_num) (⊥ : Scale).two_le
  obtain ⟨i,ti⟩ := strong_sat (by unfold I;infer_instance) bound T (by
    intro s
    let n := s.sup (· 0) + 1
    obtain ⟨i,ei⟩ : ∃ i : I, hval i = std n := by
      have b := tiny_big n
      unfold I
      obtain ⟨r,_,hr⟩ := reindex_of_eventually ((plt (rep_std .first n) repr_root).mp b)
      obtain ⟨i,hi⟩ := (rep_hfin (repr_root.reidx r)).exists_represented (fun k => ⟨n,hr k⟩)
      exact ⟨i,(rep_hval (repr_root.reidx r) hi).unique (rep_std r.stage n)⟩
    have g : gap i = (v ^ n)⁻¹ := by
      unfold gap; rw [ei]
      obtain ⟨j,a,ha⟩ := exists_rep_hy v
      exact congrArg Inv.inv ((ppow ha (rep_std j n)).unique (pnp n ha))
    refine ⟨i,fun k hk => (e k i).mpr ?_⟩
    unfold A; rw [g]
    have vk := small_bot.mp (tiny k)
    have vz : 0 < v := (⊥ : Scale).v_pos
    refine ⟨(le_abs_self _).trans (Scale.tiny_iff.mp vk n).le,?_⟩
    rw [abs_of_pos (by positivity),inv_lt_inv₀ (by positivity) (by positivity)]
    exact pow_lt_pow_right₀ vp (Nat.lt_add_one_iff.mpr (Finset.le_sup (f := (· 0)) hk)))
  have h_all k := (e k i).mp (ti k)
  have : (⊥ : Scale).Tiny (gap i) := Scale.tiny_iff.mpr fun n => (h_all (fun _ => n)).2
  exact via_slow <| eventually_slow_iff.mpr ⟨gap i,small_bot.mpr this,
    fun x xp xt xlo k => enough k x xp xt ((h_all k).1.trans xlo)⟩

open Cardinal ShelfModel

class Common (A : Obj.{0}) : Prop where
  size : (Truth (Lift.map (fun A => #A ≤ 𝔠) A))

instance {A B} [Common A] [Common B] : Common ((ProdObj A B)) := ⟨by
  have a := Common.size (A := A)
  have b := Common.size (A := B)
  obtain ⟨j,x,y,hx,hy⟩ := pair_rep_hy A B
  apply (rep_truth (Lift.rep_map (fun A => #A ≤ 𝔠) (rep_prod hx hy))).mpr
  filter_upwards [(rep_truth (Lift.rep_map (fun A => #A ≤ 𝔠) hx)).mp a,
    (rep_truth (Lift.rep_map (fun A => #A ≤ 𝔠) hy)).mp b] with i a b
  rw [mk_prod]
  simp only [lift_id]
  exact (mul_le_mul' a b).trans (by simp)⟩

instance : Common (fixed ℝ) := ⟨(rep_truth (Lift.rep_map (fun A => #A ≤ 𝔠)
  (rep_std .first ℝ))).mpr (.of_forall fun _ => mk_real.le)⟩

instance : Common (fixed Square.Stamp) := ⟨by
  apply (rep_truth (Lift.rep_map (fun A => #A ≤ 𝔠) (rep_std .first Square.Stamp))).mpr
  refine .of_forall fun _ => ?_
  have e : Function.Injective (fun s : Square.Stamp => (s.a,s.b,s.t)) := by
    intro s t h
    simp at h
    exact Square.Stamp.ext h.1 h.2.1 h.2.2
  exact (mk_le_of_injective e).trans (by simp [mk_prod,mk_real])⟩

lemma swPair {A B : Obj.{0}} {P : (fixed ℝ) → A → B → Prop}
    (h : ∀ᶠ q in Swell, ∀ i : (ProdObj A B), P q (ifst i) (isnd i)) :
    ∀ᶠ q in Swell, ∀ a b, P q a b :=
  h.mono fun _ k a b => by simpa using k (ipair a b)

lemma swIntro {A : Obj.{0}} [Common A] {P : (fixed ℝ) → A → Prop}
    (h : ∀ f : (Arr ShelfGrid A), ∀ᶠ q in Swell, ∀ i, P q (f i)) :

    ∀ᶠ q in Swell, ∀ a, P q a := by
  cases isEmpty_or_nonempty A
  · exact .of_forall fun _ a => isEmptyElim a
  obtain ⟨f,hf⟩ : ∃ f : (Arr (fixed Letter) A), ∀ a, ∃ l, f l = a := by
    have ac := Common.size (A := A)
    have na : Nonempty A := inferInstance
    obtain ⟨j,a,hA⟩ := exists_rep_hy A
    refine (tr_ex _ _ _ (fun i (f : Letter → a i) => ∀ y, ∃ z, f z = y)
      (rep_arr (rep_std j Letter) hA) ?_).mpr ?_
    · intro f u U hU
      apply tr_all _ _ _ _ (hA.reidx u)
      intro y v V hV
      apply tr_ex _ _ _ _ (rep_std v.stage Letter)
      intro z w W hW
      exact (rep_ieval (rep_std w.stage Letter) (((hA.reidx u).reidx v).reidx w)
        ((hU.reidx v).reidx w) hW).eq_iff (hV.reidx w)
    filter_upwards [(rep_truth (Lift.rep_map (fun A => #A ≤ 𝔠) hA)).mp ac,
      (tr_nonempty _ _ hA).mp na] with i ac ne
    have g : Function.Injective (fun x : Set ℕ => (⟨1,x⟩ : Letter)) := by
      intro _ _ e
      exact eq_of_heq (Sigma.mk.inj e).2
    have k := mk_le_of_injective g
    rw [mk_set_nat] at k
    obtain ⟨e⟩ := ac.trans k
    exact ⟨Function.invFun e,fun x => ⟨_, Function.leftInverse_invFun e.injective x⟩⟩
  obtain ⟨v,cov⟩ := shelf_cover
  have allk : ∀ᶠ q in Swell, ∀ k i, P q (icomp f (v k) i) := swell_many (fun _ => h _)
  filter_upwards [allk] with q z a
  obtain ⟨l,rfl⟩ := hf a
  obtain ⟨k,i,rfl⟩ := cov l
  simpa using z k i

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Whisk.Formula
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter Growth

namespace Whisk

structure Flake where
  amount : (fixed ℝ)

def fspace : Space where
  Carrier := Flake
  plot f := ∃ e, Plot e ∧ ∀ᶠ q in check, ∀ i, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq q ((f i).amount) (e i))
  empty h _ := ⟨fun _ => 0, (legal_auto (0 : Hy ℝ)).plot, Eventually.of_forall fun _ i => (h ⟨i⟩).elim⟩
  reindex := by
    rintro I J x ⟨e,he,h⟩ r
    exact ⟨_,he.reindex r,h.mono fun _ u j => u (r j)⟩
  patch := by
    classical
    rintro I p x y z ⟨e,le,he⟩ ⟨d,ld,hd⟩ h k
    refine ⟨fun i => if i ∈ p then e i else d i, plot_ite ((plot_prop _).mpr ⟨p,fun _ => Iff.rfl⟩) le ld, (he.and hd).mono ?_⟩
    rintro q ⟨xe,yd⟩ i
    beta_reduce
    split
    · rename_i hi; rw [h _ hi]; exact xe _
    · rename_i hi; rw [k _ hi]; exact yd _

instance : Law Flake fspace where code := id

theorem legal_flake : Legal Flake.mk := by
  (apply legal_fun; intro I x lx)
  exact ⟨x,lx,Eventually.of_forall fun _ _ => AlmostEq.refl _⟩

variable {G : Scale}

theorem through (h : ⊥ < G) : ∀ᶠ q in check, G.Mod q :=
  eventually_sup.mpr ⟨eventually_pure.mpr (G.mod_std 2), (swell_lt G h).mono fun q e =>
    Grow.base_of_le (le_of_not_ge fun k => e (Grow.base_of_le k))⟩

theorem legal_res (h : ⊥ < G) :
    Legal (fun x : G.R => Flake.mk x.val) := by
  (apply legal_fun; intro I x lx)
  obtain ⟨e,he⟩ := lx.asLegal.approxRes
  exact ⟨_,plot_arr e,(through h).mono fun q w i => fun k =>
    AlmostEq.symm (he i) (Grow.change k w)⟩

namespace Test

def le (x y : Flake) : Test := ⟨fun q => (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE q x.amount y.amount)⟩

def much (x y : (fixed ℝ)) : Test := ⟨fun q => (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q x y)⟩

def big (x : Flake) : Test := ⟨fun q => (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q 1 x.amount)⟩

theorem legal_le : Legal le := by
  (apply legal_fun; intro I x lx; apply plot_fun; intro wdI2 wdR2 y ly; have lx := lx.reindex wdR2; let x := fun i => x (wdR2 i))
  obtain ⟨e,le',he⟩ := lx
  obtain ⟨d,ld,hd⟩ := ly
  refine ⟨fun i => max (e i - d i) 0, Lift.plot_map₂ (fun a b : ℝ => max a b)
      (Lift.plot_map₂ (fun a b : ℝ => a - b) le' ld) (legal_auto (0 : Hy ℝ)).plot,(he.and hd).mono ?_⟩
  rintro q ⟨a,b⟩ i
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE q ((x i).amount) ((y i).amount)) ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q (max (e i - d i) 0) 1)
  have hx : Growth.AlmostEq q ((x i).amount) (e i) := a i
  have hy : Growth.AlmostEq q ((y i).amount) (d i) := b i
  exact ⟨fun u => AlmostLE.trans (AlmostEq.le (AlmostEq.symm hx))
    (AlmostLE.trans u (AlmostEq.le hy)),fun u => AlmostLE.trans (AlmostEq.le hx)
    (AlmostLE.trans u (AlmostEq.le (AlmostEq.symm hy)))⟩

theorem legal_big : Legal big := by
  (apply legal_fun; intro I x lx)
  obtain ⟨e,le,he⟩ := lx
  refine ⟨fun i => (max 1 |e i|)⁻¹,Lift.plot_map (fun a : ℝ => a⁻¹)
      (Lift.plot_map₂ (fun a b : ℝ => max a b) (legal_auto (1 : Hy ℝ)).plot (legal_abs.map le)),he.mono ?_⟩
  intro q a i
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q 1 ((x i).amount)) ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q ((max 1 |e i|)⁻¹) 1)
  have hx : Growth.AlmostEq q ((x i).amount) (e i) := a i
  have hp : 0 < max 1 |e i| := zero_lt_one.trans_le (le_max_left ..)
  rw [← small_recip hp]
  apply not_congr
  constructor
  · intro g
    have b := AlmostEq.bounded (AlmostEq.symm hx) g
    rcases le_total 1 |e i| with h|h
    · rw [max_eq_right h]
      exact Grow.trans (Grow.of_abs_le (abs_abs _).le) b
    · rw [max_eq_left h]
      exact Grow.refl _
  · intro g
    exact AlmostEq.bounded hx (Grow.trans (Grow.of_abs_le
      (by rw [abs_of_pos hp]; exact le_max_right ..)) g)

theorem legal_much : Legal much := by
  (apply legal_fun; intro I x lx; apply plot_fun; intro wdI2 wdR2 y ly; have lx := lx.reindex wdR2; let x := fun i => x (wdR2 i))
  refine ⟨fun i => if y i = 0 then 1 else x i / y i, plot_ite (((legal_internal_eq.app
      (legal_auto (fixed ℝ))).map ly).app (legal_auto (0 : Hy ℝ)).plot)
      (legal_auto (1 : Hy ℝ)).plot (Lift.plot_map₂ (fun a b : ℝ => a / b) lx ly),Eventually.of_forall ?_⟩
  intro q i
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q (x i) (y i)) ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q ((if y i = 0 then 1 else x i / y i)) 1)
  split
  · rename_i h
    rw [h]
    exact iff_of_false (fun e => e (Grow.zero _)) (fun e => e (Grow.refl _))
  · rename_i h
    apply not_congr
    constructor
    · intro g
      simpa [h,div_eq_mul_inv] using Grow.mul g (Grow.refl (y i)⁻¹)
    · intro g
      simpa [h] using Grow.mul g (Grow.refl (y i))

universe u

def neg (p : (fixed ℝ) → Prop) : Test := mk fun q => ¬p q

variable {p r : (fixed ℝ) → Prop} {ι : Sort u} {s : (fixed ℝ) → ι → Prop}

theorem mk_const (a : Prop) : mk (fun _ => a) = const a := rfl

theorem neg_const (a : Prop) : neg (fun _ => a) = const (¬a) := rfl

theorem mk_and : mk (fun q => p q ∧ r q) = both (mk p) (mk r) := rfl

theorem mk_or : mk (fun q => p q ∨ r q) = either (mk p) (mk r) := rfl

theorem mk_all :
    mk (fun q => ∀ i, s q i) = all (fun i => mk fun q => s q i) := rfl

theorem mk_some :
    mk (fun q => ∃ i, s q i) = some (fun i => mk fun q => s q i) := rfl

theorem mk_imp :
    mk (fun q => p q → r q) = either (neg p) (mk r) := by
  apply Test.ext; funext q; apply propext; exact imp_iff_not_or

theorem mk_nn : neg (fun q => ¬p q) = mk p := by apply Test.ext; funext q; apply propext; exact not_not

theorem mk_nand :
    neg (fun q => (p q ∧ r q)) = either (neg p) (neg r) := by
  apply Test.ext; funext q; apply propext; exact not_and_or

theorem mk_nor :
    neg (fun q => (p q ∨ r q)) = both (neg p) (neg r) := by
  apply Test.ext; funext q; apply propext; exact not_or

theorem mk_nall :
    neg (fun q => ∀ i, s q i) = some (fun i => neg fun q => s q i) := by
  apply Test.ext; funext q; apply propext; exact not_forall

theorem mk_nsome :
    neg (fun q => ∃ i, s q i) = all (fun i => neg fun q => s q i) := by
  apply Test.ext; funext q; apply propext; exact not_exists

theorem mk_nimp :
    neg (fun q => (p q → r q)) = both (mk p) (neg r) := by
  apply Test.ext; funext q; apply propext; exact Classical.not_imp

variable {x y : (fixed ℝ)}

theorem mk_le : mk (fun q => (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE q x y)) = le ⟨x⟩ ⟨y⟩ := rfl

theorem mk_eq :
    mk (fun q => (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq q x y)) = both (le ⟨x⟩ ⟨y⟩) (le ⟨y⟩ ⟨x⟩) := by
  apply Test.ext; funext q; apply propext; change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq q x y) ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE q x y) ∧ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE q y x)
  exact ⟨fun a => ⟨AlmostEq.le a,AlmostEq.le (AlmostEq.symm a)⟩,
    fun a => AlmostLE.antisymm a.1 a.2⟩

theorem mk_much : mk (fun q => (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q x y)) = much x y := rfl

theorem mk_small : mk (fun q => (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q x 1)) = mk (fun q => (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq q x 0)) := by
  apply Test.ext; funext q; apply propext; change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q x 1) ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq q x 0)
  exact iff_of_eq (by change Growth.Much q x 1 = Growth.Much q (x-0) 1; rw [sub_zero])

theorem mk_big : mk (fun q => (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q 1 x)) = big ⟨x⟩ := rfl

theorem mk_ngrow : neg (fun q => (OAI.NumberTheory.RankCircuits.Growth.Grow q x y)) = mk (fun q => (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much q y x)) := rfl

end Test

end Whisk

open Whisk

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Whisk
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter Growth

open scoped Whisk

set_option synthInstance.maxSize 2048 in
example {G : Scale} (hG : ⊥ < G)
    (I : Obj.{1}) [Testable I] (a : I → (fixed ℝ)) (b : I → G.R) (la : Legal a) (lb : Legal b)
    (h : ∀ i, (OAI.NumberTheory.RankCircuits.Growth.Grow 2 1 (a i)) → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 ((b i).val) 0)) :
    ∀ᶠ q in Swell, ∀ i, (OAI.NumberTheory.RankCircuits.Growth.Grow q 1 (a i)) → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE q ((b i).val) 0) := by
  apply Whisk.overspill (p := fun q => ∀ i, Grow q 1 (a i) →
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE q ((b i).val) 0) _ h
  rw [Whisk.Test.mk_all]
  apply (Whisk.Test.legal_all.app (legal_auto I)).app (legal_auto (inferInstance : Testable I)) |>.app
  simp only [Whisk.Test.mk_imp,Whisk.Test.mk_ngrow,Whisk.Test.mk_much,Whisk.Test.mk_le]
  apply legal_fun
  intro P x l
  exact (Whisk.Test.legal_either.map (((Whisk.Test.legal_much.map (la.map l)).app
    (legal_auto (1 : Hy ℝ)).plot))).app
    ((Whisk.Test.legal_le.map ((Whisk.legal_res hG).map (lb.map l))).app
      (Whisk.legal_flake.app (legal_auto (0 : Hy ℝ))).plot)


end OAI.NumberTheory.RankCircuits.NSA
end
end
