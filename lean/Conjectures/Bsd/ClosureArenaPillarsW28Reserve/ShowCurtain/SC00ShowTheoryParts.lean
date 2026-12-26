import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field


/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/RankCircuits/DeskTheory/Band.lean,
   OAI/NumberTheory/RankCircuits/Square/Stamp.lean,
   OAI/NumberTheory/ShaFiniteness/Menu.lean, and
   OAI/NumberTheory/ShaFiniteness/Initial/Tiles.lean. -/

noncomputable section

namespace Conjectures.Bsd.ShowTheoryParts

/-- Positive frequency interval `(a, b)`. -/
structure Band where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

namespace Band

variable (I : Band)

theorem pos' : 0 < I.b := I.pos.trans I.lt

/-- Log-length `log (b / a)`. -/
def ell : ℝ := Real.log (I.b / I.a)

/-- Inverse-frequency width `a⁻¹ - b⁻¹`. -/
def mu : ℝ := I.a⁻¹ - I.b⁻¹

theorem ell_pos : 0 < I.ell :=
  Real.log_pos (by rw [one_lt_div I.pos]; exact I.lt)

theorem mu_pos : 0 < I.mu :=
  sub_pos.mpr ((inv_lt_inv₀ I.pos' I.pos).mpr I.lt)

end Band

/-- Slot stamp with positive thickness and `b ≤ 2 * a`. -/
structure Stamp extends Band where
  t : ℝ
  t_pos : 0 < t
  b_le : b ≤ 2 * a

namespace Stamp

variable (s : Stamp)

/-- Disjoint (up to boundary). Verbatim from `Initial/Tiles.lean`. -/
def Apart (s t : Stamp) : Prop := s.b ≤ t.a ∨ t.b ≤ s.a

/-- Slots partition `[a, b]` with common thickness `t`.
Prevents the empty-list refutation (`l := []` requires `a = b`). -/
def Tiles (t a b : ℝ) : List Stamp → Prop
  | [] => a = b
  | s :: l => s.t = t ∧ s.a = a ∧ Tiles t s.b b l

/-- Critical width `t * ell`. -/
def width : ℝ := s.t * s.ell

/-- Horizontal power rate `t * (a⁻¹ - b⁻¹)`. -/
def nu : ℝ := s.t * (s.a⁻¹ - s.b⁻¹)

/-- Average inverse frequency `nu / width`. -/
def rate : ℝ := s.nu / s.width

theorem width_pos : 0 < s.width := mul_pos s.t_pos s.ell_pos
theorem nu_pos : 0 < s.nu := mul_pos s.t_pos s.mu_pos
theorem rate_pos : 0 < s.rate := div_pos s.nu_pos s.width_pos

theorem rate_mul : s.rate * s.width = s.nu := div_mul_cancel₀ _ s.width_pos.ne'

theorem rate_eq : s.rate = s.mu / s.ell :=
  mul_div_mul_left _ _ s.t_pos.ne'

theorem inv_b_le_rate : s.b⁻¹ ≤ s.rate := by
  rw [s.rate_eq, le_div_iff₀ s.ell_pos]
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos))
    (inv_pos.mpr s.pos').le).trans_eq
  unfold Band.mu
  field_simp [s.pos.ne', s.pos'.ne']

theorem rate_le_inv_a : s.rate ≤ s.a⁻¹ := by
  rw [s.rate_eq, div_le_iff₀ s.ell_pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos s.pos' s.pos)) (inv_pos.mpr s.pos).le)
  apply le_of_eq
  unfold Band.mu
  field_simp [s.pos.ne', s.pos'.ne']

/-- Restrict thickness keeping the band fixed. -/
def Thin (v : Stamp) : Prop := s.toBand = v.toBand ∧ s.t ≤ v.t

theorem Thin.refl : s.Thin s := ⟨rfl, le_rfl⟩

theorem Thin.trans {s v r : Stamp} (h : s.Thin v) (k : v.Thin r) : s.Thin r :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem Thin.width_le {s v : Stamp} (h : s.Thin v) : s.width ≤ v.width := by
  rw [width, width, h.1]
  exact mul_le_mul_of_nonneg_right h.2 v.ell_pos.le

theorem Thin.rate {s v : Stamp} (h : s.Thin v) : s.rate = v.rate := by
  rw [rate_eq, rate_eq, h.1]

/-- Reserved slots used to define the register. -/
def long (n : ℕ) : Stamp := {
  a := 1,
  b := Real.exp (1 / 4),
  pos := one_pos,
  lt := Real.one_lt_exp_iff.mpr (by norm_num),
  t := 4 * (n + 1),
  t_pos := by positivity,
  b_le := by
    rw [mul_one, ← Real.le_log_iff_exp_le (by norm_num)]
    exact le_trans (by norm_num : (1 : ℝ) / 4 ≤ 1 - 2⁻¹)
      (Real.one_sub_inv_le_log_of_pos (by norm_num)) }

theorem long_ell (n : ℕ) : (long n).ell = 1 / 4 := by
  simp [Band.ell, long]

@[simp] theorem long_width (n : ℕ) : (long n).width = n + 1 := by
  rw [width, long_ell]
  simp only [long]
  ring

end Stamp

/-- Menu of slots containing all reserved slots. -/
structure Menu where
  carrier : Set Stamp
  reserved (n : ℕ) : Stamp.long n ∈ carrier

namespace Menu

instance : SetLike Menu Stamp where
  coe := Menu.carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

@[simp] theorem long_mem (M : Menu) (n : ℕ) : Stamp.long n ∈ M := M.reserved n

instance : PartialOrder Menu := .ofSetLike Menu

instance : OrderTop Menu where
  top := ⟨Set.univ, fun _ => trivial⟩
  le_top _ _ _ := trivial

@[simp] theorem mem_top (s : Stamp) : s ∈ (⊤ : Menu) := trivial

def generated (S : Set Stamp) : Menu :=
  ⟨S ∪ Set.range Stamp.long, fun n => Or.inr ⟨n, rfl⟩⟩

theorem subset_generated (S : Set Stamp) : S ⊆ generated S := fun _ h => Or.inl h

theorem countable_generated {S : Set Stamp} (h : S.Countable) :
    (generated S : Set Stamp).Countable :=
  h.union (Set.countable_range Stamp.long)

end Menu

end Conjectures.Bsd.ShowTheoryParts
end


/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/ShaFiniteness/Initial/Fuse/Difference.lean. -/

noncomputable section

namespace Conjectures.Bsd.ShowTheoryParts

private theorem two_logs {p q : Nat.Primes} (hne : p.val < q.val)
    (H : AddSubgroup ℝ) (hp : Real.log p.val ∈ H) (hq : Real.log q.val ∈ H) :
    Dense (H : Set ℝ) := by
  rcases H.dense_or_isCyclic with h | ⟨r, hr⟩
  · exact h
  have hp1 : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  have hq1 : (1 : ℝ) < q.val := by exact_mod_cast q.prop.one_lt
  obtain ⟨kp, hkp⟩ := hr ⟨Real.log p.val, hp⟩
  obtain ⟨kq, hkq⟩ := hr ⟨Real.log q.val, hq⟩
  have hpeq : Real.log p.val = (kp.natAbs : ℝ) * |r.val| := by
    have hval : kp • r.val = Real.log p.val := congrArg Subtype.val hkp
    rw [← abs_of_pos (Real.log_pos hp1), ← hval, zsmul_eq_mul, abs_mul]
    simp
  have hqeq : Real.log q.val = (kq.natAbs : ℝ) * |r.val| := by
    have hval : kq • r.val = Real.log q.val := congrArg Subtype.val hkq
    rw [← abs_of_pos (Real.log_pos hq1), ← hval, zsmul_eq_mul, abs_mul]
    simp
  have hm : 0 < kp.natAbs := by
    exact_mod_cast pos_of_mul_pos_left (hpeq ▸ Real.log_pos hp1) (abs_nonneg r.val)
  set a : ℕ := p.val
  set b : ℕ := q.val
  have ha1 : (1 : ℝ) < (a : ℝ) := hp1
  have hb1 : (1 : ℝ) < (b : ℝ) := hq1
  have e : (a : ℝ) ^ kq.natAbs = (b : ℝ) ^ kp.natAbs := by
    have hlog_eq : Real.log ((a : ℝ) ^ kq.natAbs) = Real.log ((b : ℝ) ^ kp.natAbs) := by
      rw [Real.log_pow, Real.log_pow, hpeq, hqeq]
      ring
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos (zero_lt_one.trans ha1) _))
      (Set.mem_Ioi.mpr (pow_pos (zero_lt_one.trans hb1) _)) hlog_eq
  have E : a ^ kq.natAbs = b ^ kp.natAbs := by exact_mod_cast e
  have h : b ∣ a ^ kq.natAbs := E.symm ▸ dvd_pow_self _ hm.ne'
  exact (hne.not_ge (Nat.le_of_dvd p.prop.pos (q.prop.dvd_of_dvd_pow h))).elim

theorem dense_differences (P : ℝ → Prop) (nn : ∀ {x}, P x → 0 ≤ x)
    (sub : ∀ {x y}, P x → P y → y ≤ x → P (x-y))
    (logs : ∀ n : ℕ, ∃ p : Nat.Primes, n < p.val ∧ P (Real.log p.val))
    {x : ℝ} (hx : 0 ≤ x) :
    x ∈ closure {z | x ≤ z ∧ P z} := by
  obtain ⟨p, -, hp⟩ := logs 0
  obtain ⟨q, hne, hq⟩ := logs p.val
  have zero : P 0 := by simpa using sub hp hp le_rfl
  have addP {y z} (hy : P y) (hz : P z) : P (y+z) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (y+z))
    obtain ⟨r, hg, hr⟩ := logs n
    have h : y+z < Real.log r.val := Real.lt_log_iff_exp_lt (by exact_mod_cast r.prop.pos) |>.mpr
      (hn.trans (by exact_mod_cast hg))
    have k := sub (sub hr hy (by linarith [nn hz])) hz (by linarith)
    have e := sub hr k (by linarith [nn hy, nn hz])
    rwa [sub_sub, sub_sub_cancel] at e
  let H : AddSubgroup ℝ := {
    carrier := {z | ∃ a b, P a ∧ P b ∧ z = a - b},
    zero_mem' := ⟨0, 0, zero, zero, (sub_self _).symm⟩,
    neg_mem' := by
      rintro _ ⟨a, b, ha, hb, rfl⟩
      exact ⟨b, a, hb, ha, neg_sub ..⟩, add_mem' := by
      rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
      exact ⟨a+c, b+d, addP ha hc, addP hb hd, by ring⟩ }
  have dense := two_logs hne H ⟨_, _, hp, zero, (sub_zero _).symm⟩ ⟨_, _, hq, zero, (sub_zero _).symm⟩
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨z, hz, h₁, h₂⟩ := dense.exists_between (show x < x+ε by linarith)
  refine ⟨z, ⟨h₁.le, ?_⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := hz
  exact sub ha hb (by linarith)

end Conjectures.Bsd.ShowTheoryParts
end


/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/ShaFiniteness/Initial/Fuse/Period.lean. -/

noncomputable section

namespace Conjectures.Bsd.ShowTheoryParts.Menu

variable {M : Menu} {t x y z : ℝ} {l l' : List M}

/-- Tiles covering a log-frequency interval. -/
def Path (t x y : ℝ) (l : List M) : Prop :=
  Stamp.Tiles t (Real.exp x) (Real.exp y) (l.map Subtype.val)

theorem path_nil : Path t x y ([] : List M) ↔ x = y := Real.exp_eq_exp

theorem path_cons {s : M} :
    Path t x y (s :: l) ↔ s.val.t = t ∧ s.val.a = Real.exp x ∧
      Path t (x + s.val.ell) y l := by
  rw [Path, List.map_cons, Stamp.Tiles, Path]
  refine and_congr_right (fun _ => and_congr_right (fun ha => ?_))
  rw [Real.exp_add, Band.ell, Real.exp_log (div_pos s.val.pos' s.val.pos),
    ← ha, mul_div_cancel₀ _ s.val.pos.ne']

theorem Path.append (h : Path t x y l) (k : Path t y z l') :
    Path t x z (l ++ l') := by
  induction l generalizing x with
  | nil =>
    rw [List.nil_append, path_nil.mp h]
    exact k
  | cons s l ih =>
    obtain ⟨ht, ha, hl⟩ := path_cons.mp h
    exact path_cons.mpr ⟨ht, ha, ih hl⟩

theorem Path.width (h : Path t x y l) :
    (l.map (fun s => s.val.width)).sum = t * (y - x) := by
  induction l generalizing x with
  | nil => simp [path_nil.mp h]
  | cons s l ih =>
    obtain ⟨ht, -, hl⟩ := path_cons.mp h
    rw [List.map_cons, List.sum_cons, ih hl, Stamp.width, ht]
    ring

private theorem short (all : ∀ s, s ∈ M) (ht : 0 < t)
    (h : x < y) (he : y ≤ x + Real.log 2) :
    ∃ l : List M, Path t x y l := by
  let s : Stamp := {
    a := Real.exp x,
    b := Real.exp y,
    pos := Real.exp_pos _,
    lt := Real.exp_lt_exp.mpr h,
    t := t,
    t_pos := ht,
    b_le := by
      simpa [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm] using
        Real.exp_le_exp.mpr he }
  exact ⟨[⟨s, all s⟩], by rw [Path, List.map_cons, Stamp.Tiles]; exact ⟨rfl, rfl, rfl⟩⟩

theorem exists_path (all : ∀ s, s ∈ M) (ht : 0 < t) (h : x ≤ y) :
    ∃ l : List M, Path t x y l := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / Real.log 2)
  rw [div_lt_iff₀ pos] at hn
  induction n generalizing x with
  | zero => push_cast at hn; linarith
  | succ n ih =>
    push_cast at hn
    rcases h.eq_or_lt with he | he
    · exact ⟨[], path_nil.mpr he⟩
    by_cases k : y ≤ x + Real.log 2
    · exact short all ht he k
    obtain ⟨l, hl⟩ := short all ht (show x < x + Real.log 2 by linarith) le_rfl
    obtain ⟨q, hq⟩ := ih (le_of_not_ge k) (by linarith)
    exact ⟨_, hl.append hq⟩

/-- Exact length for the box law at thickness `t`. -/
def Exact (t : ℝ) (f : M → ℝ) (r z : ℝ) : Prop :=
  ∀ (x : ℝ) (l : List M), Path t x (x + z) l → (l.map f).sum = t * z * r

private theorem exact_sub (all : ∀ s, s ∈ M) (ht : 0 < t)
    {f : M → ℝ} {r : ℝ} (hy : Exact t f r y) (hz : Exact t f r z) (hz0 : 0 ≤ z) :
    Exact t f r (y - z) := by
  intro x l hl
  obtain ⟨q, hq⟩ := exists_path all ht (show x + (y - z) ≤ x + (y - z) + z by linarith)
  have k := hl.append hq
  rw [show x + (y - z) + z = x + y by ring] at k
  have e := hy _ _ k
  rw [List.map_append, List.sum_append, hz _ _ hq] at e
  linarith

/-- Two-prime rigidity with variable tile widths. -/
theorem lock (all : ∀ s, s ∈ M) (s : M)
    (f : M → ℝ) (nn : ∀ s, 0 ≤ f s) (bd : ∀ s, f s ≤ s.val.width)
    (r : ℝ) (logs : ∀ n : ℕ, ∃ p : Nat.Primes, n < p.val ∧
      Exact s.val.t f r (Real.log p.val)) :
    f s = s.val.width * r := by
  let t := s.val.t
  have ht : 0 < t := s.val.t_pos
  let P := fun z => 0 ≤ z ∧ Exact t f r z
  have d : s.val.ell ∈ closure {z | s.val.ell ≤ z ∧ P z} := by
    refine dense_differences P (fun h => h.1)
      (fun h k e => ⟨sub_nonneg.mpr e, exact_sub all ht h.2 k.2 k.1⟩) ?_ s.val.ell_pos.le
    intro n
    obtain ⟨p, hp, e⟩ := logs n
    exact ⟨p, hp, Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le), e⟩
  let G := {z | f s ≤ t * z * r} ∩ {z | t * z * r ≤ f s + t * (z - s.val.ell)}
  have c : IsClosed G := (isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop))
  suffices e : {z | s.val.ell ≤ z ∧ P z} ⊆ G by
    obtain ⟨h1, h2⟩ := closure_minimal e c d
    exact le_antisymm h1 (by simpa [Stamp.width, t] using h2)
  rintro z ⟨hz, -, he⟩
  let x := Real.log s.val.a
  obtain ⟨l, h⟩ := exists_path all ht (add_le_add_right hz x)
  have w := he x (s :: l)
    (path_cons.mpr ⟨rfl, (Real.exp_log s.val.pos).symm, h⟩)
  rw [List.map_cons, List.sum_cons] at w
  constructor
  · change f s ≤ t * z * r
    rw [← w]
    exact le_add_of_nonneg_right (List.sum_nonneg (by
      intro y hy; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; exact nn _))
  · change t * z * r ≤ f s + t * (z - s.val.ell)
    rw [← w, ← add_sub_add_left_eq_sub z s.val.ell x, ← h.width]
    exact add_le_add le_rfl (List.sum_le_sum (fun i _ => bd i))

end Conjectures.Bsd.ShowTheoryParts.Menu
end


/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/RankCircuits/Analytic/PNT.lean.
   Includes pnt_basic_of_effective bridging ShaAvInitP269PntEffective to PNT.Basic. -/

noncomputable section

namespace Conjectures.Bsd.ShowTheoryParts.PNT

open Filter Real
open scoped Topology

/-- Logarithm of a prime. -/
def logp (p : Nat.Primes) : ℝ := log p.val

/-- Cumulative log-prime sum. -/
def W (x : ℝ) : ℝ := ∑' p : Nat.Primes, if logp p ≤ x then logp p else 0

/-- Qualitative PNT. -/
def Basic : Prop := (fun x => W x - exp x) =o[atTop] exp

/-- Effective PNT (matches ShaAvInitP269PntEffective verbatim). -/
def Effective : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |W x - exp x| ≤ C * exp (x / 2) * (1 + x) ^ 2

/-- Five-line corollary: unconditional PNT.Basic from PNT.Effective (e.g. ShaAvInitP269PntEffective). -/
theorem basic_of_effective (h : Effective) : Basic := by
  obtain ⟨C, hC, hbound⟩ := h
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  have hlim : Tendsto (fun x : ℝ => C * (1 + x) ^ 2 * exp (-(x / 2))) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun x : ℝ => (1 + x) ^ 2 * exp (-(x / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u ^ 2 * exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have h2 : Tendsto (fun x : ℝ => (1 + x) / 2) atTop atTop :=
        (tendsto_atTop_add_const_left _ 1 tendsto_id).atTop_div_const (by norm_num)
      have h3 := (h1.comp h2).const_mul (4 * Real.exp (1 / 2))
      rw [mul_zero] at h3
      refine h3.congr fun x => ?_
      change 4 * exp (1 / 2) * (((1 + x) / 2) ^ 2 * exp (-((1 + x) / 2))) = (1 + x) ^ 2 * exp (-(x / 2))
      have heq : exp (1 / 2) * exp (-((1 + x) / 2)) = exp (-(x / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (1 + x) ^ 2 * heq
    simpa only [mul_assoc, mul_zero] using hpoly.const_mul C
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds hε)] with x hx hsmall
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos x)]
  calc |W x - exp x|
      ≤ C * exp (x / 2) * (1 + x) ^ 2 := hbound x hx
    _ = C * (1 + x) ^ 2 * exp (-(x / 2)) * exp x := by
        have heq : exp (-(x / 2)) * exp x = exp (x / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination C * (1 + x) ^ 2 * heq.symm
    _ ≤ ε * exp x := mul_le_mul_of_nonneg_right hsmall.le (exp_pos x).le

theorem logp_pos (p : Nat.Primes) : 0 < logp p :=
  log_pos (by exact_mod_cast p.property.one_lt)

theorem finite_logp_le (x : ℝ) : {p : Nat.Primes | logp p ≤ x}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp x)
  apply Set.Finite.of_injOn _ Subtype.val_injective.injOn (Set.finite_Iio n)
  intro p (hp : logp p ≤ x)
  change p.val < n
  change log (p.val : ℝ) ≤ x at hp
  rw [log_le_iff_le_exp (by exact_mod_cast p.property.pos)] at hp
  exact_mod_cast hp.trans_lt hn

/-- Primes up to log-position x. -/
def primesLE (x : ℝ) : Finset Nat.Primes := (finite_logp_le x).toFinset

@[simp] theorem mem_primesLE {x : ℝ} {p : Nat.Primes} : p ∈ primesLE x ↔ logp p ≤ x :=
  Set.Finite.mem_toFinset _

theorem W_eq_sum (x : ℝ) : W x = ∑ p ∈ primesLE x, logp p := by
  rw [W, tsum_eq_sum (s := primesLE x)]
  · exact Finset.sum_congr rfl fun p hp => ite_eq_left (mem_primesLE.mp hp)
  · exact fun p hp => ite_eq_right (mt mem_primesLE.mpr hp)

/-- Primes in a half-open log-interval (x,y]. -/
def primesOC (x y : ℝ) : Finset Nat.Primes := primesLE y \ primesLE x

@[simp] theorem mem_primesOC {x y : ℝ} {p : Nat.Primes} :
    p ∈ primesOC x y ↔ x < logp p ∧ logp p ≤ y := by
  simp [primesOC, and_comm]

theorem sum_primesOC {x y : ℝ} (h : x ≤ y) :
    ∑ p ∈ primesOC x y, logp p = W y - W x := by
  rw [primesOC, Finset.sum_sdiff_eq_sub]
  · rw [W_eq_sum, W_eq_sum]
  · exact fun p hp => mem_primesLE.mpr ((mem_primesLE.mp hp).trans h)

theorem W_mono : Monotone W := by
  intro x y h
  rw [← sub_nonneg, ← sum_primesOC h]
  exact Finset.sum_nonneg fun p _ => (logp_pos p).le

theorem W_nonneg (x : ℝ) : 0 ≤ W x := by
  rw [W_eq_sum]
  exact Finset.sum_nonneg fun p _ => (logp_pos p).le

theorem Basic.tendsto_W (h : Basic) :
    Tendsto (fun t => W t / exp t) atTop (𝓝 1) := by
  unfold Basic at h
  simpa only [sub_div, div_self (exp_pos _).ne', sub_add_cancel, zero_add] using
    h.tendsto_div_nhds_zero.add_const 1

theorem Basic.tendsto_add_W (h : Basic) (x : ℝ) :
    Tendsto (fun t => W (t + x) / exp t) atTop (𝓝 (exp x)) := by
  rw [← one_mul (exp x)]
  refine Tendsto.congr' ?_
    ((h.tendsto_W.comp (tendsto_atTop_add_const_right _ x tendsto_id)).mul_const _)
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp, id, exp_add]
  field_simp

theorem Basic.tendsto_add_sum (h : Basic) {x y : ℝ} (hxy : x ≤ y) :
    Tendsto (fun t => (∑ p ∈ primesOC (t + x) (t + y), logp p) / exp t) atTop (𝓝 (exp y - exp x)) := by
  simp_rw [fun t : ℝ => sum_primesOC (add_le_add_right hxy t), sub_div]
  exact (h.tendsto_add_W y).sub (h.tendsto_add_W x)

theorem Basic.prime (h : Basic) {x y : ℝ} (hxy : x < y) :
    ∀ᶠ t in atTop, ∃ p : Nat.Primes, t + x < logp p ∧ logp p < t + y := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_between hxy
  filter_upwards [(h.tendsto_add_sum hz₁.le).eventually
    (lt_mem_nhds (sub_pos.mpr (exp_lt_exp.mpr hz₁)))] with t ht
  obtain ⟨p, hp⟩ : (primesOC (t + x) (t + z)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    simp [hn] at ht
  rw [mem_primesOC] at hp
  exact ⟨p, hp.1, hp.2.trans_lt (add_lt_add_right hz₂ _)⟩

end Conjectures.Bsd.ShowTheoryParts.PNT
end


/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/RankCircuits/DeskTheory/InverseSum.lean. -/

noncomputable section

namespace Conjectures.Bsd.ShowTheoryParts.Reciprocal

open Real Filter PNT
open scoped Topology

def window (x y t : ℝ) := ∑ p ∈ primesOC (t + x) (t + y), logp p / p.val

variable {x y z : ℝ}

lemma window_add (xy : x ≤ y) (yz : y ≤ z) (t : ℝ) :
    window x z t = window x y t + window y z t := by
  have join : primesOC (t + x) (t + z) =
      primesOC (t + x) (t + y) ∪ primesOC (t + y) (t + z) := by
    ext p
    simp only [Finset.mem_union, mem_primesOC]
    constructor
    · intro h
      rcases le_or_gt (logp p) (t + y) with le | gt
      · exact .inl ⟨h.1, le⟩
      · exact .inr ⟨gt, h.2⟩
    · rintro (h | h) <;> constructor <;> linarith
  unfold window
  rw [join, Finset.sum_union (Finset.disjoint_left.mpr ?_)]
  exact fun _ a b => (mem_primesOC.mp a).2.not_gt (mem_primesOC.mp b).1

lemma window_empty (yx : y ≤ x) (t : ℝ) : window x y t = 0 :=
  Finset.sum_eq_zero fun _ h => by rw [mem_primesOC] at h; linarith

/-- Eventual relative estimate on short windows. -/
def Bandwidth (C x y : ℝ) :=
  ∀ᶠ t in atTop, (y - x) / C ≤ window x y t ∧ window x y t ≤ (y - x) * C

lemma short (pnt : Basic) (xy : x < y) {C : ℝ} (h : exp (y - x) < C) :
    Bandwidth C x y := by
  have u := exp_pos x
  have v := exp_pos y
  have d := sub_pos.mpr xy
  have cp := (exp_pos _).trans h
  have e : (y - x) * exp x ≤ exp y - exp x := by
    have q := add_one_le_exp (y - x)
    rw [exp_sub, le_div_iff₀ u] at q
    linarith
  have e' : exp y - exp x ≤ (y - x) * exp y := by
    have q := add_one_le_exp (x - y)
    rw [exp_sub, le_div_iff₀ v] at q
    linarith
  rw [exp_sub, div_lt_iff₀ u] at h
  have low : (y - x) / C < (exp y - exp x) / exp y :=
    (div_lt_div_iff₀ cp v).mpr ((mul_lt_mul_of_pos_left h d).trans_le
      (by linarith [mul_le_mul_of_nonneg_right e cp.le]))
  have high : (exp y - exp x) / exp x < (y - x) * C :=
    (div_lt_iff₀ u).mpr (e'.trans_lt (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left h d))
  have lim := pnt.tendsto_add_sum xy.le
  filter_upwards [(lim.div_const _).eventually (le_mem_nhds low),
    (lim.div_const _).eventually (ge_mem_nhds high)] with t lo hi
  refine ⟨lo.trans ?_, le_trans ?_ hi⟩
  · rw [← div_mul_eq_div_div, ← exp_add, Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have pos : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    exact div_le_div_of_nonneg_left (logp_pos p).le pos
      ((log_le_iff_le_exp pos).mp (mem_primesOC.mp hp).2)
  · rw [← div_mul_eq_div_div, ← exp_add, Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have pos : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    exact div_le_div_of_nonneg_left (logp_pos p).le (exp_pos _)
      ((le_log_iff_exp_le pos).mp (mem_primesOC.mp hp).1.le)

lemma full (pnt : Basic) (xy : x < y) {C : ℝ} (h : 1 < C) : Bandwidth C x y := by
  obtain ⟨δ, d, e⟩ := exists_between (log_pos h)
  rw [lt_log_iff_exp_lt (zero_lt_one.trans h)] at e
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / δ)
  rw [div_lt_iff₀ d] at hn
  induction n generalizing x with
  | zero => simp only [Nat.cast_zero, zero_mul] at hn; linarith
  | succ n ih =>
    rcases le_or_gt (y - x) δ with le | gt
    · exact short pnt xy ((exp_le_exp.mpr le).trans_lt e)
    have gt' : x + δ < y := by linarith
    have mid := lt_add_of_pos_right x d
    filter_upwards [short pnt mid (by simpa using e : exp ((x + δ) - x) < C),
      ih gt' (by push_cast at hn; linarith)] with t l r
    rw [window_add mid.le gt'.le,
      show y - x = ((x + δ) - x) + (y - (x + δ)) by ring, add_div, add_mul]
    exact ⟨add_le_add l.1 r.1, add_le_add l.2 r.2⟩

theorem tendsto_window (pnt : Basic) (x y : ℝ) :
    Tendsto (window x y) atTop (𝓝 (max 0 (y - x))) := by
  rcases le_or_gt y x with le | gt
  · rw [max_eq_left (sub_nonpos.mpr le), show window x y = fun _ => 0 from funext (window_empty le)]
    exact tendsto_const_nhds
  rw [max_eq_right (sub_nonneg.mpr gt.le)]
  have lim : Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_id'.mpr nhdsWithin_le_nhds
  apply tendsto_order.2
  constructor
  · intro b hb
    have l := (tendsto_const_nhds (x := y - x)).div lim one_ne_zero
    rw [div_one] at l
    obtain ⟨C, h, lt⟩ := (eventually_mem_nhdsWithin.and (l.eventually (lt_mem_nhds hb))).exists
    exact (full pnt gt h).mono fun _ a => lt.trans_le a.1
  · intro b hb
    have l := lim.const_mul (y - x)
    rw [mul_one] at l
    obtain ⟨C, h, lt⟩ := (eventually_mem_nhdsWithin.and (l.eventually (gt_mem_nhds hb))).exists
    exact (full pnt gt h).mono fun _ a => a.2.trans_lt lt

end Conjectures.Bsd.ShowTheoryParts.Reciprocal
end


/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/ShaFiniteness/Initial/Area/Needle.lean. -/

noncomputable section

namespace Conjectures.Bsd.ShowTheoryParts.Area

open Filter Topology Real

def delta (n : ℕ) : ℝ := (n + 2 : ℝ)⁻¹

lemma delta_pos (n) : 0 < delta n := by unfold delta; positivity

lemma exp_delta_le (n) : exp (delta n) ≤ 2 := by
  rw [← le_log_iff_exp_le (by norm_num)]
  apply le_trans _ (one_sub_inv_le_log_of_pos (by norm_num))
  unfold delta
  have : (2 : ℝ) ≤ n + 2 := by simp
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)

lemma delta_lim : Tendsto delta atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

def label (W : ℝ) (n : ℕ) (h : ℝ) : Stamp := {
  a := exp (-h),
  b := exp (delta n + -h),
  pos := exp_pos _,
  lt := exp_lt_exp.mpr (lt_add_of_pos_left _ (delta_pos n)),
  b_le := by rw [exp_add]; gcongr; exact exp_delta_le n,
  t := max W 1 * delta n ^ 2,
  t_pos := mul_pos (lt_max_of_lt_right zero_lt_one) (pow_pos (delta_pos n) _) }

lemma ell_label (W n h) : (label W n h).ell = delta n := by
  simp [Band.ell, label, ← exp_sub]

lemma width_label (W n h) : (label W n h).width = max W 1 * delta n ^ 3 := by
  rw [Stamp.width, ell_label]
  simp only [label]; ring

structure Fleet (M : Menu) (W : ℝ) where
  n : ℕ
  tag : Fin n → M
  apart : Pairwise (fun i j => (tag i).val.Apart (tag j).val)
  width : ∑ i, (tag i).val.width = W

variable {M : Menu} (hall : ∀ s, s ∈ M) (W : ℝ)

def needle : Filter M :=
  atTop.bind fun n => atTop.map fun h => ⟨label W n h, hall _⟩

theorem needle_lim {f : M → ℝ} {g : ℕ → ℝ} {x : ℝ} (h : Tendsto g atTop (𝓝 x))
    (k : ∀ n, Tendsto (fun y => f ⟨label W n y, hall _⟩) atTop (𝓝 (g n))) :
    Tendsto f (needle hall W) (𝓝 x) := by
  intro s hs
  change ∀ᶠ n in atTop, ∀ᶠ y in atTop, f ⟨label W n y, hall _⟩ ∈ s
  filter_upwards [h.eventually (eventually_eventually_nhds.mpr hs)] with n hn
  exact (k n).eventually hn

lemma needle_width : Tendsto (fun s : M => s.val.width) (needle hall W) (𝓝 0) := by
  have h := (delta_lim.pow 3).const_mul (max W 1)
  rw [zero_pow (by decide), mul_zero] at h
  exact needle_lim hall W h (fun n => by simp_rw [width_label]; exact tendsto_const_nhds)

lemma needle_t : Tendsto (fun s : M => s.val.t) (needle hall W) (𝓝 0) := by
  have h := (delta_lim.pow 2).const_mul (max W 1)
  rw [zero_pow (by decide), mul_zero] at h
  exact needle_lim hall W h (fun _ => tendsto_const_nhds)

lemma needle_a : Tendsto (fun s : M => s.val.a) (needle hall W) (𝓝 0) :=
  needle_lim hall W tendsto_const_nhds (fun _ => tendsto_exp_neg_atTop_nhds_zero)

lemma needle_ratio : Tendsto (fun s : M => s.val.a / s.val.b) (needle hall W) (𝓝 1) := by
  have h := delta_lim.neg.rexp
  rw [neg_zero, exp_zero] at h
  refine needle_lim hall W h (fun n => ?_)
  simp only [label, ← exp_sub, show ∀ y, -y - (delta n + -y) = -delta n by intro y; ring]
  exact tendsto_const_nhds

lemma needle_scaled :
    Tendsto (fun s : M => s.val.a / s.val.width) (needle hall W) (𝓝 0) := by
  refine needle_lim hall W tendsto_const_nhds (fun n => ?_)
  simp_rw [width_label]
  simpa [label] using tendsto_exp_neg_atTop_nhds_zero.div_const (max W 1 * delta n ^ 3)

lemma needle_t_sq :
    Tendsto (fun s : M => s.val.t ^ 2 / s.val.width) (needle hall W) (𝓝 0) := by
  have h := delta_lim.const_mul (max W 1)
  rw [mul_zero] at h
  refine needle_lim hall W h (fun n => ?_)
  simp_rw [width_label]
  have hm : 0 < max W 1 := lt_max_of_lt_right zero_lt_one
  have k : (max W 1 * delta n ^ 2) ^ 2 / (max W 1 * delta n ^ 3) = max W 1 * delta n := by
    have := delta_pos n
    field_simp
  simp only [label, k]
  exact tendsto_const_nhds

theorem exists_fleet (hw : 1 ≤ W) {P : M → Prop} (h : ∀ᶠ s in needle hall W, P s) :
    ∃ F : Fleet M W, ∀ i, P (F.tag i) := by
  change ∀ᶠ n in atTop, ∀ᶠ h in atTop, P ⟨label W n h, hall _⟩ at h
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨x, hx⟩ := eventually_atTop.mp hn
  let g (i : Fin ((n + 2) ^ 3)) : M := ⟨label W n (x + i.val * delta n), hall _⟩
  have sep {i j} (hij : i < j) : (g j).val.b ≤ (g i).val.a := by
    have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    simp only [g, label, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h (delta_pos n).le]
  refine ⟨⟨_, g, ?_, ?_⟩, fun i => hx _ (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (delta_pos n).le))⟩
  · intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun h => Or.inr (sep h)) (fun h => Or.inl (sep h))
  · simp only [g, width_label, max_eq_left hw, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, delta]
    push_cast
    field_simp

end Conjectures.Bsd.ShowTheoryParts.Area
end


/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/ShaFiniteness/Initial/Area/Coupon.lean. -/

noncomputable section

namespace Conjectures.Bsd.ShowTheoryParts.Area

open Filter Topology Real PNT

variable (τ : Stamp)

/-- Primes for which the low slot band scaled up by `q` lies in the test slot band. -/
def catches (s : Stamp) : Finset Nat.Primes :=
  primesOC (-log s.a + log τ.a) (-log s.a + (log τ.b - s.ell))

lemma caught {s q} (h : q ∈ catches τ s) :
    τ.a ≤ q.val * s.a ∧ q.val * s.b ≤ τ.b := by
  obtain ⟨lo, hi⟩ := mem_primesOC.mp h
  unfold logp at lo hi
  rw [Band.ell, log_div s.pos'.ne' s.pos.ne'] at hi
  have qp : 0 < (q.val : ℝ) := by exact_mod_cast q.prop.pos
  rw [← log_le_log_iff τ.pos (mul_pos qp s.pos),
      ← log_le_log_iff (mul_pos qp s.pos') τ.pos',
      log_mul qp.ne' s.pos.ne', log_mul qp.ne' s.pos'.ne']
  constructor <;> linarith

def depth (s : Stamp) (q : Nat.Primes) : ℝ :=
  (τ.t - s.t) * log q.val / (q.val * s.b)

def coupon (s : Stamp) : ℝ :=
  ∑ q ∈ catches τ s, depth τ s q

lemma coupon_eq (s : Stamp) :
    s.a * coupon τ s = (s.a / s.b) * (τ.t - s.t) *
      Reciprocal.window (log τ.a) (log τ.b - s.ell) (-log s.a) := by
  rw [coupon, Reciprocal.window, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  unfold depth logp; rw [div_mul_eq_div_div]; ring

variable {M : Menu} (hall : ∀ s, s ∈ M) (W : ℝ)

lemma needle_escape (q : Nat.Primes) :
    ∀ᶠ s in needle hall W, q ∉ catches τ s.val := by
  have h := (needle_a hall W).const_mul (q.val : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds τ.pos)] with s hs using
    fun k => hs.not_ge (caught τ k).1

theorem needle_coupon (pnt : PNT.Basic) :
    Tendsto (fun s : M => s.val.a * coupon τ s.val) (needle hall W) (𝓝 τ.width) := by
  have hw : Tendsto
      (fun s : M => Reciprocal.window (log τ.a) (log τ.b - s.val.ell) (-log s.val.a))
      (needle hall W) (𝓝 τ.ell) := by
    have h := tendsto_const_nhds (x := (0 : ℝ)) |>.max
      ((delta_lim.const_sub (log τ.b)).sub_const (log τ.a))
    have e : log τ.b - 0 - log τ.a = τ.ell := by
      rw [Band.ell, log_div τ.pos'.ne' τ.pos.ne', sub_zero]
    rw [e, max_eq_right τ.ell_pos.le] at h
    refine needle_lim hall W h (fun n => ?_)
    simp_rw [ell_label]
    simpa only [label, log_exp, neg_neg] using
      Reciprocal.tendsto_window pnt (log τ.a) (log τ.b - delta n)
  simp_rw [coupon_eq]
  have h := ((needle_ratio hall W).mul ((needle_t hall W).const_sub τ.t)).mul hw
  rw [sub_zero, one_mul] at h
  exact h

end Conjectures.Bsd.ShowTheoryParts.Area
end


/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/ShaFiniteness/Initial/Area/Path.lean. -/

noncomputable section

namespace Conjectures.Bsd.ShowTheoryParts.Area

open Filter

/-- Finite-mesh advancement under tangent bounds. -/
theorem advance {P : ℝ → ℝ → Prop} {b g : ℝ → ℝ}
    (hclose : ∀ {t x}, (∀ ε > (0:ℝ), P t (x-ε)) → P t x)
    (hstep : ∀ {s x t y}, 0 ≤ s → P s x → s ≤ t → y ≤ x+(t-s)*g s → P t y)
    (hb : ∀ s t, 0 ≤ s → s ≤ t → b t ≤ b s + (t-s)*g t)
    {s x t} (hs : 0 ≤ s) (hp : P s x) (ht : s ≤ t) :
    P t (x+(b t - b s)) := by
  refine hclose fun ε hε => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((t-s)*(g t-g s)/ε))
  obtain ⟨hn,hd⟩ := max_lt_iff.mp hn
  let d := (t-s)/n
  have d₀ : 0 ≤ d := div_nonneg (sub_nonneg.mpr ht) hn.le
  have de : d*(g t-g s) < ε := by
    rwa [div_mul_eq_mul_div, div_lt_iff₀ hn, mul_comm ε,
      ← div_lt_iff₀ hε]
  let z (i : ℕ) := s+i*d
  have last : z n = t := by simp [z,d,mul_div_cancel₀ _ hn.ne']
  have chain (i) : P (z i) (x+(b (z i)-b s)-d*(g (z i)-g s)) := by
    induction i with
    | zero => simpa [z]
    | succ i ih =>
      have hz : 0 ≤ z i := add_nonneg hs (mul_nonneg (by positivity) d₀)
      have e : z (i+1)-z i = d := by simp only [z]; push_cast; ring
      have hi : z i ≤ z (i+1) := by linarith
      refine hstep hz ih hi ?_
      have k := hb _ _ hz hi
      rw [e] at k ⊢
      linarith
  have endp := chain n
  rw [last] at endp
  exact hstep (hs.trans ht) endp le_rfl (by linarith)

/-- Reachable values fill the lower graph of any profile with matching slopes and bounds. -/
theorem path_iff {P : ℝ → ℝ → Prop} {b g : ℝ → ℝ}
    (hclose : ∀ {t x}, (∀ ε > (0:ℝ), P t (x-ε)) → P t x)
    (hstart : P 0 (b 0))
    (hstep : ∀ {s x t y}, 0 ≤ s → P s x → s ≤ t → y ≤ x+(t-s)*g s → P t y)
    (hb : ∀ s t, 0 ≤ s → s ≤ t → b t ≤ b s + (t-s)*g t)
    (hfinal : ∀ᶠ t in atTop, ∀ x, P t x → x ≤ b t)
    {s x} (hs : 0 ≤ s) :
    P s x ↔ x ≤ b s := by
  constructor
  · intro hx
    obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop s).and hfinal).exists
    linarith [hu _ (advance hclose hstep hb hs hx ht)]
  · intro hx
    exact hstep hs (advance hclose hstep hb le_rfl hstart hs) le_rfl (by linarith)

end Conjectures.Bsd.ShowTheoryParts.Area
end
