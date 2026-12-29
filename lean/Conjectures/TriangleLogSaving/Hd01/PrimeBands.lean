import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Conjectures.TriangleLogSaving.Hd01.Signals
import Conjectures.TriangleLogSaving.Hd01.Admissible

-- SWPrimes
section
open Finset Filter

namespace HD01.SW

private theorem between {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (ht : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ y := by
  by_contra! h
  have eq : (Ioc 0 ⌊x⌋₊).filter Nat.Prime = (Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hp,hq⟩,hr⟩
      exact ⟨⟨hp, hq.trans (Nat.floor_mono hxy)⟩,hr⟩
    · rintro ⟨⟨hp,hq⟩,hr⟩
      refine ⟨⟨hp, (Nat.le_floor_iff hx).mpr ?_⟩, hr⟩
      by_contra! lt
      exact (h p hr lt).not_ge ((Nat.le_floor_iff (hx.trans hxy)).mp hq)
  rw [Chebyshev.theta, Chebyshev.theta, eq] at ht
  exact lt_irrefl _ ht

theorem prime_window (δ : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ x : ℝ, N ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧
      (p:ℝ) ≤ (1+δ)*x := by
  have hp : 0 < 1+δ := by linarith
  have hl : (1+δ/2)/(1+δ) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hu : 1 < 1+δ/2 := by linarith
  obtain ⟨r,hr⟩ := (Chebyshev.tendsto_theta_div_atTop.eventually
    ((eventually_gt_nhds hl).and (eventually_lt_nhds hu))).exists_forall_of_atTop
  obtain ⟨N,hN⟩ := exists_nat_gt (max r 0)
  refine ⟨N,fun x hx => ?_⟩
  have rx : r ≤ x := (le_max_left _ _).trans (hN.le.trans hx)
  have px : 0 < x := (le_max_right _ _).trans_lt (hN.trans_le hx)
  have xy : x ≤ (1+δ)*x := by nlinarith
  refine between px.le xy ?_
  have h₁ := (div_lt_iff₀ px).mp (hr x rx).2
  have h₂ := (lt_div_iff₀ (mul_pos hp px)).mp (hr _ (rx.trans xy)).1
  rw [← mul_assoc, div_mul_cancel₀ _ hp.ne'] at h₂
  exact h₁.trans h₂

theorem two_primes (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℝ, N ≤ x → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      x < p ∧ p < q ∧ (q:ℝ) ≤ (1+ε)*x := by
  let δ := min (ε/3) 1
  have hd : 0 < δ := lt_min (by positivity) one_pos
  have hδ : (1+δ)*(1+δ) ≤ 1+ε := by
    have h1 : δ ≤ ε/3 := min_le_left _ _
    have h2 : δ ≤ 1 := min_le_right _ _
    nlinarith
  obtain ⟨N,hN⟩ := prime_window δ hd
  refine ⟨N,fun x hx => ?_⟩
  have h0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have h1 : x ≤ (1+δ)*x := by nlinarith
  obtain ⟨p,hp,lp,up⟩ := hN x hx
  obtain ⟨q,hq,lq,uq⟩ := hN _ (hx.trans h1)
  refine ⟨p,q,hp,hq,lp,by exact_mod_cast up.trans_lt lq, uq.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hδ h0

end HD01.SW
end

-- SWWindow
section
open Filter

namespace HD01.SW

structure Window (R b d t t' p : ℕ) : Prop where
  prime : p.Prime
  low : R ≤ p
  high : p ≤ 4*R
  big : b < 20*p
  first : 20*(p*t) ≤ b*d
  last : b*d < 20*(p*t')

private theorem mk_window {R b d t t' p : ℕ}
    (hb : 24*R ≤ b) (hb' : b+1 ≤ 25*R)
    (ht : d < 2*t) (hu : t' ≤ d) (hp : p.Prime)
    (h1 : 20*(p*t) ≤ b*d) (h2 : b*d < 20*(p*t')) :
    Window R b d t t' p := by
  have hbig : b < 20*p := by
    by_contra! h
    have h' := Nat.mul_le_mul h hu
    rw [Nat.mul_assoc] at h'
    exact h2.not_ge h'
  have hsmall : 20*p ≤ 2*b := by
    have hl := Nat.mul_lt_mul_of_pos_left ht hp.pos
    by_contra! he
    have h' := Nat.mul_le_mul_right d he.le
    rw [Nat.mul_assoc, Nat.mul_assoc] at h'
    rw [show p*(2*t) = 2*(p*t) by ring] at hl
    omega
  exact ⟨hp,by omega,by omega,hbig,h1,h2⟩

def Windows (ε : ℝ) (R : ℕ) : Prop :=
  ∀ b d t t' : ℕ, 24*R ≤ b → b+1 ≤ 25*R →
    d < 2*t → t < t' → t' ≤ d → ε*(d:ℝ) ≤ (t':ℝ)-t →
      ∃ p q : ℕ, Window R b d t t' p ∧ Window R b d t t' q ∧ p ≠ q

theorem windows_eventually (ε : ℝ) (he : 0 < ε) : ∀ᶠ R : ℕ in atTop, Windows ε R := by
  obtain ⟨N,hN⟩ := two_primes ε he
  filter_upwards [eventually_ge_atTop N] with R hR
  intro b d t t' hb hb' ht hl hu hg
  have ht0' : 0 < (t':ℝ) := by exact_mod_cast (show 0 < t' by omega)
  let x := (b:ℝ)*d/(20*t')
  have hx : (R:ℝ) ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity : 0 < 20*(t':ℝ))]
    rw [show (R:ℝ)*(20*t') = (20*R:ℝ)*t' by ring]
    exact_mod_cast Nat.mul_le_mul (show 20*R ≤ b by omega) hu
  obtain ⟨p,q,hp,hq,hpx,hpq,hqx⟩ := hN x ((Nat.cast_le.mpr hR).trans hx)
  have hδ : (1+ε)*(t:ℝ) ≤ t' := by
    have htt : (t:ℝ) ≤ d := by exact_mod_cast (hl.le.trans hu)
    linarith [mul_le_mul_of_nonneg_left htt he.le]
  have h1 : 20*(q*t) ≤ b*d := by
    suffices h : (q:ℝ)*((1+ε)*t) ≤ ((b:ℝ)*d)/20*(1+ε) by
      have h' : ((q:ℝ)*t)*(1+ε) ≤ ((b:ℝ)*d)/20*(1+ε) := by
        rwa [show ((q:ℝ)*t)*(1+ε) = (q:ℝ)*((1+ε)*t) by ring]
      have h'' := le_of_mul_le_mul_right h' (by positivity : 0 < 1+ε)
      have : 20*((q:ℝ)*t) ≤ b*d := by linarith
      exact_mod_cast this
    calc
      _ ≤ (q:ℝ)*t' := mul_le_mul_of_nonneg_left hδ (by positivity)
      _ ≤ (1+ε)*x*t' := mul_le_mul_of_nonneg_right hqx ht0'.le
      _ = _ := by unfold x; field_simp
  have h2 : b*d < 20*(p*t') := by
    have h := (div_lt_iff₀ (by positivity : 0 < 20*(t':ℝ))).mp hpx
    rw [show (p:ℝ)*(20*t') = 20*((p:ℝ)*t') by ring] at h
    exact_mod_cast h
  refine ⟨p,q,mk_window hb hb' ht hu hp ?_ h2,mk_window hb hb' ht hu hq h1 ?_,hpq.ne⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpq.le)).trans h1
  · exact h2.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpq.le))

end HD01.SW
end

-- WinNear
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Win

variable {Y Z z R d b n₀ : ℕ} {D : Finset ℕ} {S : Finset (Cell Y Z z D)}
    {μ : Fin 4 → ℕ × ℕ → ℝ} {α ε c C : ℝ}

theorem near_of_adj (h : Ar.Good Y Z z R d b n₀ D S μ α ε c C)
    (hw : SW.Windows ε R) (he : 0 < ε) {t u : ℕ} (ht : t ∈ D) (hu : u ∈ D)
    (htu : idx R b d t ≤ idx R b d u + 1) (hut : idx R b d u ≤ idx R b d t + 1) :
    u ∈ Grid.close D (ε*d) t := by
  have step (x y : ℕ) (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≤ y)
      (hi : idx R b d x ≤ idx R b d y + 1) : (y : ℝ) - x < ε*d := by
    obtain ⟨hx1, _, _⟩ := h.thin.shape x hx
    obtain ⟨_, hy1, hy2⟩ := h.thin.shape y hy
    have hd : 0 < d := hy2.pos.trans_le hy1
    rcases hxy.eq_or_lt with rfl | hlt
    · rw [sub_self]
      positivity
    by_contra! hge
    obtain ⟨p, q, hp, hq, hne⟩ := hw b d x y h.blo h.bhi hx1 hlt hy1 hge
    have hin {a : ℕ} (v : SW.Window R b d x y a) : a ∈ active R b d x :=
      mem_filter.mpr ⟨mem_sieve.mpr ⟨v.prime, v.low, v.high, v.big⟩, v.first⟩
    have hout {a : ℕ} (v : SW.Window R b d x y a) : a ∉ active R b d y :=
      fun ha => v.last.not_ge (mem_filter.mp ha).2
    have := double_cross hlt.le (hin hp) (hin hq) (hout hp) (hout hq) hne
    omega
  refine mem_filter.mpr ⟨hu, ?_⟩
  rcases le_total t u with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    exact step t u ht hu hle htu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    exact step u t hu ht hle hut

theorem representative (h : Ar.Good Y Z z R d b n₀ D S μ α ε c C) (i : ℕ) :
    ∃ t ∈ D, ∀ u ∈ D, idx R b d u = i → idx R b d t = i := by
  by_cases hi : ∃ t ∈ D, idx R b d t = i
  · obtain ⟨t, ht, ht'⟩ := hi
    exact ⟨t, ht, fun _ _ _ => ht'⟩
  obtain ⟨e, _⟩ := h.ne
  exact ⟨e.row, e.rowcol.1, fun u hu hi' => (hi ⟨u, hu, hi'⟩).elim⟩

def test (R b d : ℕ) (a : ℕ × ℕ) (e : Cell Y Z z D) : ℝ :=
  hit a (idx R b d e.row) (idx R b d e.col)

def slot (R b d : ℕ) (j : Fin 4) (i : ℕ) (e : Cell Y Z z D) : ℝ :=
  if idx R b d (Ar.lab j e).1 = i then 1 else 0

theorem head_cases (j : Fin 4) (hj : j.val < 2) : j = 0 ∨ j = 1 := by omega

theorem head_mem (j : Fin 4) (hj : j.val < 2) (e : Cell Y Z z D) : (Ar.lab j e).1 ∈ D := by
  rcases head_cases j hj with rfl | rfl
  · exact e.rowcol.1
  · exact e.rowcol.2

theorem test_le_slot (R b d : ℕ) (j : Fin 4) (hj : j.val < 2) (a : ℕ × ℕ) (e : Cell Y Z z D) :
    test R b d a e ≤ slot R b d j a.1 e + slot R b d j a.2 e := by
  unfold test hit slot
  split
  next h =>
    have hh : idx R b d (Ar.lab j e).1 = a.1 ∨ idx R b d (Ar.lab j e).1 = a.2 := by
      rcases head_cases j hj with rfl | rfl
      · exact (hit_eq h).1
      · exact (hit_eq h).2
    rcases hh with h1 | h2
    · rw [ite_eq_left h1]
      split <;> norm_num
    · rw [ite_eq_left h2]
      split <;> norm_num
  next => split_ifs <;> norm_num

end HD01.Win
end
end

-- WinCount
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Win

variable {Y Z z R d b n₀ : ℕ} {D : Finset ℕ} {S : Finset (Cell Y Z z D)}
    {μ : Fin 4 → ℕ × ℕ → ℝ} {α ε c C : ℝ}

theorem slot_count (h : Ar.Good Y Z z R d b n₀ D S μ α ε c C)
    (hw : SW.Windows ε R) (he : 0 < ε) (j : Fin 4) (hj : j.val < 2)
    (f : Fin 4 → ℕ × ℕ) (i : ℕ) :
    (∑ e ∈ S.filter (fun e => ∀ k ≠ j, Ar.lab k e = f k), slot R b d j i e) ≤
      C*α^2*S.card*∏ k ∈ univ.erase j, μ k (f k) := by
  obtain ⟨t, ht, ht'⟩ := representative h i
  simp only [slot, sum_boole]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.nearby j hj t ht f)
  intro e he'
  obtain ⟨he'', hslot⟩ := mem_filter.mp he'
  obtain ⟨he''', hfix⟩ := mem_filter.mp he''
  have hu := head_mem j hj e
  have hh := ht' _ hu hslot
  exact mem_filter.mpr ⟨he''', hfix, near_of_adj h hw he ht hu (by omega) (by omega)⟩

theorem local_test (h : Ar.Good Y Z z R d b n₀ D S μ α ε c C)
    (hw : SW.Windows ε R) (he : 0 < ε) (a : ℕ × ℕ) (i : Fin 4) :
    ∃ j : Fin 4, j ≠ i ∧ ∀ f : Fin 4 → ℕ × ℕ,
      (∑ e ∈ S.filter (fun e => ∀ k ≠ j, Ar.lab k e = f k), test R b d a e) ≤
        2*C*α^2*S.card*∏ k ∈ univ.erase j, μ k (f k) := by
  obtain ⟨j, hj, hji⟩ : ∃ j : Fin 4, j.val < 2 ∧ j ≠ i := by
    by_cases hi : i = 0
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨0, by decide, Ne.symm hi⟩
  refine ⟨j, hji, fun f => ?_⟩
  let T := S.filter fun e => ∀ k ≠ j, Ar.lab k e = f k
  refine (sum_le_sum (s := T) (fun e _ => test_le_slot R b d j hj a e)).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (slot_count h hw he j hj f a.1)
    (slot_count h hw he j hj f a.2)).trans_eq (by ring)

/-- If no pair of well-separated bins is detected, the other top label
is in the prescribed neighbourhood of the fixed top label. -/
theorem missed (h : Ar.Good Y Z z R d b n₀ D S μ α ε c C)
    (hw : SW.Windows ε R) (he : 0 < ε) (f : Fin 4 → ℕ × ℕ) :
    (∑ e ∈ S.filter (fun e => ∀ k ≠ (1 : Fin 4), Ar.lab k e = f k),
      (1 - ∑ a ∈ family R b, test R b d a e)) ≤
        C*α^2*S.card*∏ k ∈ univ.erase (1 : Fin 4), μ k (f k) := by
  let absent (e : Cell Y Z z D) :=
    code (idx R b d e.row) (idx R b d e.col) ∉ family R b
  have hsub (e : Cell Y Z z D) :
      1 - (∑ a ∈ family R b, test R b d a e) = if absent e then 1 else 0 := by
    simp only [test, total, absent]
    split_ifs <;> norm_num
  obtain ⟨t, ht, ht'⟩ := representative h (idx R b d (f 0).1)
  simp only [hsub, sum_boole]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.nearby 1 (by decide) t ht f)
  intro e he'
  obtain ⟨he'', hmiss⟩ := mem_filter.mp he'
  obtain ⟨he''', hfix⟩ := mem_filter.mp he''
  have hrow : e.row = (f 0).1 := congrArg Prod.fst (hfix 0 (by decide))
  have hh := ht' _ e.rowcol.1 (congrArg (idx R b d) hrow)
  rw [← hrow] at hh
  have hadj := miss (idx_le R b d e.row) (idx_le R b d e.col) hmiss
  exact mem_filter.mpr ⟨he''', hfix, near_of_adj (u := e.col) h hw he ht e.rowcol.2 (by omega) (by omega)⟩

end HD01.Win
end
end
