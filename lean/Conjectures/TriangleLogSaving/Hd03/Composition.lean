import Conjectures.TriangleLogSaving.Hd03.BandGrid
import Conjectures.TriangleLogSaving.Hd03.Uniformity

-- BandWindow
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

namespace Scale

private theorem bin_disjoint {A : ℝ} {M n i j : ℕ} (hA : 0 < A)
    (hi : n ∈ Box.bin A M i) (hj : n ∈ Box.bin A M j) : i = j := by
  have hle : ∀ a b : ℕ, n ∈ Box.bin A M a → n ∈ Box.bin A M b → a ≤ b := by
    intro a b ha hb
    by_contra! h
    have hba : (b:ℝ)+1 ≤ a := by exact_mod_cast h
    have hx := mul_le_mul_of_nonneg_right hba (show 0 ≤ A/M by positivity)
    exact (Box.mem_bin.mp hb).2.not_ge
      ((add_le_add le_rfl hx).trans (Box.mem_bin.mp ha).1)
  exact le_antisymm (hle _ _ hi hj) (hle _ _ hj hi)

theorem bin_upper {A : ℝ} {M n i : ℕ} (hA : 0 < A)
    (hi : i < M) (hn : n ∈ Box.bin A M i) : (n:ℝ) < 2*A := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  apply lt_of_lt_of_le (Box.mem_bin.mp hn).2
  rw [two_mul]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ)+1 ≤ M)
    (div_pos hA hm).le).trans
  rw [mul_div_cancel₀ _ hm.ne']

variable (c : Scale)

theorem t_range {r : Key} {b : Bool} {t : ℕ} (hr : r ∈ c.keys) (ht : t ∈ c.T r b) :
    c.J b r.1.1 ≤ (t:ℝ) ∧ (t:ℝ) < 2*c.J b r.1.1 := by
  have hb := (Box.mem_primes.mp ht).1
  exact ⟨(c.start_min _ _ _).trans (Box.mem_bin.mp hb).1,
    bin_upper (zero_lt_one.trans (c.jOne b _)) (c.bin_lt (c.mem_keys.mp hr).1 b) hb⟩

theorem j_unique {r q : Key} {b : Bool} {t : ℕ} (hr : r ∈ c.keys) (hq : q ∈ c.keys)
    (ht : t ∈ c.T r b) (ht' : t ∈ c.T q b) : r.1.1 = q.1.1 := by
  have hle : ∀ r ∈ c.keys, ∀ q ∈ c.keys, t ∈ c.T r b → t ∈ c.T q b → r.1.1 ≤ q.1.1 := by
    intro r hr q hq h1 h2
    by_contra! h
    have hh : 2*c.J b q.1.1 ≤ c.J b r.1.1 := by
      rw [J, J, mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)
    exact (c.t_range hq h2).2.not_ge (hh.trans (c.t_range hr h1).1)
  exact le_antisymm (hle _ hr _ hq ht ht') (hle _ hq _ hr ht' ht)

theorem i_unique {r q : Key} {b : Bool} {t : ℕ} (hr : r ∈ c.keys) (hq : q ∈ c.keys)
    (ht : t ∈ c.T r b) (ht' : t ∈ c.T q b) : r.1.bin b = q.1.bin b := by
  have h1 := (Box.mem_primes.mp ht).1
  have h2 := (Box.mem_primes.mp ht').1
  rw [c.j_unique hr hq ht ht'] at h1
  exact bin_disjoint (zero_lt_one.trans (c.jOne b _)) h1 h2

theorem k_unique {r q : Key} {b : Bool} {t u : ℕ} (hr : r ∈ c.keys) (hq : q ∈ c.keys)
    (ht : t ∈ c.T r b) (ht' : t ∈ c.T q b) (hu : u ∈ c.U r b) (hu' : u ∈ c.U q b) :
    r.2 = q.2 := by
  have h1 := (Box.mem_rough.mp hu).1
  have h2 := (Box.mem_rough.mp hu').1
  rw [c.j_unique hr hq ht ht', c.i_unique hr hq ht ht'] at h1
  exact bin_disjoint (c.aPos _ _ _) h1 h2

def center (r : Key) := c.D + r.2 * (c.D / c.M)

private theorem close {M : ℕ} {J L A D t u : ℝ} {k : ℕ}
    (hm : 0 < (M:ℝ)) (hl : 0 < L) (ha : 0 < A) (hd : L*A = D)
    (hjl : J ≤ L) (ht : L ≤ t) (ht' : t ≤ L + J/M)
    (hu : A+k*(A/M) ≤ u) (hu' : u ≤ A + (k+1:ℝ)*(A/M)) (hu2 : u ≤ 2*A) :
    D + k*(D/M) ≤ t*u ∧ t*u ≤ (D + k*(D/M)) + 4*D/M := by
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  constructor
  · apply le_trans _ (mul_le_mul ht hu (by positivity) (hl.le.trans ht))
    rw [← hd]
    exact le_of_eq (by ring)
  · have hw : J/M ≤ L/M := div_le_div_of_nonneg_right hjl hm.le
    calc
      _ ≤ (L + L/M)*u := mul_le_mul_of_nonneg_right (ht'.trans (add_le_add le_rfl hw)) hu0
      _ = L*u + (L/M)*u := add_mul _ _ _
      _ ≤ L * (A + (k+1:ℝ)*(A/M)) + (L/M)*(2*A) := add_le_add
        (mul_le_mul_of_nonneg_left hu' hl.le)
          (mul_le_mul_of_nonneg_left hu2 (by positivity))
      _ = D + k*(D/M) + 3*(D/M) := by rw [← hd]; ring
      _ ≤ _ := by
        rw [mul_div_assoc 4, ← hd]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem window {r : Key} {b : Bool} {t u : ℕ}
    (hr : r ∈ c.keys) (ht : t ∈ c.T r b) (hu : u ∈ c.U r b) :
    c.center r ≤ ((t*u:ℕ):ℝ) ∧ ((t*u:ℕ):ℝ) ≤ c.center r + 4*c.D/c.M := by
  obtain ⟨htb,_⟩ := Box.mem_primes.mp ht
  obtain ⟨hub,_⟩ := Box.mem_rough.mp hu
  obtain ⟨htl,hth⟩ := Box.mem_bin.mp htb
  obtain ⟨hul,huh⟩ := Box.mem_bin.mp hub
  have hl := c.start_pos r.1.1 (r.1.bin b) b
  have ha := c.aPos r.1.1 (r.1.bin b) b
  have h := mul_div_cancel₀ c.D hl.ne'
  rw [Nat.cast_mul]
  apply close (zero_lt_one.trans_le c.mR) hl ha h (c.start_min _ _ _) htl _ hul huh.le
    (bin_upper ha (c.k_lt hr) hub).le
  rw [lower, add_assoc]
  rw [add_mul, one_mul] at hth
  exact hth.le

end Scale
end HD03.Band
end
end

-- BandShape
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

namespace Scale
variable (c : Scale)

theorem rangeA {r : Key} {b : Bool} {t u : ℕ}
    (hr : r ∈ c.keys) (ht : t ∈ c.T r b) (hu : u ∈ c.U r b) :
    c.D ≤ ((t*u:ℕ):ℝ) ∧ ((t*u:ℕ):ℝ) ≤ 4*c.D := by
  have ha := c.aPos r.1.1 (r.1.bin b) b
  have hl := c.start_pos r.1.1 (r.1.bin b) b
  have hd : c.lower r.1.1 (r.1.bin b) b * c.A r.1.1 (r.1.bin b) b = c.D :=
    mul_div_cancel₀ c.D hl.ne'
  have huu := bin_upper ha (c.k_lt hr) (Box.mem_rough.mp hu).1
  have htu := (c.t_range hr ht).2.le.trans
    (mul_le_mul_of_nonneg_left (c.start_min r.1.1 (r.1.bin b) b) (by norm_num))
  constructor
  · apply le_trans _ (c.window hr ht hu).1
    have h := c.dR
    exact le_add_of_nonneg_right (by positivity)
  · rw [Nat.cast_mul]
    apply (mul_le_mul htu huu.le (by positivity) (by positivity)).trans
    rw [← hd]
    exact le_of_eq (by ring)

theorem t_large {r : Key} {b : Bool} {t : ℕ}
    (hr : r ∈ c.keys) (ht : t ∈ c.T r b) : c.Y^186800000 ≤ t := by
  have h := (c.jMin b r.1.1).trans (c.t_range hr ht).1
  rw [← Nat.cast_pow, Nat.cast_le] at h
  exact h

private theorem power_min {r : Key} {t : ℕ} {b : Bool} (hr : r ∈ c.keys)
    (ht : t ∈ c.T r b) : c.Y ^ power b ≤ t := by
  have h : (c.Y:ℝ) ^ power b ≤ t :=
    (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := r.1.1))).trans (c.t_range hr ht).1
  rwa [← Nat.cast_pow, Nat.cast_le] at h

private theorem power_max {r : Key} {t : ℕ} {b : Bool} (hr : r ∈ c.keys)
    (ht : t ∈ c.T r b) : t ≤ c.Y ^ (power b + 1) := by
  have h := (c.t_range hr ht).2.le.trans (c.jMax b (c.j_lt hr))
  rwa [← Nat.cast_pow, Nat.cast_le] at h

theorem t_high {r : Key} {t : ℕ} (hr : r ∈ c.keys) (ht : t ∈ c.T r true) :
    c.Z < t := by
  have aux {j n : ℕ} (hz : c.Z = c.Y^j) (hh : c.Y^n ≤ t) (h : j < n) : c.Z < t := by
    rw [hz]
    exact lt_of_lt_of_le (pow_lt_pow_right₀ (show 1 < c.Y from c.y_two) h) hh
  exact aux (j := 187500001) (n := power true) c.hz (c.power_min hr ht) (by decide)

theorem t_low {r : Key} {t : ℕ} (hr : r ∈ c.keys) (ht : t ∈ c.T r false) :
    t ≤ c.Y^187000000 := by
  have aux {n m : ℕ} (hh : t ≤ c.Y^n) (h : n ≤ m) : t ≤ c.Y^m :=
    hh.trans (Nat.pow_le_pow_right c.y_pos h)
  exact aux (n := power false + 1) (m := 187000000) (c.power_max hr ht) (by decide)

theorem t_low_z : c.Y^187000000 ≤ c.Z := by
  have aux {n m : ℕ} (hz : c.Z = c.Y^m) (h : n ≤ m) : c.Y^n ≤ c.Z := by
    rw [hz]
    exact Nat.pow_le_pow_right c.y_pos h
  exact aux (m := 187500001) (n := 187000000) c.hz (by decide)

theorem high_rough {r : Key} {t u : ℕ}
    (hr : r ∈ c.keys) (ht : t ∈ c.T r true) (hu : u ∈ c.U r true) :
    Box.Rough c.Z (t*u) := by
  intro p hp hpu
  rcases hp.dvd_mul.mp hpu with hpt | hpu
  · have h := (Nat.dvd_prime (Box.mem_primes.mp ht).2).mp hpt
    rw [h.resolve_left hp.ne_one]
    exact c.t_high hr ht
  · exact (Box.mem_rough.mp hu).2 p hp hpu

end Scale
end HD03.Band
end
end

-- BandAtoms
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

namespace Scale
variable (c : Scale)

def LocalLaw (r : Key) (b : Bool) (W : ℕ → ℕ → ℝ) := Unit.GoodWeights c.B (c.T r b)
  (c.U r b) ((c.J b r.1.1/c.M) / Real.log (c.J b r.1.1))
  ((c.A r.1.1 (r.1.bin b) b / c.M)/(1.65*Real.log c.Z)) W

theorem local_exists {r : Key} (hr : r ∈ c.keys) (b : Bool) :
    ∃ W : ℕ → ℕ → ℝ, c.LocalLaw r b W := by
  have hp := (c.mem_keys.mp hr).1
  exact Unit.boxes c.y_two c.hz c.hb c.hm c.boxes (c.jLo b r.1.1)
    (c.jHi b (c.j_lt hr)) (c.aPos _ _ _) (c.aLo (c.j_lt hr) (c.bin_lt hp b) b)
    (c.aHi _ _ _) ((c.mem_picks.mp hp).2 b) ((c.mem_keys.mp hr).2 b)

def W (r : Key) (b : Bool) : ℕ → ℕ → ℝ :=
  if h : r ∈ c.keys then (c.local_exists h b).choose else fun _ _ => 0

theorem law {r : Key} (hr : r ∈ c.keys) (b : Bool) : c.LocalLaw r b (c.W r b) := by
  rw [W, dite_eq_left hr]
  exact (c.local_exists hr b).choose_spec

def pairs (r : Key) (b : Bool) := c.T r b ×ˢ c.U r b

def atom (r : Key) (b : Bool) (p : ℕ × ℕ) := c.mass * c.W r b p.1 p.2

theorem atom_bound {r : Key} {b : Bool} {p : ℕ × ℕ} (hr : r ∈ c.keys)
    (hp : p ∈ c.pairs r b) : 0 ≤ c.atom r b p ∧ c.atom r b p ≤ 1/(10*c.M) := by
  obtain ⟨ht,hu⟩ := mem_product.mp hp
  obtain ⟨h0,h1⟩ := (c.law hr b).bounds p.1 ht p.2 hu
  exact ⟨mul_nonneg c.mass_pos.le h0, (mul_le_mul_of_nonneg_left h1 c.mass_pos.le).trans
    (c.mass_bound r hr b)⟩

theorem atom_sum {r : Key} (hr : r ∈ c.keys) (b : Bool) :
    (∑ p ∈ c.pairs r b, c.atom r b p) = c.mass := by
  rw [pairs, sum_product]
  simp only [atom, ← Finset.mul_sum, (c.law hr b).mass, mul_one]

def value (p : ℕ × ℕ) : ℕ := p.1 * p.2

theorem atom_units {r : Key} (hr : r ∈ c.keys) (b : Bool) (k : ℕ) [NeZero k] (hk : k ≤ c.B)
    (f : ZMod k → ℂ) :
    (∑ p ∈ c.pairs r b, (c.atom r b p : ℂ) * f (value p : ZMod k)) =
    (c.mass : ℂ) * ((∑ v : (ZMod k)ˣ, f v) / (Nat.totient k : ℂ)) := by
  rw [pairs, sum_product, ← (c.law hr b).uniform k hk f]
  simp only [Finset.mul_sum, atom, value, Complex.ofReal_mul, mul_assoc]

abbrev Entry := Σ _r : Key, ℕ × ℕ

def entries (b : Bool) := c.keys.sigma fun r => c.pairs r b

def out (e : Entry) := value e.2

def score (b : Bool) (e : Entry) := c.atom e.1 b e.2

def pool (b : Bool) := (c.entries b).image out

def weight (b : Bool) (a : ℕ) :=
  ∑ e ∈ (c.entries b).filter (fun e => out e = a), c.score b e

theorem mem_entries {e : Entry} {b : Bool} :
    e ∈ c.entries b ↔ e.1 ∈ c.keys ∧ e.2.1 ∈ c.T e.1 b ∧ e.2.2 ∈ c.U e.1 b := by
  rw [entries, mem_sigma, pairs, mem_product]

theorem in_pool {e : Entry} {b : Bool} (he : e ∈ c.entries b) : out e ∈ c.pool b :=
  mem_image_of_mem _ he

theorem weight_total (b : Bool) :
    (∑ a ∈ c.pool b, c.weight b a) = (c.keys.card:ℝ) * c.mass := by
  unfold weight
  rw [sum_fiberwise_of_maps_to (fun _ he => c.in_pool he), entries, sum_sigma]
  apply Eq.trans (sum_congr rfl fun r hr => c.atom_sum hr b)
  simp

theorem weight_apply (b : Bool) (F : ℕ → ℂ) :
    (∑ a ∈ c.pool b, (c.weight b a:ℂ) * F a) =
    ∑ r ∈ c.keys, ∑ p ∈ c.pairs r b, (c.atom r b p : ℂ) * F (value p) := by
  let f (e : Entry) := (c.score b e : ℂ) * F (out e)
  calc
    _ = ∑ a ∈ c.pool b, ∑ e ∈ (c.entries b).filter (fun e => out e = a), f e := by
      apply sum_congr rfl
      intro a _
      rw [weight, Complex.ofReal_sum, Finset.sum_mul]
      apply sum_congr rfl
      intro e he
      dsimp only [f]
      rw [(mem_filter.mp he).2]
    _ = ∑ e ∈ c.entries b, f e := sum_fiberwise_of_maps_to (fun _ he => c.in_pool he) f
    _ = _ := by rw [entries, sum_sigma]; rfl

end Scale
end HD03.Band
end
end

-- BandBalance
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

namespace Scale
variable (c : Scale)

def block (F : ℕ → ℂ) (r : Key) (b : Bool) :=
  ∑ p ∈ c.pairs r b, (c.atom r b p : ℂ) * F (value p)

private theorem block_close {r : Key} (hr : r ∈ c.keys) (b : Bool) {k : ℕ} [NeZero k]
    (hk : k ≤ c.B) (F : ℕ → ℂ) (E : ℝ) (f : ZMod k → ℂ)
    (hf : ∀ a ∈ c.pool true ∪ c.pool false, c.center r ≤ (a:ℝ) →
      (a:ℝ) ≤ c.center r + 4*c.D/c.M → ‖F a - f (a : ZMod k)‖ ≤ E) :
    ‖c.block F r b - (c.mass : ℂ) * ((∑ v : (ZMod k)ˣ, f v) / (Nat.totient k : ℂ))‖ ≤
      c.mass * E := by
  rw [block, ← c.atom_units hr b k hk f, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ c.pairs r b, c.atom r b p * E := by
      apply sum_le_sum
      intro p hp
      have hpool : value p ∈ c.pool b := by
        apply c.in_pool (e := ⟨r,p⟩)
        exact mem_sigma.mpr ⟨hr,hp⟩
      have hin : value p ∈ c.pool true ∪ c.pool false := by
        cases b
        · exact mem_union.mpr (Or.inr hpool)
        · exact mem_union.mpr (Or.inl hpool)
      obtain ⟨ht,hu⟩ := mem_product.mp hp
      obtain ⟨hlo,hhi⟩ := c.window hr ht hu
      have hn := (c.atom_bound hr hp).1
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hf _ hin hlo hhi) hn
    _ = c.mass * E := by rw [← Finset.sum_mul, c.atom_sum hr b]

theorem balance {k : ℕ} [NeZero k] (hk : k ≤ c.B) (F : ℕ → ℂ) (E : ℝ) (he : 0 ≤ E)
    (hf : ∀ x : ℝ, ∃ f : ZMod k → ℂ, ∀ a ∈ c.pool true ∪ c.pool false,
      x ≤ (a:ℝ) → (a:ℝ) ≤ x+4*c.D/c.M → ‖F a - f (a : ZMod k)‖ ≤ E) :
    ‖(∑ a ∈ c.pool true, (c.weight true a:ℂ) * F a) -
      ∑ a ∈ c.pool false, (c.weight false a:ℂ) * F a‖ ≤ 16*c.X*E := by
  rw [c.weight_apply, c.weight_apply, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _r ∈ c.keys, 2 * c.mass * E := by
      apply sum_le_sum
      intro r hr
      obtain ⟨f,h⟩ := hf (c.center r)
      let z : ℂ := (c.mass : ℂ) * ((∑ v : (ZMod k)ˣ, f v) / (Nat.totient k : ℂ))
      change ‖c.block F r true - c.block F r false‖ ≤ _
      have h1 : ‖c.block F r true - z‖ ≤ c.mass * E := c.block_close hr true hk F E f h
      have h2 : ‖c.block F r false - z‖ ≤ c.mass * E := c.block_close hr false hk F E f h
      rw [← sub_sub_sub_cancel_right (c.block F r true) (c.block F r false) z]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    _ = 2 * ((c.keys.card:ℝ) * c.mass) * E := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [c.total_upper, c.hi, c.xR]) he

end Scale
end HD03.Band
end
end
