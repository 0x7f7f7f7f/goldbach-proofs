import Conjectures.Collatz.InverseUniformGrowth.G077
section
 



noncomputable section

namespace Ternary.ModBlock.ScheduledCode

open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

variable {q : ℝ}

omit [Fact p.Prime] in
theorem block_in_block {i D u b r : ℕ} (hi : i ≤ u) (hu : u+b ≤ i+D)
    (x : ZMod (p^r)) :
    block (u-i) b (block i D x) = block u b x := by
  have h : u-i+b ≤ D := by omega
  rw [block, block, block, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  rw [← Nat.mod_mul_right_div_self, ← pow_add, Nat.mod_mod_of_dvd _
      (Nat.pow_dvd_pow p h), pow_add, Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hi]

omit [Fact p.Prime] in
theorem block_low {u b r : ℕ} (x : ZMod (p^r)) :
    block u b (low (u+b) x) = block u b x := by
  simp only [low, block, ZMod.val_natCast, pow_add, Nat.mod_mul_right_div_self,
    ZMod.natCast_mod]


 
theorem cond_project {i u b r t : ℕ} (hi : i ≤ u) (ht : t = u+b)
    (a : ZMod (p^r) → ℝ) :
    cond (push (low t) a) (low i) (block u b) =
      cond a (low i) (block u b) := by
  subst t
  have h1 : (low i ∘ low (u+b) : ZMod (p^r) → _) = low i :=
    funext (low_low (by omega))
  have h2 : (pair (low i) (block u b) ∘ low (u+b) : ZMod (p^r) → _) =
      pair (low i) (block u b) := by
    funext x
    simp only [pair, Function.comp_apply, low_low (show i ≤ u+b by omega), block_low]
  funext y z
  rw [cond, cond, push_push, push_push, h1, h2]



 
theorem window (hd : 0 < d) (hN : p^d < Fintype.card I) (hq : 1 < q)
    {i B : ℕ} {s : S n} (h : i + d*(B+1) ≤ d*n) {y : ZMod (p^i)}
    (hy : 0 < push (low i) (C.dist n s) y) :
    ∃ v : S B, moment q (cond (C.dist n s) (low i) (block i (d*(B+1))) y) ≤
      moment q (C.dist B v) := by
  let k := i/d+1
  have hi : i ≤ d*k := (Nat.lt_mul_div_succ i hd).le
  have hu : d*k + d*B ≤ i + d*(B+1) := by
    unfold k
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hdiv := Nat.mul_div_le i d
    omega
  have hk : k+B ≤ n := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_add]; exact hu.trans h) hd
  obtain ⟨v,hv⟩ := C.project hN hk s
  let R := C.cut k B v
  have hlow : push (low i) (C.dist (k+B) v) = push (low i) (C.dist n s) := by
    rw [← hv, push_push]
    have he : (low i ∘ low (d*(k+B)) : ZMod (p^(d*n)) → _) = low i :=
      funext (low_low (by rw [Nat.mul_add]; omega))
    rw [he]
  have hy' : 0 < push (low i) (C.dist (k+B) v) y := by rwa [hlow]
  refine ⟨R.last, ?_⟩
  have hm := R.conditional_moment hN hq hi hy'
  rw [← hv, cond_project hi (Nat.mul_add _ _ _)] at hm
  have hp := moment_push_ge ((C.law hN n s).cond (low i) (block i (d*(B+1))) hy)
    hq (block (d*k-i) (d*B))
  rw [push_cond] at hp
  have hb : (block (d*k-i) (d*B) ∘ block i (d*(B+1)) : ZMod (p^(d*n)) → _) =
      block (d*k) (d*B) := funext (block_in_block hi hu)
  rw [hb] at hp
  exact hp.trans hm

end Ternary.ModBlock.ScheduledCode
end
end

section
 



noncomputable section

namespace Ternary.ModBlock.ScheduledCode

open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

variable {q β γ ω : ℝ}

 
def Good (q β : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ s : S n,
    log (moment q (C.dist n s)) ≤ -β * (d*n : ℕ) * log p


 
def rates (q : ℝ) := {β : ℝ | β ≤ q-1 ∧ C.Good q β}

def exponent (q : ℝ) : ℝ := sSup (C.rates q)

theorem good_zero (hN : p^d < Fintype.card I) (hq : 1 < q) : C.Good q 0 := by
  refine ⟨0,?_⟩
  intro n _ s
  have ha := C.law hN n s
  have hh : moment q (C.dist n s) ≤ 1 := by
    apply le_trans _ ha.total.le
    exact sum_le_sum fun i _ => Real.rpow_le_self_of_le_one (ha.nonneg i)
      (ha.le_one i) hq.le
  rw [neg_zero, zero_mul, zero_mul]
  exact Real.log_nonpos (moment_pos ha q).le hh

theorem rates_nonempty (hN : p^d < Fintype.card I) (hq : 1 < q) :
    (C.rates q).Nonempty :=
  ⟨0, sub_nonneg.mpr hq.le, C.good_zero hN hq⟩

theorem rate_le (h : β ∈ C.rates q) : β ≤ C.exponent q :=
  le_csSup (show BddAbove (C.rates q) from ⟨q-1, fun _ ha => ha.1⟩) h

theorem exponent_le (hN : p^d < Fintype.card I) (hq : 1 < q) :
    C.exponent q ≤ q-1 :=
  csSup_le (C.rates_nonempty hN hq) fun _ ha => ha.1

theorem good_of_lt (hN : p^d < Fintype.card I) (hq : 1 < q) (hβ : β < C.exponent q) :
    C.Good q β := by
  obtain ⟨γ,⟨_,N,hN'⟩,h⟩ := exists_lt_of_lt_csSup (C.rates_nonempty hN hq) hβ
  refine ⟨N,?_⟩
  intro n hn s
  exact (hN' n hn s).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg h.le) (Nat.cast_nonneg _)) (log_prime_pos p).le)


 
inductive Occurs : ∀ r : ℕ, (ZMod (p^r) → ℝ) → Prop where
  | actual (n : ℕ) (s : S n) : Occurs (d*n) (C.dist n s)

theorem whole (hd : 0 < d) (hN : p^d < Fintype.card I) (hq : 1 < q)
    (β : ℝ) (hβ : β < C.exponent q) :
    ∃ N : ℕ, ∀ r ≥ N, ∀ a, C.Occurs r a → log (moment q a) ≤ -β*r*log p := by
  obtain ⟨N,hu⟩ := C.good_of_lt hN hq hβ
  refine ⟨d*N,?_⟩
  intro r hr a h
  cases h with
  | actual n s => exact hu n (Nat.le_of_mul_le_mul_left hr hd) s

theorem windows (hd : 0 < d) (hN : p^d < Fintype.card I) (hq : 1 < q)
    (β : ℝ) (hβ : β < C.exponent q) :
    ∃ D : ℕ, 0 < D ∧ ∀ r ≥ D, ∀ a, C.Occurs r a → Regular a D q β := by
  obtain ⟨γ,h1,h2⟩ := exists_between hβ
  obtain ⟨N,hu⟩ := C.good_of_lt hN hq h2
  obtain ⟨M,hM⟩ := exists_nat_gt (β / (γ-β))
  let B := max N M
  have hb : β ≤ B * (γ-β) :=
    (div_le_iff₀ (sub_pos.mpr h1)).mp (hM.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hsize : -γ * (d*B : ℕ) * log p ≤ -β * (d*(B+1) : ℕ) * log p := by
    apply mul_le_mul_of_nonneg_right _ (log_prime_pos p).le
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  refine ⟨d*(B+1), Nat.mul_pos hd (Nat.succ_pos B), ?_⟩
  intro r _ a ha
  cases ha with
  | actual n s =>
    intro i hi y hy
    obtain ⟨v,hv⟩ := C.window hd hN hq hi hy
    exact (Real.log_le_log (moment_pos ((C.law hN n s).cond _ _ hy) q) hv).trans
      ((hu B (le_max_left _ _) v).trans hsize)

 
theorem fresh_gain (hd : 0 < d) (hN : p^d < Fintype.card I) (hq : 1 < q)
    (hσ : C.exponent q < q-1) (hω : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ m ≥ M, ∀ (s : S m) (b : ZMod (p^(d*m)) → ℝ),
      Law b → (∀ y, b y ≤ (p : ℝ)^(-(ω * (d*m : ℕ)))) →
      ∀ u : (ZMod (p^(d*m)))ˣ,
      log (moment q (convolve (fun x => C.dist m s (u.val*x)) b)) ≤
        -(C.exponent q+c) * (d*m : ℕ) * log p := by
  obtain ⟨c,hc,M,h⟩ := envelope_affine C.Occurs hq hσ hω
    (C.whole hd hN hq) (C.windows hd hN hq)
  refine ⟨c,hc,M,?_⟩
  intro m hm s b hb hcap u
  simpa only [add_zero] using h (d*m) (hm.trans (Nat.le_mul_of_pos_left m hd))
    (C.dist m s) b (.actual m s) (C.law hN _ _) hb hcap u 0

end Ternary.ModBlock.ScheduledCode
end
end

section
 



noncomputable section

namespace Ternary.ModBlock.ScheduledCode

open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

variable {q ω A : ℝ}

 
theorem injective_moment {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {w : X → ℝ} (hw : Law w) (hq : 1 < q) {f : X → Y} (hf : Function.Injective f) :
    moment q (push f w) = moment q w := by
  have h := separated_charge hw.nonneg hq hf
  simpa only [hw.total, Real.one_rpow, one_mul, div_one] using h

theorem input_moment (hN : p^d < Fintype.card I) (hq : 1 < q) (n : ℕ) :
    moment q (iid (fun _ : I => (Fintype.card I : ℝ)⁻¹) n) ≤
      (p : ℝ)^(-((q-1)*(d*n : ℕ))) := by
  let N := (Fintype.card I : ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hN)
  have h1 : moment q (fun _ : I => N⁻¹) = N^(1-q) := by
    rw [moment, sum_const, card_univ, nsmul_eq_mul, Real.inv_rpow hn.le,
      Real.rpow_sub hn, Real.rpow_one, div_eq_mul_inv]
  rw [iid_moment (uniform_law hN), h1]
  have hp' := prime_real_pos p
  have hN' : (p : ℝ)^d ≤ N := by unfold N; exact_mod_cast hN.le
  have he := Real.rpow_le_rpow_of_nonpos (pow_pos hp' d) hN' (sub_nonpos.mpr hq.le)
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) he n
  rw [← Real.rpow_natCast_mul hp'.le, ← Real.rpow_mul_natCast hp'.le] at h
  push_cast
  convert h using 2
  ring

 
def combined {Y G : Type*} [Fintype G] [AddCommGroup G]
    (J : Y × G → ℝ) (B : G → ℝ) (v : Y × G) : ℝ :=
  ∑ t, J (v.1,t) * B (v.2 - t)


 
theorem combined_bound {Y : Type*} [Fintype Y] {k : ℕ}
    {J : Y × ZMod (p^k) → ℝ} {B : ZMod (p^k) → ℝ}
    (hJ : Law J) (hB : Law B) (hq : 1 < q) (hA : 0 ≤ A)
    (hf : ∀ b : ZMod (p^k) → ℝ, Law b → (∀ t, b t ≤ (p : ℝ)^(-(ω*k))) →
      moment q (convolve B b) ≤ A) :
    moment q (combined J B) ≤ A * moment q (left J) +
      moment q B * (p : ℝ)^(q*ω*k) * moment q J := by
  let R := (p : ℝ)^(q*ω*k)
  have hR : 0 ≤ R := rpow_nonneg (prime_real_pos p).le _
  have hZ := moment_pos hB q
  have hpt (y : Y) : ∑ z, combined J B (y,z) ^ q ≤
      A * (left J y)^q + moment q B * R * (∑ t, J (y,t)^q) := by
    let w := left J y
    rcases (hJ.left.nonneg y).eq_or_lt with hw | hw
    · have hz (t) : J (y,t) = 0 := by
        exact (sum_eq_zero_iff_of_nonneg (fun i _ => hJ.nonneg (y,i))).mp
          hw.symm t (mem_univ _)
      simp [combined, hz, ← hw, Real.zero_rpow (by linarith : q ≠ 0)]
    · let b := fun t => J (y,t) / w
      have hb : Law b := by
        refine ⟨fun i => div_nonneg (hJ.nonneg _) hw.le, ?_⟩
        simp only [b, div_eq_mul_inv, ← sum_mul]
        exact mul_inv_cancel₀ hw.ne'
      have hmul (t) : w * b t = J (y,t) := mul_div_cancel₀ _ hw.ne'
      have hc : Law (convolve B b) := hB.convolve hb
      have hrow (z) : combined J B (y,z) = w * convolve B b z := by
        unfold combined convolve left
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        change J (y,t) * B (z-t) = w * (B (z-t) * b t)
        rw [← hmul]
        ring
      have hcharge : w^q * moment q b = ∑ t, J (y,t)^q := by
        rw [moment, mul_sum]
        apply sum_congr rfl
        intro t _
        rw [← Real.mul_rpow hw.le (hb.nonneg t), hmul]
      have hsum : ∑ z, combined J B (y,z)^q = w^q * moment q (convolve B b) := by
        rw [moment, mul_sum]
        apply sum_congr rfl
        intro z _
        rw [hrow, Real.mul_rpow hw.le (hc.nonneg _)]
      rw [hsum, ← hcharge]
      change w^q * _ ≤ A * w^q + _
      have hwq : 0 ≤ w^q := rpow_nonneg hw.le _
      by_cases hcap : ∀ t, b t ≤ (p : ℝ)^(-(ω*k))
      · have h := mul_le_mul_of_nonneg_left (hf b hb hcap) hwq
        rw [mul_comm _ A] at h
        exact h.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hZ.le hR)
          (mul_nonneg hwq (moment_pos hb q).le)))
      · have hh : 1 ≤ R * moment q b := heavy_charge hb hq hcap
        have hg := gibbs_nonneg hB hb hq
        have hc' := moment_pos hc q
        rw [Real.log_div hZ.ne' hc'.ne', sub_nonneg] at hg
        have hl := mul_le_mul_of_nonneg_left ((Real.log_le_log_iff hc' hZ).mp hg) hwq
        have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg hwq hZ.le)
        linarith only [hl, hm, mul_nonneg hA hwq]
  rw [moment, Fintype.sum_prod_type]
  refine (sum_le_sum (s := univ) (fun y _ => hpt y)).trans_eq ?_
  have he : moment q J = ∑ y, ∑ t, J (y,t)^q := Fintype.sum_prod_type _
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, he]
  rfl

variable {C} {s : S (n+m)} (R : C.Cut s)

 
def Cut.J : ZMod (p^(d*n)) × ZMod (p^(d*m)) → ℝ :=
  push (pair (C.code n R.first) R.offset) (iid (fun _ : I => (Fintype.card I : ℝ)⁻¹) n)

 
def Cut.B (x : ZMod (p^(d*m))) : ℝ := C.dist m R.last (R.unit.val*x)

theorem Cut.output :
    push (pair (low (d*n)) (block (d*n) (d*m))) (C.dist (n+m) s) =
      combined R.J R.B := by
  funext t
  obtain ⟨y,z⟩ := t
  rw [R.joint le_rfl]
  have he := push_sum (pair (C.code n R.first) R.offset)
    (iid (fun _ : I => (Fintype.card I : ℝ)⁻¹) n)
    (fun t => if t.1 = y then R.B (z - t.2) else 0)
  rw [Fintype.sum_prod_type] at he
  simp only [pair, mul_ite, mul_zero, ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true] at he
  simp only [low_self]
  exact he.symm

 
theorem Cut.moment_estimate (hN : p^d < Fintype.card I) (hq : 1 < q) (hm : m = H*n)
    (hA : 0 ≤ A) (hf : ∀ b : ZMod (p^(d*m)) → ℝ, Law b →
      (∀ t, b t ≤ (p : ℝ)^(-(ω*(d*m : ℕ)))) → moment q (convolve R.B b) ≤ A) :
    moment q (C.dist (n+m) s) ≤ A * moment q (C.dist n R.first) +
      moment q (C.dist m R.last) * (p : ℝ)^(q*ω*(d*m : ℕ)) *
        (p : ℝ)^(-((q-1)*(d*n : ℕ))) := by
  have hJ : Law R.J := (iid_law (uniform_law hN) n).push _
  have hB : Law R.B :=
    ⟨fun _ => (C.law hN m R.last).nonneg _,
      (Equiv.sum_comp (Units.mulLeft R.unit) _).trans (C.law hN m R.last).total⟩
  have hl : left R.J = C.dist n R.first := left_push _ _ _
  have he : moment q R.B = moment q (C.dist m R.last) :=
    Equiv.sum_comp (Units.mulLeft R.unit) (fun x => C.dist m R.last x ^ q)
  have hI : Function.Injective
      (pair (low (d*n)) (block (d*n) (d*m)) : ZMod (p^(d*(n+m))) → _) := by
    intro x y h
    have hu := (low_split (d*n) (d*m) x y).mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    rw [← Nat.mul_add, low_self, low_self] at hu
    exact hu
  have hj : moment q R.J ≤ (p : ℝ)^(-((q-1)*(d*n : ℕ))) :=
    (injective_moment (iid_law (uniform_law hN) n) hq (R.separated hm)).le.trans
      (input_moment hN hq n)
  rw [← injective_moment (C.law hN (n+m) s) hq hI, R.output]
  have hu := combined_bound hJ hB hq hA hf
  rw [hl, he] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj
    (mul_nonneg (moment_pos (C.law hN m R.last) q).le (rpow_nonneg (prime_real_pos p).le _))))

end Ternary.ModBlock.ScheduledCode
end
end

section
 



noncomputable section

namespace Ternary.ModBlock.ScheduledCode

open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

variable {q β γ σ c δ ω : ℝ}

private theorem log_add_bound {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : log a ≤ x) (h2 : log b ≤ x) : log (a+b) ≤ log 2 + x := by
  have h : a+b ≤ 2 * exp x := by
    linarith only [(Real.log_le_iff_le_exp ha).mp h1, (Real.log_le_iff_le_exp hb).mp h2]
  have g := Real.log_le_log (add_pos ha hb) h
  rwa [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos x).ne', log_exp] at g

variable {C} {s : S (n+m)} (R : C.Cut s)

theorem Cut.log_bound (hN : p^d < Fintype.card I) (hq : 1 < q) (hm : m = H*n)
    (h1 : 2*δ ≤ c*H) (h2 : δ + (δ+q*ω)*H ≤ q-1-σ)
    (hpref : log (moment q (C.dist n R.first)) ≤ -(σ-δ)*(d*n : ℕ)*log p)
    (hsuff : log (moment q (C.dist m R.last)) ≤ -(σ-δ)*(d*m : ℕ)*log p)
    (hf : ∀ b : ZMod (p^(d*m)) → ℝ, Law b →
      (∀ t, b t ≤ (p : ℝ)^(-(ω*(d*m : ℕ)))) →
      log (moment q (convolve R.B b)) ≤ -(σ+c)*(d*m : ℕ)*log p) :
    log (moment q (C.dist (n+m) s)) ≤ log 2 +
      (-σ*(d*(n+m) : ℕ) - δ*(d*n : ℕ))*log p := by
  let A := exp (-(σ+c)*(d*m : ℕ)*log p)
  have ha : 0 < A := exp_pos _
  have hB : Law R.B :=
    ⟨fun _ => (C.law hN m R.last).nonneg _,
      (Equiv.sum_comp (Units.mulLeft R.unit) _).trans (C.law hN m R.last).total⟩
  have h := R.moment_estimate (ω := ω) hN hq hm ha.le
    (fun b hb hc => (Real.log_le_iff_le_exp (moment_pos (hB.convolve hb) q)).mp (hf b hb hc))
  have hp := prime_real_pos p
  have hd' : 0 ≤ (d*n : ℕ) * log (p : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (log_prime_pos p).le
  have hem : ((d*m : ℕ) : ℝ) = H * ((d*n : ℕ) : ℝ) := by
    rw [hm]
    push_cast
    ring
  have he : ((d*(n+m) : ℕ) : ℝ) = ((d*n : ℕ) : ℝ) + ((d*m : ℕ) : ℝ) := by
    rw [Nat.mul_add, Nat.cast_add]
  have hpr := moment_pos (C.law hN _ R.first) q
  have hsu := moment_pos (C.law hN _ R.last) q
  apply (Real.log_le_log (moment_pos (C.law hN _ s) q) h).trans
  refine log_add_bound (mul_pos ha hpr)
    (mul_pos (mul_pos hsu (rpow_pos_of_pos hp _)) (rpow_pos_of_pos hp _)) ?_ ?_
  · rw [Real.log_mul ha.ne' hpr.ne', he]
    unfold A
    rw [log_exp, hem]
    linarith only [hpref, mul_le_mul_of_nonneg_right h1 hd']
  · rw [Real.log_mul (mul_pos hsu (rpow_pos_of_pos hp _)).ne' (rpow_pos_of_pos hp _).ne',
        Real.log_mul hsu.ne' (rpow_pos_of_pos hp _).ne', Real.log_rpow hp, Real.log_rpow hp,
        he, hem]
    rw [hem] at hsuff
    linarith only [hsuff, mul_le_mul_of_nonneg_right h2 hd']

variable (C)


 
theorem improving_cuts (hd : 0 < d) (hH : 0 < H)
    (hN : p^d < Fintype.card I) (hq : 1 < q)
    (hgap : C.exponent q < q-1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s : S (n+H*n),
      log (moment q (C.dist (n+H*n) s)) ≤ log 2 +
        (-C.exponent q*(d*(n+H*n) : ℕ) - δ*(d*n : ℕ))*log p := by
  let g := q-1-C.exponent q
  have hg : 0 < g := sub_pos.mpr hgap
  have hH' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH1 : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  let ω := g / (4*q*H)
  have hden : 0 < 4*q*H := by positivity
  have hω : 0 < ω := div_pos hg hden
  have he : 4*q*H*ω = g := mul_div_cancel₀ _ hden.ne'
  obtain ⟨c,hc,M,hf⟩ := C.fresh_gain hd hN hq hgap hω
  let δ := min (c/2) (g/(4*H))
  have hden' : 0 < 4*(H : ℝ) := by positivity
  have hδ : 0 < δ := lt_min (half_pos hc) (div_pos hg hden')
  have hl : δ ≤ c/2 := min_le_left _ _
  have hu : δ*(4*H) ≤ g := (le_div_iff₀ hden').mp (min_le_right _ _)
  have hδ' : δ ≤ δ*H := le_mul_of_one_le_right hδ.le hH1
  have h1 : 2*δ ≤ c*H := by
    linarith only [hl,le_mul_of_one_le_right hc.le hH1]
  have h2 : δ + (δ+q*ω)*H ≤ g := by linarith only [hu, he, hδ', hg]
  obtain ⟨N,hgood⟩ := C.good_of_lt hN hq (sub_lt_self _ hδ)
  refine ⟨δ,hδ,max M N,?_⟩
  intro n hn s
  have hmn : n ≤ H*n := Nat.le_mul_of_pos_left n hH
  let R := C.cut n (H*n) s
  exact R.log_bound hN hq rfl h1 h2 (hgood n (by omega) _) (hgood _ (by omega) _)
    (fun b hb hcap => hf _ (by omega) R.last b hb hcap R.unit)

 
theorem shorten (hN : p^d < Fintype.card I) (hq : 1 < q)
    {r k : ℕ} (h : k ≤ r) (s : S r) :
    ∃ v : S k, log (moment q (C.dist r s)) ≤ log (moment q (C.dist k v)) := by
  obtain ⟨v,hv⟩ := C.project hN h s
  refine ⟨v,?_⟩
  rw [← hv]
  exact Real.log_le_log (moment_pos (C.law hN _ _) q)
    (moment_push_ge (C.law hN _ _) hq _)


 
theorem improve (hd : 0 < d) (hN : p^d < Fintype.card I) (hq : 1 < q)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) {N : ℕ}
    (hcut : ∀ n ≥ N, ∀ s : S (n+H*n),
      log (moment q (C.dist (n+H*n) s)) ≤ log 2 +
        (-σ*(d*(n+H*n) : ℕ) - δ*(d*n : ℕ))*log p) :
    ∃ β : ℝ, σ < β ∧ C.Good q β := by
  let b := (1+H : ℕ)
  have hb : 0 < b := by unfold b; omega
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  let β := σ + δ / (2*b)
  have hden : 0 < 2*(b : ℝ) := by positivity
  have hβ : σ < β := lt_add_of_pos_right _ (div_pos hδ hden)
  have hβ0 := hσ.trans hβ.le
  have he : (β-σ)*(2*b) = δ := by
    unfold β
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hden.ne']
  let A := log 2 + β * d * b * log p
  let D := δ * d * log p / 2
  have hp := log_prime_pos p
  have hD : 0 < D := half_pos (mul_pos (mul_pos hδ (Nat.cast_pos.mpr hd)) hp)
  obtain ⟨M,hM⟩ := exists_nat_gt (A / D)
  refine ⟨β,hβ,b * max N M,?_⟩
  intro r hr s
  let n := r / b
  have hn : max N M ≤ n := (Nat.le_div_iff_mul_le hb).mpr
    (by rw [Nat.mul_comm]; exact hr)
  have hlarge : A ≤ n*D := (div_le_iff₀ hD).mp
    (hM.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have he' : n+H*n = b*n := by unfold b; rw [Nat.add_mul, Nat.one_mul]
  have hk : n+H*n ≤ r := by rw [he']; exact Nat.mul_div_le _ _
  have hmul := Nat.lt_mul_div_succ r hb
  have hupper : (r : ℝ) ≤ (b : ℝ)*(n+1) := by
    exact_mod_cast hmul.le
  obtain ⟨v,hv⟩ := C.shorten hN hq hk s
  have hx := (hv.trans (hcut n ((le_max_left _ _).trans hn) v))
  rw [he'] at hx
  push_cast at hx ⊢
  have hh : (β-σ)*(2*b)*d*n*log p = δ*d*n*log p :=
    congrArg (fun x : ℝ => x*d*n*log p) he
  have hu := mul_le_mul_of_nonneg_left hupper
    (mul_nonneg (mul_nonneg hβ0 (Nat.cast_nonneg d)) hp.le)
  unfold A D at hlarge
  linarith only [hx,hu,hh,hlarge]

theorem good_mono (h : C.Good q β) (hγ : γ ≤ β) : C.Good q γ := by
  obtain ⟨N,hh⟩ := h
  refine ⟨N,?_⟩
  intro n hn s
  exact (hh n hn s).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _)) (log_prime_pos p).le)

 
theorem exponent_eq (hd : 0 < d) (hH : 0 < H) (hN : p^d < Fintype.card I)
    (hq : 1 < q) : C.exponent q = q-1 := by
  apply le_antisymm (C.exponent_le hN hq)
  by_contra! hgap
  obtain ⟨δ,hδ,N,hcut⟩ := C.improving_cuts hd hH hN hq hgap
  have hσ : 0 ≤ C.exponent q := C.rate_le
    ⟨sub_nonneg.mpr hq.le, C.good_zero hN hq⟩
  obtain ⟨β,hβ,hg⟩ := C.improve hd hN hq hδ hσ hcut
  exact (not_le_of_gt (lt_min hgap hβ))
    (C.rate_le ⟨min_le_left _ _, C.good_mono hg (min_le_right _ _)⟩)

end Ternary.ModBlock.ScheduledCode
end
end

section
 



noncomputable section

namespace Ternary.ModBlock.ScheduledCode

open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

variable {q β ε : ℝ}


 
theorem moment_bound (hd : 0 < d) (hH : 0 < H) (hN : p^d < Fintype.card I)
    (hq : 1 < q) (hβ : β < q-1) :
    ∀ᶠ n : ℕ in atTop, ∀ s : S n,
      moment q (C.dist n s) ≤ (p : ℝ)^(-(β*(d*n : ℕ))) := by
  have hg := C.good_of_lt hN hq (by rw [C.exponent_eq hd hH hN hq]; exact hβ)
  obtain ⟨N,h⟩ := hg
  filter_upwards [eventually_ge_atTop N] with n hn
  intro s
  have hp := prime_real_pos p
  rw [← Real.log_le_log_iff (moment_pos (C.law hN _ _) q) (rpow_pos_of_pos hp _),
    Real.log_rpow hp, ← neg_mul]
  exact h n hn s


 
theorem peak_bound (hd : 0 < d) (hH : 0 < H) (hN : p^d < Fintype.card I)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : S n) (z : ZMod (p^(d*n))),
      C.dist n s z ≤ (p : ℝ)^(-((1-ε)*(d*n : ℕ))) := by
  let q := 2 + ε⁻¹
  have hq : 1 < q := by unfold q; linarith only [inv_pos.mpr hε]
  have hqε : q*(1-ε) < q-1 := by
    unfold q
    linarith only [hε, inv_mul_cancel₀ hε.ne']
  filter_upwards [C.moment_bound hd hH hN hq hqε] with n hn
  intro s z
  have ha := C.law hN n s
  have hp := prime_real_pos p
  have hz : C.dist n s z ^ q ≤ moment q (C.dist n s) :=
    single_le_sum (f := fun x => C.dist n s x ^ q)
      (fun x _ => rpow_nonneg (ha.nonneg x) _) (mem_univ z)
  apply (Real.rpow_le_rpow_iff (ha.nonneg z) (rpow_nonneg hp.le _)
    (zero_lt_one.trans hq)).mp
  rw [← Real.rpow_mul hp.le]
  have he : -((1-ε)*(d*n : ℕ))*q = -(q*(1-ε)*(d*n : ℕ)) := by ring
  rw [he]
  exact hz.trans (hn s)

omit [Fact p.Prime] in
 
theorem dist_eq_count (n : ℕ) (s : S n) (z : ZMod (p^(d*n))) :
    C.dist n s z =
      ((univ.filter (fun x => C.code n s x = z)).card : ℝ) /
        (Fintype.card I : ℝ)^n := by
  simp only [dist, push, iid, prod_const, card_univ, Fintype.card_fin,
    ← sum_filter, sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]

 
theorem count_bound (hd : 0 < d) (hH : 0 < H) (hN : p^d < Fintype.card I)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : S n) (z : ZMod (p^(d*n))),
      ((univ.filter (fun x => C.code n s x = z)).card : ℝ) ≤
        (p : ℝ)^(-((1-ε)*(d*n : ℕ))) * (Fintype.card I : ℝ)^n := by
  have hI : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hN)
  filter_upwards [C.peak_bound hd hH hN hε] with n hn
  intro s z
  rw [← div_le_iff₀ (pow_pos hI n), ← C.dist_eq_count]
  exact hn s z

end Ternary.ModBlock.ScheduledCode
end
end
