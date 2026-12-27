import Conjectures.TriangleLogSaving.Pf06Wide.Part36
import Conjectures.TriangleLogSaving.Pf06Wide.Part03
import Conjectures.TriangleLogSaving.Pf06Wide.Part25
import Conjectures.TriangleLogSaving.Pf06Wide.Part26

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

open Repair

theorem row_budget (g : Table) (p : ∀ n ∈ P, w n ≤ b) (u : Word k) :
    massAt g P w u ≤ b * freq (row g k) P u := by
  rw [massAt,freq,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun n s => p n (mem_filter.mp s).1

theorem one_row (g : Table) (p : ∀ n ∈ P, w n ≤ b) (i : ℕ) (u : Word k) :
    massAt g (lo P i) w u ≤ b *
      (min (freq (row g k) (lo P i) u) (freq (row g k) (hi P i) u):ℕ) +
      |massAt g (lo P i) w u - massAt g (hi P i) w u| := by
  have m := row_budget (P := lo P i) g (w := w) (fun n h => p n (mem_filter.mp h).1) u
  have r := row_budget (P := hi P i) g (w := w) (fun n h => p n (mem_filter.mp h).1) u
  rcases min_choice (freq (row g k) (lo P i) u) (freq (row g k) (hi P i) u) with e|e
  · rw [e]
    exact m.trans (le_add_of_nonneg_right (abs_nonneg _))
  rw [e]
  linarith only [r,le_abs_self (massAt g (lo P i) w u - massAt g (hi P i) w u)]

def totalDiff (g : Table) (P : Finset ℕ) (i k : ℕ) (w : ℕ → ℝ) :=
  ∑ u : Word k, |massAt g (lo P i) w u - massAt g (hi P i) w u|

theorem mass_budget (g : Table) (i k : ℕ) (p : ∀ n ∈ P, w n ≤ b) :
    ∑ n ∈ lo P i, w n ≤ b * cap (row g k) P i + totalDiff g P i k w := by
  rw [← sum_fiberwise (lo P i) (row g k),cap,Nat.cast_sum,mul_sum,totalDiff,← sum_add_distrib]
  exact sum_le_sum fun u _ => one_row g p i u

theorem total_sq (g : Table) (P : Finset ℕ) (i k : ℕ) (w : ℕ → ℝ) :
    totalDiff g P i k w ^ 2 ≤
      ∑ U ∈ (range k).powerset, (sweep g (lo P i) w U - sweep g (hi P i) w U)^2 := by
  let d (u : Word k) := massAt g (lo P i) w u - massAt g (hi P i) w u
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Word k)) (fun _ => (1:ℝ))
    (fun u => |d u|)
  have y : Fintype.card (Word k) = 2^k := by
    simp [Word]
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,card_univ,mul_one,y,sq_abs,Nat.cast_pow,
    Nat.cast_ofNat] at h
  apply h.trans
  change 2^k*(∑ u : Word k, (massAt g (lo P i) w u - massAt g (hi P i) w u)^2) ≤ _
  rw [← square_eq,squareCost,mul_div_cancel₀ _ (by positivity)]

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

theorem Accurate.error (v : Accurate C X) (r : Ready X) (l : k ≤ cols X 2) :
    totalDiff primeTable (primes X) (middle X) k (weight X) ^ 2 ≤
      (2:ℝ)^k*(2*cost C X)^2 := by
  apply (total_sq _ _ _ _ _).trans
  have f (U : Finset ℕ) (i : U ∈ (range k).powerset) :
      (Repair.sweep primeTable (lo (primes X) (middle X)) (weight X) U -
        Repair.sweep primeTable (hi (primes X) (middle X)) (weight X) U)^2 ≤
        (2*cost C X)^2 := by
    rw [(r.right U).1,(r.right U).2,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (v.diff r l i) _
  apply (sum_le_sum f).trans
  simp only [sum_const,card_powerset,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_rfl

def below (C : ℝ) (X k : ℕ) := (2:ℝ)^k*(32*C*(L X*F X))^2 ≤ X

theorem below.cost_bound (e : below C X k) :
    (2:ℝ)^k*(2*cost C X)^2 ≤ ((X:ℝ)/16)^2 ∧ cost C X ≤ (X:ℝ)/32 := by
  have i : (2:ℝ)^k*(2*cost C X)^2 ≤ ((X:ℝ)/16)^2 := calc
    _ = ((2:ℝ)^k*(32*C*(L X*F X))^2)*(X:ℝ)/256 := by
      rw [cost]
      simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) X)]
      ring
    _ ≤ (X:ℝ)*X/256 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right e (by positivity)) (by norm_num)
    _ = _ := by ring
  refine ⟨i,?_⟩
  have j := (le_mul_of_one_le_left (sq_nonneg (2*cost C X))
    (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num))).trans i
  exact le_of_sq_le_sq (by linarith only [j]) (by positivity)

theorem Accurate.cap_lower (v : Accurate C X) (r : Ready X) (l : k ≤ cols X 2)
    (e : below C X k) :
    (X:ℝ) ≤ 16*L X*cap (row primeTable k) (primes X) (middle X) := by
  have w := mass_budget primeTable (middle X) k (P := primes X) (w := weight X)
    (fun _ h => r.bounded h)
  rw [r.left] at w
  have d := le_of_sq_le_sq ((v.error r l).trans e.cost_bound.1)
    (by positivity : (0:ℝ) ≤ X/16)
  linarith only [v.mass r,w,d,span_eq X,e.cost_bound.2,Nat.cast_nonneg (α := ℝ) X]

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

def fits (b : ℝ) (X k : ℕ) := (2:ℝ)^k * (L X * F X^2) ≤ b*size X

def Full (X k : ℕ) :=
  1 ≤ quota X ∧ size X ≤ 128*cap (row primeTable k) (primes X) (middle X) ∧
  gap X k = quota X ∧
  ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
    rawAgree R S k ∧ |count R (middle X) - count S (middle X)| = quota X

theorem fits.length (e : fits b X k) (r : Ready X) (u : b ≤ 1) (y : 1 ≤ size X) :
    k ≤ cols X 2 := by
  have i := (column_bounds r.l y (by norm_num : (0:ℝ) ≤ 2)).2
  rw [Real.rpow_two,show log (X:ℝ) = L X from rfl] at i
  by_contra! h
  have z := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show cols X 2+1 ≤ k from h)
  rw [pow_succ] at z
  have c : (2:ℝ)^k ≤ size X := calc
    _ ≤ 2^k * (L X*F X^2) := le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le r.l (one_le_pow₀ r.f))
    _ ≤ b*size X := e
    _ ≤ _ := mul_le_of_le_one_left (by positivity) u
  linarith only [i,z,c,le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (size X))
    (one_le_pow₀ (n := 2) r.l)]

theorem fits.small (e : fits b X k) (r : Ready X) (w : 0 < b) (y : 8*b*(32*C)^2 ≤ 1) :
    below C X k := by
  have x : 0 < X := by linarith [r.big]
  have m : (size X:ℝ)*L X ≤ 8*X := size_log_upper x
  have t := mul_le_mul_of_nonneg_right e r.lp.le
  have a : (2:ℝ)^k * (L X*F X^2) * L X ≤ b*(8*X) := by
    exact t.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left m w.le)
  exact (show (2:ℝ)^k*(32*C*(L X*F X))^2 =
      ((2:ℝ)^k*(L X*F X^2)*L X)*(32*C)^2 by ring).trans_le
    ((mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans
      (by linarith only [mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α := ℝ) X)]))

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

theorem full_of_bound (r : Ready X) (p : 1 ≤ quota X) (m : 128*quota X ≤ size X)
    (f : (X:ℝ) ≤ 16*L X*cap (row primeTable k) (primes X) (middle X)) :
    Full X k := by
  have h : (size X:ℝ)*L X ≤ 8*X := size_log_upper (by linarith [r.big])
  have y : (size X:ℝ) ≤ 128*(cap (row primeTable k) (primes X) (middle X):ℝ) := by
    apply le_of_mul_le_mul_right _ r.lp
    linarith only [h,f]
  have a : size X ≤ 128*cap (row primeTable k) (primes X) (middle X) := by exact_mod_cast y
  have t : quota X ≤ cap (row primeTable k) (primes X) (middle X) := by omega
  have v : quota X ≤ capacity X k :=
    t.trans (le_sup (f := cap (row primeTable k) (primes X)) (middle_mem X))
  have z : quota X ≤ size X - quota X := by omega
  have j : quota X ≤ (primes X).card := show quota X ≤ size X by omega
  obtain ⟨R,i,S,o,b,c⟩ := (cut_iff primeTable (primes X) j k (middle X) (quota X)).mpr
    (le_min (le_min le_rfl z) t)
  refine ⟨p,a,?_,R,i,S,o,(raw_iff _ _ _).mpr b,?_⟩
  · rw [gap_eq (by omega),min_eq_left v]
  rw [count,count,c,Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]

theorem threshold_of_grh (g : Goldbach.GRH) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, fits b X k → Full X k := by
  obtain ⟨C,c,t⟩ := accurate g
  let b := min 1 (1/(8*(32*C)^2))
  have u : 0 < b := by unfold b;positivity
  have y : 8*b*(32*C)^2 ≤ 1 := by
    have h : b ≤ 1/(8*(32*C)^2) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp h]
  refine ⟨b,u,?_⟩
  filter_upwards [ready,eventually_quota,quota_room 128] with X r m v
  intro k e
  exact full_of_bound r m.1 v ((t X r).cap_lower r (e.length r (min_le_left _ _)
    (by omega)) (e.small r u y))

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {n l N H J r : ℝ}

theorem net_parameters (a : 1 ≤ l) (v : l^4 ≤ n) :
    ∃ h K : ℕ, 0 < h ∧ n < (K:ℝ)*h ∧ (h:ℝ) ≤ 2*(n/l^4) ∧ (K:ℝ)+1 ≤ 3*l^4 := by
  have p : 0 < l := zero_lt_one.trans_le a
  have t : 1 ≤ n/l^4 := (one_le_div (by positivity)).mpr v
  have w := Nat.le_ceil (n/l^4)
  have h := t.trans w
  refine ⟨⌈n/l^4⌉₊,⌊l^4⌋₊+1,by exact_mod_cast h,?_,?_,?_⟩
  · push_cast
    exact ((div_le_iff₀' (by positivity : 0 < l^4)).mp w).trans_lt
      (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (zero_lt_one.trans_le h))
  · linarith only [t,Nat.ceil_lt_add_one (by linarith : 0 ≤ n/l^4)]
  · push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ l^4),one_le_pow₀ a (n := 4)]

theorem deviation_budget (a : 1 ≤ l) (v : 0 ≤ n) (u : N ≤ n*l^2) :
    n^2 * (n/l^20) * N ≤ (n^2/l^8)^2 := by
  have p : 0 < l := zero_lt_one.trans_le a
  calc
    _ ≤ n^2 * (n/l^20) * (n*l^2) := mul_le_mul_of_nonneg_left u (by positivity)
    _ = (n^2/l^8)^2 / l^2 := by field_simp
    _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ a)

theorem net_budget (a : 1 ≤ l) (v : l^4 ≤ n) (o : 0 < N) (u : N ≤ n*l^2)
    (e : r ≤ 2*(n/l^20)) (y : H ≤ 2*(n/l^4)) (j : J+1 ≤ 3*l^4) :
    4*N*(r+H) + 2*n*r + 1 + 4*(J+1)*(n^2/l^8) ≤ 33*(n^2/l^2) := by
  have p : 0 < l := zero_lt_one.trans_le a
  have t : 0 < n := (by positivity : 0 < l^4).trans_le v
  have i : n/l^20 ≤ n/l^4 := by gcongr; norm_num
  have g : r+H ≤ 4*(n/l^4) := by linarith
  have first : 4*N*(r+H) ≤ 16*(n^2/l^2) := calc
    _ ≤ 4*(n*l^2)*(4*(n/l^4)) := by
      apply (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 4*N)).trans
      gcongr
    _ = _ := by field_simp; norm_num
  have second : 2*n*r ≤ 4*(n^2/l^2) := calc
    _ ≤ 2*n*(2*(n/l^20)) := by gcongr
    _ ≤ 2*n*(2*(n/l^2)) := by gcongr; norm_num
    _ = _ := by field_simp; norm_num
  have third : 1 ≤ n^2/l^2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ p.le ((le_self_pow₀ a (by decide : 4 ≠ 0)).trans v) 2
  have fourth : 4*(J+1)*(n^2/l^8) ≤ 12*(n^2/l^2) := calc
    _ ≤ 4*(3*l^4)*(n^2/l^8) := by gcongr
    _ = 12*(n^2/l^4) := by field_simp; norm_num
    _ ≤ _ := by gcongr; norm_num
  linarith only [first,second,third,fourth]

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {κ : ℝ} {X k d : ℕ}

theorem Spread.profile (l : 1 ≤ L X) (n : L X^4 ≤ size X) {Q : Finset ℕ}
    (a : Q ⊆ primes X) (s : Spread primeTable k Q (size X/L X^20))
    (e : ((primes X \ Q).card:ℝ) ≤ 2*(size X/L X^20))
    (u : (2:ℝ)^d ≤ size X*L X^2) :
    (∑ f : Draw k d, peakError primeTable (primes X) (cuts X) f) ≤
      Fintype.card (Draw k d) * (35*((size X:ℝ)^3 / (2:ℝ)^d)) := by
  obtain ⟨h,K,p,m,y,j⟩ := net_parameters l n
  have b : Q.card < K*h := (card_le_card a).trans_lt (show (primes X).card < K*h by
    unfold size at m; exact_mod_cast m)
  have t : 0 < L X := zero_lt_one.trans_le l
  have v := s.peak_mean a (by positivity) p b (deviation_budget l (Nat.cast_nonneg _) u)
    (by positivity)
  refine v.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have w := net_budget l n (by positivity) u e y j
  have r : (size X:ℝ)^2/L X^2 ≤ (size X:ℝ)^3/(2:ℝ)^d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans_eq (by ring)
  unfold netCost
  unfold size at w r ⊢
  linarith only [w,r]

theorem n_scale : ∀ᶠ X : ℕ in atTop, 1 ≤ L X ∧ L X^4 ≤ size X ∧ 1 ≤ size X := by
  filter_upwards [log_quota,eventually_quota,L_top.eventually (eventually_ge_atTop 1)]
    with X s q l
  have c : (quota X:ℝ) ≤ size X := by exact_mod_cast (by omega : quota X ≤ size X)
  have t : L X^4 ≤ L X^8 := by gcongr; norm_num
  exact ⟨l,by linarith only [c,s,t,show 0 ≤ L X^8 by positivity],by omega⟩

theorem sharp_draws (p : exp (-2)/2 < κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k → ∀ d : ℕ, (2:ℝ)^d ≤ size X*L X^2 →
      (∑ f : Draw k d, peakError primeTable (primes X) (cuts X) f) ≤
        Fintype.card (Draw k d) * (35*((size X:ℝ)^3 / (2:ℝ)^d)) := by
  filter_upwards [pattern_rows p 20,n_scale,eventually_quota] with X g l q
  intro k hk d u
  obtain ⟨Q,a,i,y,j⟩ := g k hk
  have r : (quota X:ℝ)/L X^20 ≤ size X/L X^20 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : quota X ≤ size X))
      (by positivity)
  have v : Spread primeTable k Q (size X/L X^20) :=
    ⟨i,fun A sa B sb c x => (j A sa B sb c x).trans r⟩
  exact v.profile l.1 l.2.1 a (y.trans (by gcongr)) u

def relativeError (X : ℕ) (f : Draw k d) :=
  |4*(2:ℝ)^d * peak (reportBits primeTable f) (primes X) (cuts X) / (size X:ℝ)^2 - 1|

theorem relative_eq (p : 1 ≤ size X) (f : Draw k d) :
    relativeError X f = peakError primeTable (primes X) (cuts X) f / (size X:ℝ)^2 := by
  have u : 0 < size X := p
  rw [relativeError,div_sub_one (by positivity : (size X:ℝ)^2 ≠ 0),abs_div,
    abs_of_nonneg (sq_nonneg (size X:ℝ))]
  rfl

theorem mean_relative (p : exp (-2)/2 < κ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k → ∀ d : ℕ, (2:ℝ)^d ≤ size X*L X^2 →
      (∑ f : Draw k d, relativeError X f) ≤
        Fintype.card (Draw k d) * (35*size X/(2:ℝ)^d) := by
  filter_upwards [sharp_draws p,n_scale] with X h q
  intro k u d t
  have n : 0 < size X := q.2.2
  simp_rw [relative_eq q.2.2]
  rw [← sum_div,div_le_iff₀ (by positivity)]
  exact (h k u d t).trans_eq (by ring)

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

theorem fits_zero (p : 0 < b) : ∀ᶠ X : ℕ in atTop, fits b X 0 := by
  filter_upwards [n_scale,F_square_small.eventually (gt_mem_nhds p)] with X v y
  have q := zero_lt_one.trans_le v.1
  have i := (div_lt_iff₀ q).mp y
  unfold fits
  rw [pow_zero,one_mul]
  calc
    _ ≤ L X*(b*L X) := mul_le_mul_of_nonneg_left i.le q.le
    _ = b*L X^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ v.1 (by decide : 2 ≤ 4)).trans v.2.1) p.le

def level (b : ℝ) (X : ℕ) :=
  ⌊(log (size X) - F X - 2*log (F X) + log b)/log 2⌋₊

theorem fits_level (p : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ k ≤ level b X, fits b X k := by
  filter_upwards [fits_zero p,ready,eventually_quota] with X y r q
  intro k l
  by_cases z : k = 0
  · exact z.symm ▸ y
  have m : 0 < (size X:ℝ) := by exact_mod_cast (show 0 < size X by omega)
  have s : 0 < log 2 := by linarith only [log_two_gt_d9]
  have h : (k:ℝ) ≤ (log (size X) - F X - 2*log (F X) + log b)/log 2 :=
    (Nat.le_floor_iff' z).mp l
  have v := r.lp
  have f := r.fp
  unfold fits
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul v.ne' (by positivity),
    log_mul p.ne' m.ne',log_pow,log_pow,show log (L X) = F X from rfl]
  push_cast
  linarith only [(le_div_iff₀ s).mp h]

theorem within_level {b : ℝ} (u : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, cols X (-1-ε) ≤ level b X := by
  have d : Tendsto (fun X => log (F X) / F X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp F_top
  filter_upwards [good_logs,d.eventually (gt_mem_nhds (by positivity : 0 < ε/4)),
    F_top.eventually (eventually_ge_atTop ((-2*log b)/ε))] with X g i h
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  change log (size X) + (-1-ε)*F X ≤ _
  linarith only [(div_lt_iff₀ g.2.2).mp i,(div_le_iff₀ u).mp h]

def shortfall (b δ : ℝ) (X : ℕ) :=
  ⌈((2-δ)*F X + 2*log (F X) - log b)/log 2⌉₊

theorem level_distance (b δ : ℝ) (X : ℕ) :
    cols X (1-δ) ≤ level b X + shortfall b δ X := by
  by_contra! h
  have e := (Nat.le_floor_iff' (show level b X + shortfall b δ X + 1 ≠ 0 by omega)).mp h
  have v : (log (size X)-F X-2*log (F X)+log b)/log 2 < (level b X:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have u : ((2-δ)*F X+2*log (F X)-log b)/log 2 ≤ (shortfall b δ X:ℝ) := Nat.le_ceil _
  have p : 0 < log 2 := by linarith [log_two_gt_d9]
  change ((level b X + shortfall b δ X + 1:ℕ):ℝ) ≤
    (log (size X)+(1-δ)*F X)/log 2 at e
  push_cast at e
  linarith only [(le_div_iff₀ p).mp e,(div_lt_iff₀ p).mp v,(div_le_iff₀ p).mp u]

end Broad

end
end GoldbachResearchWide.PF06.Balance
