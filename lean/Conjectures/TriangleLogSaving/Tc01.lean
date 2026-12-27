import Mathlib
import Conjectures.TriangleLogSaving.Tc02

open Finset
open scoped Classical
noncomputable section

/- Adapted from Tc02 by @umaribnlaahad, Apache License 2.0.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/2df328f0d7
   Here the moments include a carrier phase, their real and imaginary parts
   are quantized separately, and the approximation is at an arbitrary offset. -/
namespace TcMom
noncomputable section
open Finset Real

private def moment (p x a : ℕ) (S : Finset ℕ) (i : ℕ) : ℂ :=
  ∑ q ∈ S, Tc.e p a q * (↑((q:ℝ)/x):ℂ)^i

private def bin (p : ℕ) (t : ℝ) : ℕ := ⌊(t+p) * (2*(p:ℝ)^12)⌋₊

private def part (z : ℂ) (b : Bool) : ℝ := if b then z.im else z.re

private def code (p x d a : ℕ) [NeZero p] (S : Finset ℕ) : Fin d → Bool → Fin (p^18) :=
  fun i b => ⟨bin p (part (moment p x a S i) b) % (p^18),
    Nat.mod_lt _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _)⟩

private lemma moment_bound {p x a : ℕ} {S : Finset ℕ} (hx : 2 ≤ x)
    (hS : S ⊆ Tc.primes p) (hs : S ⊆ Icc 2 x) (i : ℕ) (b : Bool) :
    |part (moment p x a S i) b| ≤ p := by
  have h : ‖moment p x a S i‖ ≤ p := by
    unfold moment
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_)
    · intro q hq
      rw [norm_mul,Tc.en,one_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity)
        ((div_le_one (by exact_mod_cast (show 0 < x by omega) : 0 < (x:ℝ))).mpr
          (by exact_mod_cast (mem_Icc.mp (hs hq)).2))
    · rw [nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_card hS).trans (Tc.pcard p)
  cases b
  · exact (Complex.abs_re_le_norm _).trans h
  · exact (Complex.abs_im_le_norm _).trans h

private lemma bin_lt {p : ℕ} (hp : 11 ≤ p) {u : ℝ} (hu : |u| ≤ p) : bin p u < p^18 := by
  have hp' : (11:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hu' := abs_le.mp hu
  rw [bin, Nat.floor_lt (mul_nonneg (by linarith : 0 ≤ u+p) (by positivity))]
  push_cast
  calc
    _ ≤ (p+p:ℝ) * (2*(p:ℝ)^12) :=
      mul_le_mul_of_nonneg_right (add_le_add_left hu'.2 _) (by positivity)
    _ = 4 * (p:ℝ)^13 := by ring
    _ < (p:ℝ)^5 * (p:ℝ)^13 := mul_lt_mul_of_pos_right
      ((by norm_num : (4:ℝ)<11^5).trans_le (pow_le_pow_left₀ (by norm_num) hp' 5)) (by positivity)
    _ = _ := by ring

private lemma bin_bound {p : ℕ} (hp : 11 ≤ p) {u v : ℝ}
    (hu : |u| ≤ p) (hv : |v| ≤ p) (h : bin p u % p^18 = bin p v % p^18) :
    |u-v| ≤ 1/(2*(p:ℝ)^12) := by
  have hp' : (11:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  rw [Nat.mod_eq_of_lt (bin_lt hp hu),Nat.mod_eq_of_lt (bin_lt hp hv)] at h
  have hl {w : ℝ} (hw : |w| ≤ p) : (bin p w:ℝ) ≤ (w+p) * (2*(p:ℝ)^12) :=
    Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp hw).1] : 0 ≤ w+p) (by positivity))
  have hu₁ := hl hu
  have hv₁ := hl hv
  have hr (w : ℝ) : (w+p) * (2*(p:ℝ)^12) < (bin p w:ℝ)+1 := Nat.lt_floor_add_one _
  have hu₂ := hr u
  have hv₂ := hr v
  rw [h] at hu₁ hu₂
  rw [le_div_iff₀ (by positivity),show |u-v| * (2*(p:ℝ)^12) =
    |(u-v) * (2*(p:ℝ)^12)| by rw [abs_mul,abs_of_pos (by positivity : 0 < 2*(p:ℝ)^12)]]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma moment_close {p x d a : ℕ} [NeZero p] (hp : 11 ≤ p) (hx : 2 ≤ x)
    {S V : Finset ℕ} (hS : S ⊆ Tc.primes p) (hV : V ⊆ Tc.primes p)
    (hs : S ⊆ Icc 2 x) (hv : V ⊆ Icc 2 x)
    (hc : code p x d a S = code p x d a V) (i : ℕ) (hi : i < d) :
    ‖moment p x a S i - moment p x a V i‖ ≤ 1/(p:ℝ)^12 := by
  have he (b : Bool) :
      |part (moment p x a S i) b - part (moment p x a V i) b| ≤ 1/(2*(p:ℝ)^12) :=
    bin_bound hp (moment_bound hx hS hs i b) (moment_bound hx hV hv i b)
      (congrArg Fin.val (congrFun (congrFun hc ⟨i,hi⟩) b))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  apply (add_le_add (he false) (he true)).trans
  exact le_of_eq (by ring)

private def approx (p x d a : ℕ) (y : ℂ) (S : Finset ℕ) : ℂ :=
  ∑ i ∈ range d, y^i / i.factorial * moment p x a S i

private lemma approx_bound {p x d a r : ℕ} (hp : 0 < p) (hx : 2 ≤ x)
    (hd : (p:ℝ)^12 ≤ 2^d) {y : ℂ} (hy : ‖y‖ ≤ log p)
    (he : ∀ q : ℕ, Tc.e p (a+r) q = Tc.e p a q * Complex.exp (y * ↑((q:ℝ)/x)))
    {S : Finset ℕ} (hS : S ⊆ Tc.primes p) (hs : S ⊆ Icc 2 x) :
    ‖Tc.wave p (a+r) S - approx p x d a y S‖ ≤ 1/(p:ℝ)^9 := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have ha : approx p x d a y S =
      ∑ q ∈ S, Tc.e p a q * ∑ i ∈ range d, (y * ↑((q:ℝ)/x))^i / i.factorial := by
    unfold approx moment
    simp only [mul_sum]
    rw [sum_comm (s := S)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => ?_
    rw [mul_pow]
    ring
  rw [ha,Tc.wave,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1/(p:ℝ)^10) ?_).trans ?_)
  · intro q hq
    rw [he,← mul_sub,norm_mul,Tc.en,one_mul]
    refine Tc.exp_error hp hd _ (le_trans ?_ hy)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((div_le_one hx0).mpr (by exact_mod_cast (mem_Icc.mp (hs hq)).2))
  · have hc : S.card ≤ p := (card_le_card hS).trans (Tc.pcard _)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ p by exact_mod_cast hc)
      (by positivity : 0 ≤ 1/(p:ℝ)^10)).trans ?_
    field_simp
    norm_num

private lemma close (p x d a r : ℕ) [NeZero p] (hp : 11 ≤ p) (hx : 2 ≤ x)
    (hd : (p:ℝ)^12 ≤ 2^d) (hr : 2*Real.pi*r*x/p ≤ Real.log p)
    (S V : Finset ℕ) (hS : S ⊆ Tc.primes p) (hV : V ⊆ Tc.primes p)
    (hs : S ⊆ Finset.Icc 2 x) (hv : V ⊆ Finset.Icc 2 x)
    (hc : code p x d a S = code p x d a V) :
    ‖Tc.wave p (a+r) S - Tc.wave p (a+r) V‖ ≤ 3/(p:ℝ)^9 := by
  have hp' : (11:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  let y := (↑(2*π*r*x/p : ℝ) : ℂ) * Complex.I
  have hy : ‖y‖ ≤ log p := by
    unfold y
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact hr
  have he (q : ℕ) : Tc.e p (a+r) q = Tc.e p a q * Complex.exp (y * ↑((q:ℝ)/x)) := by
    rw [Tc.eform,Tc.eform,← Complex.exp_add]
    unfold y
    congr 1
    push_cast
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    field_simp
  have h1 := approx_bound (by omega : 0 < p) hx hd hy he hS hs
  have h2 := approx_bound (by omega : 0 < p) hx hd hy he hV hv
  have h3 : ‖approx p x d a y S - approx p x d a y V‖ ≤ 1/(p:ℝ)^9 := by
    unfold approx
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ range d, ‖y‖^i / (i.factorial:ℝ) * (1/(p:ℝ)^12) := by
        refine sum_le_sum fun i hi => ?_
        rw [← mul_sub,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (moment_close hp hx hS hV hs hv hc i (mem_range.mp hi)) (by positivity)
      _ ≤ (p:ℝ)*(1/(p:ℝ)^12) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((sum_le_exp_of_nonneg (norm_nonneg _) d).trans
          ((exp_monotone hy).trans_eq (exp_log hp0))) (by positivity)
      _ ≤ _ := by field_simp; nlinarith
  rw [show Tc.wave p (a+r) S - Tc.wave p (a+r) V =
       (Tc.wave p (a+r) S - approx p x d a y S) + (approx p x d a y S - approx p x d a y V) -
       (Tc.wave p (a+r) V - approx p x d a y V) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h3)) h2).trans
    (le_of_eq (by ring)))

end
end TcMom

namespace TcBlk
open Finset Real
noncomputable section

private def small (x : ℕ) := (Icc 2 x).filter Nat.Prime

private def width (p x : ℕ) := max 1 ⌊(p:ℝ)*log (Tc.primes p).card/x⌋₊

private def base (p x b : ℕ) (j : Fin 16) : ℕ :=
  1 + b * width p x + j.val * (width p x / 16 + 1)

private def block (p x d b : ℕ) [NeZero p] (S : Finset ℕ) :
    Fin 16 → Bool → Fin d → Bool → Fin (p^18) :=
  fun j twice => TcMom.code p x d (if twice then 2*base p x b j else base p x b j)
    (S ∩ small x)

private lemma decomp (p x k : ℕ) (hk : 0 < k) :
    ∃ j : Fin 16, ∃ r : ℕ, r ≤ width p x / 16 ∧
      k = base p x ((k-1)/width p x) j + r := by
  let w := width p x
  let t := (k-1) % w
  let u := w/16+1
  have hw : 0 < w := lt_of_lt_of_le (by decide : 0 < (1:ℕ)) (le_max_left _ _)
  have ht : t < w := Nat.mod_lt _ hw
  have hu : 0 < u := Nat.succ_pos _
  have hj : t/u < 16 := (Nat.div_lt_iff_lt_mul hu).mpr (by unfold u; omega)
  refine ⟨⟨_,hj⟩,t % u,Nat.le_of_lt_succ (Nat.mod_lt _ hu),?_⟩
  change k = 1 + (k-1)/w * w + t/u * u + t % u
  have h1 : (k-1)/w*w + t = k-1 := by
    rw [mul_comm]; exact Nat.div_add_mod _ _
  have h2 : t/u*u + t % u = t := by
    rw [mul_comm]; exact Nat.div_add_mod _ _
  omega

private lemma shift (p x r : ℕ) (hp : 11 ≤ p) (hx : 2 ≤ x) (hxp : x < p)
    (hL : 1 ≤ log (Tc.primes p).card) (hr : r ≤ width p x / 16)
    (s : ℕ) (hs : s ≤ 2*r) : 2*π*s*x/p ≤ log p := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hn0 : 0 < ((Tc.primes p).card:ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg _)
    rw [hz,Real.log_zero] at hL
    norm_num at hL
  have hnm : log (Tc.primes p).card ≤ log p := Real.log_le_log hn0
    (by exact_mod_cast Tc.pcard p)
  have hlo : 1 ≤ (p:ℝ)*log (Tc.primes p).card/x := by
    rw [le_div_iff₀ hx0,one_mul]
    exact (show (x:ℝ) ≤ p by exact_mod_cast hxp.le).trans
      (le_mul_of_one_le_right hp0.le hL)
  have hw : (width p x:ℝ) ≤ (p:ℝ)*log (Tc.primes p).card/x := by
    rw [width,Nat.cast_max,Nat.cast_one]
    exact max_le hlo (Nat.floor_le (zero_le_one.trans hlo))
  have hsr : (s:ℝ)*8 ≤ width p x := by
    exact_mod_cast (show s*8 ≤ width p x by omega)
  have hsπ : 2*π*s ≤ width p x := by
    rw [mul_comm (2*π)]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_four] : 2*π ≤ 8)
      (Nat.cast_nonneg s)).trans hsr
  rw [div_le_iff₀ hp0,mul_comm (log p)]
  exact (mul_le_mul_of_nonneg_right hsπ hx0.le).trans
    (((le_div_iff₀ hx0).mp hw).trans (mul_le_mul_of_nonneg_left hnm hp0.le))

private lemma change_A (p x k : ℕ) (S V : Finset ℕ)
    (hS : S ⊆ Tc.primes p) (hV : V ⊆ Tc.primes p)
    (he : S \ small x = V \ small x)
    (h : ‖Tc.wave p k (S ∩ small x) - Tc.wave p k (V ∩ small x)‖ ≤ 3/(p:ℝ)^9) :
    ‖Tc.A p (Tc.table S) k - Tc.A p (Tc.table V) k‖ ≤ 6/(p:ℝ)^9 := by
  have hdiff : Tc.A p (Tc.table S) k - Tc.A p (Tc.table V) k =
      Tc.diff p (Tc.primes p) (Tc.table S) (Tc.table V) k := by
    unfold Tc.A Tc.diff
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun q _ => (sub_mul _ _ _).symm
  have split (T : Finset ℕ) : Tc.wave p k T =
      Tc.wave p k (T ∩ small x) + Tc.wave p k (T \ small x) :=
    (sum_inter_add_sum_sdiff T (small x) _).symm
  rw [hdiff,Tc.table_diff hS hV,split S,split V,he,add_sub_add_right_eq_sub,
    norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_of_eq (by ring))

private lemma near (p x d k : ℕ) [NeZero p] (hp : 11 ≤ p) (hx : 2 ≤ x)
    (hxp : x < p) (hd : (p:ℝ)^12 ≤ 2^d)
    (hL : 1 ≤ Real.log (Tc.primes p).card) (hk : 0 < k)
    (S V : Finset ℕ) (hS : S ⊆ Tc.primes p) (hV : V ⊆ Tc.primes p)
    (he : S \ small x = V \ small x)
    (hb : block p x d ((k-1)/width p x) S = block p x d ((k-1)/width p x) V) :
    ‖Tc.B p (Tc.table S) k - Tc.B p (Tc.table V) k‖ ≤
       1/((Tc.primes p).card:ℝ)^3 := by
  obtain ⟨j,r,hr,heq⟩ := decomp p x k hk
  let a := base p x ((k-1)/width p x) j
  change k = a + r at heq
  have hs (T : Finset ℕ) : T ∩ small x ⊆ Icc 2 x := fun _ h =>
    (mem_filter.mp (mem_inter.mp h).2).1
  have ht (T : Finset ℕ) (h : T ⊆ Tc.primes p) : T ∩ small x ⊆ Tc.primes p :=
    fun _ hu => h (mem_inter.mp hu).1
  have h1 : ‖Tc.A p (Tc.table S) k - Tc.A p (Tc.table V) k‖ ≤ 6/(p:ℝ)^9 := by
    apply change_A p x k S V hS hV he
    rw [heq]
    exact TcMom.close p x d a r hp hx hd (shift p x r hp hx hxp hL hr r (by omega))
      _ _ (ht S hS) (ht V hV) (hs S) (hs V) (congrFun (congrFun hb j) false)
  have h2 : ‖Tc.A p (Tc.table S) (2*k) - Tc.A p (Tc.table V) (2*k)‖ ≤ 6/(p:ℝ)^9 := by
    apply change_A p x (2*k) S V hS hV he
    rw [heq,mul_add]
    exact TcMom.close p x d (2*a) (2*r) hp hx hd (shift p x r hp hx hxp hL hr (2*r) le_rfl)
      _ _ (ht S hS) (ht V hV) (hs S) (hs V) (congrFun (congrFun hb j) true)
  have hp' : (11:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hnp : ((Tc.primes p).card:ℝ) ≤ p := by exact_mod_cast Tc.pcard p
  have hn0 : (0:ℝ) < (Tc.primes p).card := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),Real.log_zero] at hL
    norm_num at hL
  have bound (T : Finset ℕ) (t : ℕ) : ‖Tc.A p (Tc.table T) t‖ ≤ (p:ℝ) :=
    (Tc.normA (Tc.tableSig _ _) t).trans hnp
  refine (Tc.cube (bound S k) (bound V k) (bound S (2*k)) h1 h2).trans ?_
  calc
    _ ≤ 1/(p:ℝ)^3 := by
      have h4 := pow_le_pow_left₀ (by norm_num) hp' 4
      field_simp
      linarith
    _ ≤ _ := one_div_le_one_div_of_le (pow_pos hn0 3) (pow_le_pow_left₀ hn0.le hnp 3)

end
end TcBlk

namespace TC
open Real

private lemma compare_logs {p n : ℝ} (hp : 1024 ≤ p) (hn : 0 ≤ n)
    (hb : p ≤ 4*n*log p) : 4 ≤ n ∧ 1 ≤ log n ∧ log p ≤ 5*log n := by
  have hp0 : 0 < p := by linarith
  have hs : 32 ≤ √p := by
    rw [Real.le_sqrt (by norm_num) hp0.le]
    norm_num
    exact hp
  have hs0 : 0 < √p := by linarith
  have hlog : log p ≤ 2 * √p := by
    have hu := log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hp0.le] at hu
    linarith
  have hr : √p ≤ 8*n := by
    apply le_of_mul_le_mul_right _ hs0
    nlinarith only [hb, mul_le_mul_of_nonneg_left hlog hn, Real.sq_sqrt hp0.le]
  have hn4 : 4 ≤ n := by linarith
  have hn3 : 64 ≤ n^3 := by
    have hh := pow_le_pow_left₀ (by norm_num) hn4 3
    norm_num at hh
    exact hh
  have hn5 : p ≤ n^5 := by
    have hh := pow_le_pow_left₀ hs0.le hr 2
    rw [Real.sq_sqrt hp0.le] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_right hn3 (sq_nonneg n)]
  have hl : 1 ≤ log n := by
    have hx := Real.log_le_log (by norm_num) (show (2:ℝ)^2 ≤ n by norm_num; exact hn4)
    rw [Real.log_pow] at hx
    norm_num at hx
    linarith [Real.log_two_gt_d9]
  refine ⟨hn4, hl, ?_⟩
  have hu := Real.log_le_log hp0 hn5
  rw [Real.log_pow] at hu
  norm_num at hu
  exact hu

private lemma short_cut {p : ℕ} (hp : 1024 ≤ p) (d : ℕ)
    (hd : d = ⌈20*Real.log p⌉₊) : (p:ℝ)^12 ≤ (2:ℝ)^d := by
  have hp' : (1024:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < (p:ℝ) := by linarith
  have hl : 0 < log p := log_pos (by linarith)
  have hdl : 20*log p ≤ (d:ℝ) := by rw [hd]; exact Nat.le_ceil _
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg d), hdl, hl]

private lemma block_log {p d : ℕ} (hp : 1024 ≤ p) (L : ℝ) (hL : 1 ≤ L)
    (hpL : log p ≤ 5*L) (hd : d = ⌈20*log p⌉₊) :
    log ((p:ℝ)*((p:ℝ)^18)^(64*d)) ≤ 600000*L^2 := by
  have hp' : (1024:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < (p:ℝ) := by linarith
  have hl : 0 < log p := log_pos (by linarith)
  have hdu : (d:ℝ) ≤ 101*L := by
    rw [hd]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 20*log p by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  nlinarith only [hpL, mul_le_mul hdu hpL hl.le (by linarith : 0 ≤ 101*L),
    mul_le_mul_of_nonneg_left hL (show 0 ≤ L by linarith)]

private lemma bit_budget (p n s d b : ℕ) (hp : 1024 ≤ p) (hn : 4 ≤ (n:ℝ))
    (L : ℝ) (hLn : L = log n) (hL : 1 ≤ L) (hpL : log p ≤ 5*L)
    (hd : d = ⌈20*log p⌉₊)
    (hb : b = ⌈(1/10000000:ℝ)*s/L^2⌉₊)
    (hs : 10000000*L^2 ≤ (s:ℝ)) (hsn : s ≤ n) :
    p*n*2^(n-s)*(p*(p^18)^(64*d))^b ≤ 2^n := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl2 : 0 < L^2 := pow_pos (by linarith : 0 < L) 2
  have hceil : (b:ℝ)*L^2 ≤ (1/10000000:ℝ)*s + L^2 := by
    rw [hb]
    have h := Nat.ceil_lt_add_one (show 0 ≤ (1/10000000:ℝ)*s/L^2 by positivity)
    have h' := mul_le_mul_of_nonneg_right h.le hl2.le
    rw [add_mul, div_mul_cancel₀ _ hl2.ne', one_mul] at h'
    exact h'
  have hu := mul_le_mul_of_nonneg_left (block_log hp L hL hpL hd) (Nat.cast_nonneg b)
  have hv : log p + log n + (b:ℝ) * log ((p:ℝ)*((p:ℝ)^18)^(64*d)) ≤
      (s:ℝ) * log 2 := by
    have hx : L ≤ L^2 := by nlinarith
    linarith only [hu,hceil,hs,hx,hLn,hpL,hl2,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg s)]
  suffices h : (p:ℝ)*n*2^(n-s)*((p:ℝ)*((p:ℝ)^18)^(64*d))^b ≤ (2:ℝ)^n by
    exact_mod_cast h
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Nat.cast_sub hsn]
  linarith only [hv]

private lemma estimates :
    ∃ c H : ℝ, 0 < c ∧ 0 < H ∧ ∃ p₀ : ℕ, 11 ≤ p₀ ∧
      ∀ p : ℕ, p₀ ≤ p → Nat.Prime p →
        let n := (Tc.primes p).card
        let L := Real.log n
        let d := ⌈20*Real.log p⌉₊
        let M := p*(p^18)^(64*d)
        1 ≤ L ∧ (p:ℝ)^12 ≤ (2:ℝ)^d ∧
        ∀ s : ℕ, H*L^2 ≤ (s:ℝ) → s ≤ n →
          p*n*2^(n-s)*M^⌈c*s/L^2⌉₊ ≤ 2^n := by
  refine ⟨1/10000000,10000000,by norm_num,by norm_num,1024,by decide,?_⟩
  intro p hp _ n L d M
  have hp' : (1024:ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨hn,hL,hpL⟩ := compare_logs hp' (Nat.cast_nonneg n)
    (Tc.prime_lower (p := p) (by omega))
  refine ⟨hL,short_cut hp d rfl,?_⟩
  intro s hs hsn
  exact bit_budget p n s d _ hp hn L rfl hL hpL rfl rfl hs hsn

end TC

namespace TC
open Finset

private lemma aggregate (p n : ℕ) (hn : 0 < n) (U : Finset (Finset ℕ))
    (hu : U.card = 2^n) (F : ℕ → Finset (Finset ℕ))
    (hf : ∀ x < p, p*n*(F x).card ≤ 2^n) :
    (1-1/(n:ℝ)) * (2:ℝ)^n ≤ ((U \ (Finset.range p).biUnion F).card:ℝ) := by
  let A := (range p).biUnion F
  have ha : n*A.card ≤ 2^n := by
    by_cases hp : 0 < p
    · have hb := sum_le_sum (s := range p) (fun x hx => hf x (mem_range.mp hx))
      rw [← mul_sum, sum_const, card_range, smul_eq_mul, mul_assoc] at hb
      exact le_trans (Nat.mul_le_mul_left n (card_biUnion_le))
        (Nat.le_of_mul_le_mul_left hb hp)
    · have hz : p = 0 := by omega
      simp [A, hz]
  have hb : (2:ℝ)^n ≤ ((U \ A).card:ℝ) + (A.card:ℝ) := by
    have hh : 2^n ≤ (U \ A).card + A.card := hu.symm.le.trans card_le_card_sdiff_add_card
    exact_mod_cast hh
  have hc : (A.card:ℝ) ≤ (2:ℝ)^n / n := by
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)), mul_comm]
    exact_mod_cast ha
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
  change _ ≤ ((U \ A).card:ℝ)
  linarith only [hb,hc]

end TC
namespace TC
private abbrev Hist := ℕ → ℂ
private abbrev Query := ℕ → Hist → ℕ
private abbrev Readout := ℕ → Hist → Finset ℕ

private def ends (K : Query) (h : Hist) (m : ℕ) :=
  K m h = 0 ∧ ∀ j, j < m → 0 < K j h

private def ok (p : ℕ) (K : Query) (out : Readout) :=
  (∀ i h, K i h < p) ∧
  (∀ i h g, (∀ j, j < i → h j = g j) → K i h = K i g ∧ out i h = out i g) ∧
  ∀ S ∈ (Tc.primes p).powerset, ∀ h : Hist,
    (∀ j, (∀ i, i ≤ j → 0 < K i h) →
      ‖h j - Tc.B p (Tc.table S) (K j h)‖ ≤ 1/((Tc.primes p).card:ℝ)^3) →
    ∃ m, ends K h m ∧ out m h = S

private def transcript (p : ℕ) (K : Query) (S : Finset ℕ) : Hist :=
  Nat.lt_wfRel.wf.fix fun i f =>
    Tc.B p (Tc.table S) (K i fun j => if hj : j < i then f j hj else 0)

private lemma exact_at {p : ℕ} {K : Query} {out : Readout}
    (hK : ok p K out) (S : Finset ℕ) (i : ℕ) :
    transcript p K S i = Tc.B p (Tc.table S) (K i (transcript p K S)) := by
  conv => lhs; unfold transcript; rw [WellFounded.fix_eq]
  apply congrArg (Tc.B p (Tc.table S))
  apply (hK.2.1 i _ _ ?_).1
  intro j hj
  dsimp
  rw [ite_eq_left hj]
  rfl

private lemma stop {p : ℕ} {K : Query} {out : Readout}
    (hK : ok p K out) (S : Finset ℕ) (hS : S ∈ (Tc.primes p).powerset) :
    ∃ m, ends K (transcript p K S) m ∧ out m (transcript p K S) = S := by
  apply hK.2.2 S hS
  intro j _
  rw [exact_at hK S j, sub_self,norm_zero]
  positivity

private lemma uniq {K : Query} {h : Hist} {m j : ℕ}
    (hm : ends K h m) (hj : ends K h j) : m = j := by
  rcases lt_trichotomy m j with hl|he|hr
  · exact False.elim ((hj.2 m hl).ne' hm.1)
  · exact he
  · exact False.elim ((hm.2 j hr).ne' hj.1)

end TC

namespace TC

private lemma slots {p t : ℕ} [NeZero p] (J : Finset ℕ) (h : J.card ≤ t)
    (hj : ∀ j ∈ J, j < p) :
    ∃ f : Fin t → Fin p, ∀ j ∈ J, ∃ i, (f i).val = j := by
  let e := Fintype.equivFin ↥J
  let g (j : ↥J) : Fin p := ⟨j.val, hj _ j.property⟩
  let f (i : Fin t) : Fin p :=
    if le : i.val < Fintype.card ↥J then g (e.symm ⟨i.val,le⟩) else 0
  refine ⟨f, fun j hj' => ?_⟩
  let a : ↥J := ⟨j,hj'⟩
  have he : Fintype.card ↥J ≤ t := by simpa using h
  refine ⟨⟨(e a).val,lt_of_lt_of_le (e a).isLt he⟩, ?_⟩
  change (if le : (e a).val < Fintype.card ↥J then g (e.symm ⟨(e a).val,le⟩) else (0 : Fin p)).val = j
  rw [dite_eq_left (e a).isLt, Fin.eta, Equiv.symm_apply_apply]

private lemma packing {p t : ℕ} [NeZero p] {C : Type} [Fintype C]
    (X P : Finset ℕ) (hX : X ⊆ P) (F : Finset (Finset ℕ))
    (J : Finset ℕ → Finset ℕ) (u : ℕ → Finset ℕ → C)
    (hF : ∀ S ∈ F, S ⊆ P ∧ (J S).card ≤ t ∧ ∀ j ∈ J S, j < p)
    (hi : ∀ S ∈ F, ∀ V ∈ F, S \ X = V \ X → (∀ j ∈ J S, u j S = u j V) → S = V) :
    F.card ≤ 2^(P.card-X.card) * (p * Fintype.card C)^t := by
  let φ (S : ↥F) := (slots (p:=p) (J S.val) (hF _ S.property).2.1 (hF _ S.property).2.2).choose
  let A := (P \ X).powerset
  let f (S : ↥F) : ↥A × (Fin t → Fin p × C) :=
    (⟨S.val \ X, mem_powerset.mpr (sdiff_subset_sdiff (hF _ S.property).1 (Subset.refl X))⟩,
    fun i => (φ S i, u (φ S i).val S.val))
  have inj : Function.Injective f := by
    intro S V h
    apply Subtype.ext
    apply hi S.val S.property V.val V.property
    · exact congrArg (fun z => z.1.val) h
    intro j hj
    obtain ⟨i,hi'⟩ := (slots (p:=p) (J S.val) (hF _ S.property).2.1 (hF _ S.property).2.2).choose_spec j hj
    have hz : (φ S i, u (φ S i).val S.val) = (φ V i, u (φ V i).val V.val) :=
      congrArg (fun z => z.2 i) h
    have he : (φ S i).val = j := hi'
    have hv : (φ V i).val = j := (congrArg (fun z => z.1.val) hz).symm.trans he
    have hu := congrArg Prod.snd hz
    dsimp only at hu
    rwa [he,hv] at hu
  simpa [Fintype.card_prod, Fintype.card_fun,A,card_sdiff_of_subset hX] using Fintype.card_le_of_injective f inj

end TC

namespace TC
private def visits (K : Query) (h : Hist) (m w : ℕ) : Finset ℕ :=
  (range m).image fun i => (K i h-1)/w

private lemma sameInput {p : ℕ} {K : Query} {out : Readout}
    (hK : ok p K out) (S V : Finset ℕ) (hV : V ∈ (Tc.primes p).powerset)
    (m w : ℕ) (hm : ends K (transcript p K S) m ∧ out m (transcript p K S) = S)
    (hb : ∀ k : ℕ, 0 < k → (k-1)/w ∈ visits K (transcript p K S) m w →
        ‖Tc.B p (Tc.table S) k - Tc.B p (Tc.table V) k‖ ≤ 1/((Tc.primes p).card:ℝ)^3) :
    S = V := by
  have he : ∀ j, (∀ i, i ≤ j → 0 < K i (transcript p K S)) →
      ‖transcript p K S j - Tc.B p (Tc.table V) (K j (transcript p K S))‖ ≤
        1/((Tc.primes p).card:ℝ)^3 := by
    intro j hj
    have hjm : j < m := lt_of_not_ge fun hu => (hj m hu).ne' hm.1.1
    rw [exact_at hK S j]
    exact hb _ (hj j le_rfl) (mem_image.mpr ⟨j,mem_range.mpr hjm,rfl⟩)
  obtain ⟨l,hl,hov⟩ := hK.2.2 V hV _ he
  obtain rfl := uniq hm.1 hl
  exact hm.2.symm.trans hov

private lemma block_size (p d : ℕ) :
    Fintype.card (Fin 16 → Bool → Fin d → Bool → Fin (p^18)) = (p^18)^(64*d) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  congr 1
  ring
end TC


theorem Conjectures.TriangleLogSaving.Tc01 : (open scoped Classical in
∃ c H : ℝ, 0 < c ∧ 0 < H ∧ ∃ p₀ : ℕ, 11 ≤ p₀ ∧
 ∀ p : ℕ, p₀ ≤ p → Nat.Prime p →
 let P := (Finset.range p).filter Nat.Prime
 let n : ℝ := P.card
 let L := Real.log n
 let A := fun (S : Finset ℕ) (k : ℕ) =>
   ∑ q ∈ P, (if q ∈ S then (1:ℂ) else -1) *
     Complex.exp (2*(Real.pi:ℂ)*Complex.I*k*q/p)
 let B := fun S k => (A S k)^2 * star (A S (2*k))
 let Hist := ℕ → ℂ
 let same := fun (i : ℕ) (h g : Hist) => ∀ j, j < i → h j = g j
 let endAt := fun (K : ℕ → Hist → ℕ) (h : Hist) (m : ℕ) =>
   K m h = 0 ∧ ∀ j, j < m → 0 < K j h
 let success := fun (K : ℕ → Hist → ℕ) (out : ℕ → Hist → Finset ℕ) =>
   (∀ i h, K i h < p) ∧
   (∀ i h g, same i h g → K i h = K i g ∧ out i h = out i g) ∧
   ∀ S ∈ P.powerset, ∀ h : Hist,
    (∀ j, (∀ i, i ≤ j → 0 < K i h) → ‖h j - B S (K j h)‖ ≤ 1/n^3) →
    ∃ m, endAt K h m ∧ out m h = S
 ∃ Q : ℂ → ℂ, (∀ z, ‖Q z - z‖ ≤ 1/n^3) ∧ ∀ K out, success K out →
  let good := fun (S : Finset ℕ) =>
    ∃ h : Hist, ∃ m : ℕ, endAt K h m ∧
     (∀ i, i < m → h i = Q (B S (K i h))) ∧
     ∀ x : ℕ, 2 ≤ x → x < p →
      let s : ℝ := ((Finset.Icc 2 x).filter Nat.Prime).card
      H*L^2 ≤ s →
      let w := max 1 ⌊(p:ℝ)*L/x⌋₊
      c*s/L^2 ≤ (((Finset.range m).image fun i => (K i h - 1)/w).card:ℝ)
  ∃ G : Finset (Finset ℕ), G ⊆ P.powerset ∧ (∀ S ∈ G, good S) ∧
   (1-1/n) * (2:ℝ)^P.card ≤ (G.card:ℝ)) := by
  classical
  obtain ⟨c,H,hc,hH,p₀,h₀,hest⟩ := TC.estimates
  refine ⟨c,H,hc,hH,p₀,h₀,?_⟩
  intro p hp hprime P n L A B Hist same endAt success
  have hp' : 11 ≤ p := le_trans h₀ hp
  letI : NeZero p := ⟨by omega⟩
  let N := (Tc.primes p).card
  let d := ⌈20*Real.log p⌉₊
  have hL : 1 ≤ L := (hest p hp hprime).1
  have hd : (p:ℝ)^12 ≤ 2^d := (hest p hp hprime).2.1
  have hn : 0 < N := by
    by_contra! hh
    have hn0 : n = 0 := Nat.cast_eq_zero.mpr (Nat.eq_zero_of_le_zero hh)
    rw [show L = Real.log n from rfl,hn0,Real.log_zero] at hL
    norm_num at hL
  have ha : ∀ S k, A S k = Tc.A p (Tc.table S) k := by
    intro S k
    apply Finset.sum_congr (show P = Tc.primes p from rfl)
    intro q _
    by_cases hq : q ∈ S <;> simp [Tc.table,hq,Tc.e]
  have hb : ∀ S k, B S k = Tc.B p (Tc.table S) k := by
    intro S k
    simp only [B,Tc.B,ha]
  refine ⟨id, fun z => ?_, ?_⟩
  · simp only [id_eq,sub_self,norm_zero]
    positivity
  intro K out hs good
  have hok : TC.ok p K out := by
    refine ⟨hs.1, hs.2.1, ?_⟩
    intro S hS h ht
    apply hs.2.2 S hS h
    intro j hj
    rw [hb]
    exact ht j hj
  let tr := TC.transcript p K
  let m (S : Finset ℕ) :=
    if hS : S ∈ P.powerset then (TC.stop hok S hS).choose else 0
  have hstop (S : Finset ℕ) (hS : S ∈ P.powerset) :
      TC.ends K (tr S) (m S) ∧ out (m S) (tr S) = S := by
    unfold m
    rw [dite_eq_left hS]
    exact (TC.stop hok S hS).choose_spec
  let J (x : ℕ) (S : Finset ℕ) := TC.visits K (tr S) (m S) (TcBlk.width p x)
  let s (x : ℕ) := (TcBlk.small x).card
  let F (x : ℕ) := P.powerset.filter fun S =>
    2 ≤ x ∧ H*L^2 ≤ (s x:ℝ) ∧ ((J x S).card:ℝ) < c*s x/L^2
  have hF : ∀ x < p, p*N*(F x).card ≤ 2^N := by
    intro x hx
    by_cases hz : (F x).Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hz,card_empty,mul_zero]
      exact Nat.zero_le _
    obtain ⟨U,hU⟩ := hz
    obtain ⟨hx2,hsx,_⟩ := (mem_filter.mp hU).2
    have hsub : TcBlk.small x ⊆ Tc.primes p := by
      intro q hq
      obtain ⟨hi,hq'⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp hi).2 hx),hq'⟩
    let t := ⌈c*s x/L^2⌉₊
    have hbound := TC.packing (p:=p) (t:=t) _ _ hsub (F x) (J x) (fun b S => TcBlk.block p x d b S)
    have hcount : (F x).card ≤ 2^(N-s x) * (p*(p^18)^(64*d))^t := by
      rw [← TC.block_size p d]
      apply hbound
      · intro S hS
        obtain ⟨hSP,_,_,hlt⟩ := mem_filter.mp hS
        refine ⟨mem_powerset.mp hSP,?_,?_⟩
        · exact_mod_cast (le_trans hlt.le (Nat.le_ceil _))
        intro j hj
        obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) (hok.1 i _)
      · intro S hS V hV he hj
        have hSP := (mem_filter.mp hS).1
        have hVP := (mem_filter.mp hV).1
        apply TC.sameInput hok S V hVP (m S) (TcBlk.width p x) (hstop S hSP)
        intro k hk hk'
        exact TcBlk.near p x d k hp' hx2 hx hd hL hk S V (mem_powerset.mp hSP)
          (mem_powerset.mp hVP) he (hj _ hk')
    apply le_trans (Nat.mul_le_mul_left (p*N) hcount)
    rw [← mul_assoc]
    exact (hest p hp hprime).2.2 (s x) hsx (card_le_card hsub)
  refine ⟨P.powerset \ (range p).biUnion F,sdiff_subset,?_,?_⟩
  · intro S hS
    obtain ⟨hSP,hnn⟩ := mem_sdiff.mp hS
    refine ⟨tr S,m S,(hstop S hSP).1,?_,?_⟩
    · intro i _
      rw [hb]
      exact TC.exact_at hok S i
    intro x hx hxp s' hs' w
    change c*s x/L^2 ≤ ((J x S).card:ℝ)
    exact le_of_not_gt fun hlt => hnn (mem_biUnion.mpr
      ⟨x,mem_range.mpr hxp,mem_filter.mpr ⟨hSP,hx,hs',hlt⟩⟩)
  · exact TC.aggregate p N hn _ (card_powerset P) F hF
