import Mathlib

/-!
Counterexample for TR03.

Use a short positive integer combination of log 2 and log 3 with
signed coefficients to place many nodes inside each of a long string
of consecutive intervals of length log 2. A single phase alternates
their signs. Absolute values of the barycentric interpolation weights
then cancel as many Taylor coefficients as there are nodes minus one.

The same irrational flow takes every starting pair of angles within
an arbitrarily small transverse error of the target. Rounding the
hitting time to an integer introduces a bounded imaginary displacement
already covered by the Taylor estimate. The hitting bound is uniform
over starting angles. Taking a sufficiently high convolution power
amplifies the saving and accommodates that bound in the time horizon.
-/
noncomputable section
namespace TR
open Finset
open scoped ComplexConjugate

/-! Interpolation on an increasing list gives positive weights whose
alternating sum annihilates all monomials below the last degree. -/
variable {m i k : ℕ} {v : ℕ → ℝ}

def mass (m : ℕ) (v : ℕ → ℝ) (i : ℕ) :=
  (∏ j ∈ (range (m+1)).erase i, |v j - v i|)⁻¹

lemma mass_pos (hv : StrictMono v) (m i : ℕ) : 0 < mass m v i := by
  apply inv_pos.mpr
  refine prod_pos fun j hj => abs_pos.mpr (sub_ne_zero.mpr ?_)
  exact hv.injective.ne (mem_erase.mp hj).1

lemma sign_prod (hv : StrictMono v) (hi : i ∈ range (m+1)) :
    (∏ j ∈ (range (m+1)).erase i, (-v i - -v j))⁻¹ = mass m v i * (-1)^i := by
  have ht : (((range (m+1)).erase i).filter (fun j => j < i)) = range i := by
    ext j
    simp only [mem_filter,mem_erase,mem_range]
    have := mem_range.mp hi
    omega
  have he (j) (hj : j ∈ (range (m+1)).erase i) :
      -v i - -v j = |v j - v i| * (if j < i then (-1:ℝ) else 1) := by
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
    · rw [ite_eq_left h,abs_of_neg (sub_neg.mpr (hv h))]
      ring
    · rw [ite_eq_right h.not_gt,abs_of_pos (sub_pos.mpr (hv h))]
      ring
  rw [prod_congr rfl he,prod_mul_distrib,← prod_filter,ht,prod_const,card_range,
    mul_inv,←inv_pow]
  simp [mass]

lemma moments (hv : StrictMono v) (hk : k < m) :
    (∑ i ∈ range (m+1), mass m v i * (-1)^i * (v i)^k) = 0 := by
  have hinj : Set.InjOn (fun i => -v i) (range (m+1) : Set ℕ) :=
    fun i _ j _ he => hv.injective (neg_injective he)
  have h := Lagrange.coeff_eq_sum (P:=(Polynomial.X : Polynomial ℝ)^k) hinj
    (by rw [Polynomial.degree_X_pow,card_range]; exact_mod_cast (show k < m+1 by omega))
  rw [card_range,Nat.add_sub_cancel,Polynomial.coeff_X_pow,ite_eq_right hk.ne'] at h
  apply mul_left_cancel₀ (show (-1:ℝ)^k ≠ 0 by positivity)
  rw [mul_zero,mul_sum,h]
  apply sum_congr rfl
  intro i hi
  rw [Polynomial.eval_pow,Polynomial.eval_X,div_eq_mul_inv,sign_prod hv hi]
  ring

lemma weights (hv : StrictMono v) (m : ℕ) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i ∈ range (m+1), w i) = 1 ∧
      ∀ k < m, (∑ i ∈ range (m+1), w i * (-1)^i * (v i)^k) = 0 := by
  let D := ∑ i ∈ range (m+1), mass m v i
  have hd : 0 < D := sum_pos (fun i _ => mass_pos hv m i) ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨fun i => mass m v i / D, fun i => (div_pos (mass_pos hv m i) hd).le,?_,?_⟩
  · rw [← sum_div]; exact div_self hd.ne'
  · intro k hk
    simp only [div_mul_eq_mul_div,← sum_div,moments hv hk,zero_div]

def trunc (m : ℕ) (z : ℂ) := ∑ k ∈ range m, z^k / k.factorial

lemma cancel {w : ℕ → ℝ} (hw : ∀ k < m, (∑ i ∈ range (m+1), w i * (-1)^i * (v i)^k) = 0)
    (z : ℂ) :
    (∑ i ∈ range (m+1), (w i:ℂ) * (-1)^i * trunc m (z*v i)) = 0 := by
  simp only [trunc,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  have h := congrArg (fun r : ℝ => (r:ℂ)) (hw k (mem_range.mp hk))
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_zero] at h
  calc
    _ = (z^k / k.factorial) * ∑ i ∈ range (m+1), (w i:ℂ)*(-1)^i*(v i:ℂ)^k := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h,mul_zero]

lemma tail {z : ℂ} (h : 2*‖z‖ ≤ m) :
    ‖Complex.exp z - trunc m z‖ ≤ 2*Real.exp (2*‖z‖) / 2^m := by
  have hx : ‖z‖ / (m.succ:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  refine (Complex.exp_bound' hx).trans ?_
  have ht := Real.pow_div_factorial_le_exp _ (by positivity : (0:ℝ) ≤ 2*‖z‖) m
  rw [mul_pow] at ht
  rw [le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2) using 1
  ring

end TR
end


noncomputable section
namespace TR
open Finset
open scoped ComplexConjugate

def l := Real.log 2
def r := Real.log 3
lemma lp : 0 < l := Real.log_pos (by norm_num)
lemma rp : 0 < r := Real.log_pos (by norm_num)
lemma lu : l ≤ 1 := by unfold l; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
lemma ru : r ≤ 2 := by unfold r; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

lemma unequal {a b : ℤ} (hb : 0 < b) : (b:ℝ)*r ≠ a*l := by
  intro he
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have ha' := pos_of_mul_pos_left (show 0 < (a:ℝ)*l by rw [← he]; exact mul_pos hb' rp) lp.le
  have ha : 0 < a := by exact_mod_cast ha'
  have hh : (b.toNat:ℝ)*Real.log 3 = (a.toNat:ℝ)*Real.log 2 := by
    rw [← Int.cast_natCast,← Int.cast_natCast (R:=ℝ) a.toNat,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le]
    exact he
  rw [← Real.log_pow,← Real.log_pow] at hh
  have hn : (3:ℕ)^b.toNat = 2^a.toNat := by
    have ht := congrArg Real.exp hh
    rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at ht
    exact_mod_cast ht
  have hd : 3 ∣ 2^a.toNat := hn ▸ dvd_pow_self 3 (by omega : b.toNat ≠ 0)
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

def drift (u v : ℤ) := (u:ℝ)*l+(v:ℝ)*r

lemma tiny {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : ℤ, v ≠ 0 ∧ 0 < drift u v ∧ drift u v < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (l/ε)
  have hm' := (div_lt_iff₀ hε).mp hm
  have hm0 : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) from (div_pos lp hε).trans hm)
  obtain ⟨a,b,hb,_,h⟩ := Real.exists_int_int_abs_mul_sub_le (r/l) hm0
  have h1 : |(b:ℝ)*r-a*l| < ε := by
    have hx := mul_le_mul_of_nonneg_right h lp.le
    rw [← abs_of_pos lp,← abs_mul] at hx
    simp only [abs_of_pos lp] at hx
    rw [show ((b:ℝ)*(r/l)-a)*l = b*r-a*l by have := lp;field_simp] at hx
    apply hx.trans_lt
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  rcases lt_or_gt_of_ne (unequal (a:=a) hb) with h2|h2
  · exact ⟨a,-b,by omega,by unfold drift;push_cast;linarith,
      by unfold drift;push_cast;linarith [(abs_lt.mp h1).1]⟩
  · exact ⟨-a,b,hb.ne',by unfold drift;push_cast;linarith,
      by unfold drift;push_cast;linarith [(abs_lt.mp h1).2]⟩

abbrev Pt := ℕ × ℕ
def val (t : Pt) := 2^t.1 * 3^t.2
def freq (t : Pt) := (t.1:ℝ)*l + (t.2:ℝ)*r
def pt (K T : ℕ) (u v : ℤ) (i : ℕ) : Pt :=
  (((T:ℤ)+u*(i % K:ℕ)).toNat+i/K, ((T:ℤ)+v*(i % K:ℕ)).toNat)

variable {K T : ℕ} {u v : ℤ}
lemma digit_bounds (hk : 0 < K) (hu : u.natAbs*K ≤ T) (i : ℕ) :
    0 ≤ (T:ℤ)+u*(i % K:ℕ) ∧ (T:ℤ)+u*(i % K:ℕ) ≤ 2*T := by
  have ht : u.natAbs*(i % K) ≤ T := (Nat.mul_le_mul_left _ (Nat.mod_lt i hk).le).trans hu
  have he : |u| *((i % K:ℕ):ℤ) ≤ T := by rw [← Int.natCast_natAbs]; exact_mod_cast ht
  have hv := mul_le_mul_of_nonneg_right (le_abs_self u) (Int.natCast_nonneg (i % K))
  have hw := mul_le_mul_of_nonneg_right (neg_le_abs u) (Int.natCast_nonneg (i % K))
  constructor <;> nlinarith

lemma digit_real (hk : 0 < K) (hu : u.natAbs*K ≤ T) (i : ℕ) :
    (((T:ℤ)+u*(i % K:ℕ)).toNat : ℝ) = T+(u:ℝ)*(i % K:ℕ) := by
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (digit_bounds hk hu i).1]
  push_cast
  rfl

lemma freq_eq (hk : 0 < K) (hu : u.natAbs*K ≤ T) (hv : v.natAbs*K ≤ T) (i : ℕ) :
    freq (pt K T u v i) = (T:ℝ)*(l+r)+(i/K:ℕ)*l + (i % K:ℕ)*drift u v := by
  simp only [pt,freq,Nat.cast_add,digit_real hk hu,digit_real hk hv,drift]
  ring

lemma increasing (hk : 0 < K) (hu : u.natAbs*K ≤ T) (hv : v.natAbs*K ≤ T)
    (hp : 0 < drift u v) (hs : (K:ℝ)*drift u v < l) :
    StrictMono (fun i => freq (pt K T u v i)) := by
  intro i j hij
  dsimp only
  rw [freq_eq hk hu hv,freq_eq hk hu hv]
  rcases (show i/K ≤ j/K from Nat.div_le_div_right hij.le).eq_or_lt with he|he
  · have hh : i % K < j % K := by
      have hi := Nat.div_add_mod i K
      rw [he] at hi
      have := Nat.div_add_mod j K
      omega
    rw [he]
    gcongr
  · have hh : ((i/K:ℕ):ℝ)+1 ≤ (j/K:ℕ) := by exact_mod_cast he
    have hi : ((i % K:ℕ):ℝ) < K := by exact_mod_cast Nat.mod_lt i hk
    nlinarith [mul_le_mul_of_nonneg_right hh lp.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (j % K)) hp.le]

lemma pt_bound (hk : 0 < K) (hu : u.natAbs*K ≤ T) (hv : v.natAbs*K ≤ T)
    {i : ℕ} (hi : i ≤ K*T) :
    (pt K T u v i).1 ≤ 3*T ∧ (pt K T u v i).2 ≤ 2*T := by
  have hi' : i/K ≤ T := (Nat.div_le_div_right hi).trans (by rw [Nat.mul_div_cancel_left _ hk])
  have := (digit_bounds hk hu i).2
  have := (digit_bounds hk hv i).2
  simp only [pt]
  omega

lemma val_bound {t : Pt} (h : t.1 ≤ 3*T ∧ t.2 ≤ 2*T) :
    val t ≤ 2^(10*T) := by
  calc
    _ ≤ 2^(3*T) * (2^2)^(2*T) := by unfold val; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h.1) ((Nat.pow_le_pow_left (by decide) _).trans (Nat.pow_le_pow_right (by decide) h.2))
    _ ≤ _ := by
      rw [←pow_mul,←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

lemma freq_bound {t : Pt} (h : t.1 ≤ 3*T ∧ t.2 ≤ 2*T) :
    0 ≤ freq t ∧ freq t ≤ 7*T := by
  have h1 : (t.1:ℝ) ≤ 3*T := by exact_mod_cast h.1
  have h2 : (t.2:ℝ) ≤ 2*T := by exact_mod_cast h.2
  unfold freq
  constructor
  · have := lp; have := rp; positivity
  · nlinarith [mul_le_mul_of_nonneg_left lu (Nat.cast_nonneg (α:=ℝ) t.1),
      mul_le_mul_of_nonneg_left ru (Nat.cast_nonneg (α:=ℝ) t.2)]

def cis (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
@[simp] lemma cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis,Complex.ofReal_add,mul_add,Complex.exp_add]
lemma cis_pi (i : ℕ) : cis (i*Real.pi) = (-1:ℂ)^i := by
  unfold cis
  rw [show Complex.I * ((i*Real.pi:ℝ):ℂ) = i*((Real.pi:ℂ)*Complex.I) by push_cast;ring,
    Complex.exp_nat_mul,Complex.exp_pi_mul_I]

lemma alternating (hk : 0 < K) (hev : Even K) (hv : v.natAbs*K ≤ T) (hv' : v ≠ 0) (i : ℕ) :
    cis ((pt K T u v i).2*(Real.pi/v)) = cis (T*(Real.pi/v)) * (-1:ℂ)^i := by
  have hn : (v:ℝ) ≠ 0 := by exact_mod_cast hv'
  simp only [pt,digit_real hk hv,add_mul]
  rw [show (v:ℝ)*(i % K:ℕ)*(Real.pi/v) = (i % K:ℕ)*Real.pi by field_simp,cis_add,cis_pi]
  congr 1
  have he := congrArg (fun n => (-1:ℂ)^n) (Nat.mod_add_div i K)
  simp only [pow_add,pow_mul,hev.neg_one_pow,one_pow,mul_one] at he
  exact he

end TR
end


noncomputable section
namespace TR
open Finset
open scoped ComplexConjugate

def tau := 2 * Real.pi
lemma tau_pos : 0 < tau := by unfold tau; positivity

lemma reduce_angle (x : ℝ) (hp : 0 < tau := tau_pos) :
    ∃ m : ℤ, |x-tau*m| ≤ tau := by
  refine ⟨round (x/tau),?_⟩
  have he := mul_le_mul_of_nonneg_left (abs_sub_round (x/tau)) hp.le
  rw [← abs_of_pos hp,← abs_mul] at he
  simp only [abs_of_pos hp, mul_sub,mul_div_cancel₀ _ hp.ne'] at he
  linarith

lemma nearest (x : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ k : ℤ, |x+d*k| ≤ d ∧ |(k:ℝ)| ≤ |x|/d+1 := by
  let k := round (-x/d)
  have ha : |-x/d-k| ≤ 1/2 := abs_sub_round _
  have he := mul_le_mul_of_nonneg_left ha hd.le
  rw [← abs_of_pos hd,← abs_mul] at he
  simp only [abs_of_pos hd,mul_sub,mul_div_cancel₀ _ hd.ne'] at he
  rw [show -x-d*k = -(x+d*k) by ring,abs_neg] at he
  refine ⟨k,by linarith,?_⟩
  have hh := abs_sub_abs_le_abs_sub (k:ℝ) (-x/d)
  rw [abs_sub_comm,abs_div,abs_neg,abs_of_pos hd] at hh
  linarith

lemma hit {ε : ℝ} (he : 0 < ε) (f : ℝ) :
    ∃ H : ℕ, ∀ θ φ : ℝ, ∃ t e : ℝ, ∃ m n : ℤ, |t|+1 ≤ H ∧ |e| ≤ ε ∧
      θ+t*l=tau*m ∧ φ+t*r=f+tau*n+e := by
  have hl := lp
  have hp := tau_pos
  obtain ⟨u,v,_,h0,h1⟩ := tiny (show 0 < ε*l/tau by positivity)
  let d := tau*drift u v/l
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < ε := by
    rw [lt_div_iff₀ hp] at h1
    unfold d
    rw [div_lt_iff₀ hl]
    linarith
  obtain ⟨H,hH⟩ := exists_nat_gt (tau/l+tau*|(v:ℝ)| *(tau/d+1)/l + 1)
  refine ⟨H,fun θ φ => ?_⟩
  obtain ⟨a,ha⟩ := reduce_angle θ
  let t₀ := -(θ-tau*a)/l
  obtain ⟨b,hb⟩ := reduce_angle (φ+t₀*r-f)
  obtain ⟨k,hk,hk'⟩ := nearest (φ+t₀*r-f-tau*b) hd
  refine ⟨t₀+tau*v*k/l,_,a+v*k,b-u*k,?_,hk.trans hd'.le,?_,?_⟩
  · apply le_trans _ hH.le
    refine add_le_add_left ((abs_add_le _ _).trans ?_) _
    unfold t₀
    rw [abs_div,abs_neg,abs_of_pos hl,abs_div,abs_of_pos hl,abs_mul,abs_mul,abs_of_pos hp]
    have hk0 : |(k:ℝ)| ≤ tau/d+1 := hk'.trans (by gcongr)
    gcongr
  · unfold t₀
    push_cast
    field_simp
    ring
  · unfold d drift
    push_cast
    field_simp
    ring

lemma aligned {ε : ℝ} (he : 0 < ε) (f : ℝ) :
    ∃ J : ℕ, ∀ θ φ : ℝ, ∃ j ≤ J, ∃ s e : ℝ, ∃ m n : ℤ, |s| ≤ 1 ∧ |e| ≤ ε ∧
      θ+(j:ℝ)*l=tau*m+s*l ∧ φ+j*r=f+tau*n+s*r+e := by
  obtain ⟨H,hH⟩ := hit he f
  refine ⟨2*H,fun θ φ => ?_⟩
  obtain ⟨t,e,m,n,ht,he',hθ,hφ⟩ := hH (θ+H*l) (φ+H*r)
  have ha := abs_sub_round t
  have hc : 0 ≤ (H:ℝ)+round t := by linarith [(abs_le.mp ha).2,neg_le_abs t]
  have hc' : (H:ℝ)+round t ≤ 2*H := by linarith [(abs_le.mp ha).1,le_abs_self t]
  let j := ((H:ℤ)+round t).toNat
  have hj : (j:ℝ) = H+round t := by
    unfold j
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast hc)]
    push_cast
    rfl
  refine ⟨j,by exact_mod_cast (hj.le.trans hc'),(round t:ℝ)-t,e,m,n,?_,he',?_,?_⟩
  · rw [abs_sub_comm];linarith
  · rw [hj]; linarith
  · rw [hj]; linarith

end TR
end


noncomputable section
namespace TR
open Finset
open scoped ComplexConjugate

def entry (θ φ : ℝ) (j : ℕ) (x : ℝ) (t : Pt) :=
  Complex.exp (Complex.I * ((t.1*θ+t.2*φ:ℝ) : ℂ) +
    ((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1 * 3^t.2))

lemma entry_simple (θ φ : ℝ) (j : ℕ) (x : ℝ) (t : Pt) :
    entry θ φ j x t = Complex.exp (Complex.I * ((t.1*θ+t.2*φ:ℝ):ℂ) +
      ((x:ℂ)+Complex.I*j)*freq t) := by
  rw [entry,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  rfl

lemma cis_full (m : ℤ) : cis (tau*m) = 1 := by
  unfold cis tau
  rw [show Complex.I * ((2*Real.pi*m:ℝ):ℂ) = m*(2*(Real.pi:ℂ)*Complex.I) by push_cast;ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

variable {K T j : ℕ} {u v m n : ℤ} {θ φ s f e : ℝ}

lemma aligned_entry (hθ : θ+j*l=tau*m+s*l) (hφ : φ+j*r=f+tau*n+s*r+e)
    (x : ℝ) (t : Pt) :
    entry θ φ j x t = cis (t.2*f)*cis (t.2*e)*
      Complex.exp (((x:ℂ)+Complex.I*s)*freq t) := by
  have ha : t.1*θ+t.2*φ+j*freq t =
      tau*((t.1*m+t.2*n:ℤ):ℝ)+t.2*f+t.2*e+s*freq t := by
    unfold freq
    push_cast
    linear_combination (t.1:ℝ)*hθ+(t.2:ℝ)*hφ
  have h1 : entry θ φ j x t = cis (t.1*θ+t.2*φ+j*freq t) * Complex.exp (x*freq t:ℝ) := by
    rw [entry_simple,cis,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1,ha,cis_add,cis_add,cis_add,cis_full,one_mul,mul_assoc _ (cis (s*freq t)),
    show cis (s*freq t)=Complex.exp (Complex.I*((s*freq t:ℝ):ℂ)) from rfl,← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma z_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hs : |s| ≤ 1) :
    ‖(x:ℂ)+Complex.I*s‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx]
  linarith

def B (T : ℕ) : ℕ := 2^(10*T)
def tol (A : ℝ) (T : ℕ) : ℝ := 1 / (4*(B T:ℝ)^A)
lemma Bpos (T : ℕ) : 0 < B T := by unfold B; positivity
lemma tpos (A : ℝ) (T : ℕ) : 0 < tol A T := by unfold tol; have := Bpos T; positivity

lemma choose_K (A : ℝ) :
    ∃ K : ℕ, 28 ≤ K ∧ Even K ∧ Real.log 8 + 28 + 10*l*A < K*l := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((Real.log 8 + 28 + 10*l*A)/l)
  refine ⟨2*(k+14),by omega,even_two_mul _,?_⟩
  rw [div_lt_iff₀ lp] at hk
  have ht : (k:ℝ) ≤ ((2*(k+14):ℕ):ℝ) := by exact_mod_cast (show k ≤ 2*(k+14) by omega)
  exact hk.trans_le (mul_le_mul_of_nonneg_right ht lp.le)

variable {A : ℝ}
lemma taylor_tol (ht : 1 ≤ T) (hk : Real.log 8 + 28 + 10*l*A < K*l) :
    2*Real.exp (28*T) / 2^(K*T) ≤ tol A T := by
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have h : Real.log 8 + 28*T + Real.log (B T:ℝ)*A ≤ Real.log ((2:ℝ)^(K*T)) := by
    unfold B
    push_cast
    rw [Real.log_pow,Real.log_pow]
    push_cast
    unfold l at hk
    nlinarith [mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α:=ℝ) T),
      Real.log_pos (show (1:ℝ)<8 by norm_num)]
  have hb : 0 < (B T:ℝ) := by exact_mod_cast Bpos T
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<8),
     ← Real.rpow_def_of_pos hb,Real.exp_log (by positivity)] at he
  rw [tol,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def eta (A : ℝ) (T : ℕ) := tol A T / ((2*T+1)*Real.exp (14*T))
lemma eta_pos (A : ℝ) (T : ℕ) : 0 < eta A T := by
  have := tpos A T
  unfold eta
  positivity

lemma point_error (ht : 1 ≤ T) (hk : 28 ≤ K)
    (hs : Real.log 8 + 28 + 10*l*A < K*l)
    (he : |e| ≤ eta A T) {t : Pt} (hp : t.1 ≤ 3*T ∧ t.2 ≤ 2*T)
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖cis (t.2*e)*Complex.exp (z*freq t)-trunc (K*T) (z*freq t)‖ ≤ 2*tol A T := by
  have hF := freq_bound hp
  have hθ : ‖z*freq t‖ ≤ 14*T := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hF.1]
    nlinarith [mul_le_mul_of_nonneg_right hz hF.1,hF.2]
  have hk' : (28:ℝ) ≤ K := by exact_mod_cast hk
  have hs' : 2*‖z*freq t‖ ≤ ((K*T:ℕ):ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) T]
  have h1 : ‖Complex.exp (z*freq t)-trunc (K*T) (z*freq t)‖ ≤ tol A T := by
    refine (tail hs').trans (le_trans ?_ (taylor_tol ht hs))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith)) (by norm_num)) (by positivity)
  have h2 : ‖cis (t.2*e)-1‖ ≤ (2*T+1)*|e| := by
    apply (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(t.2:ℝ)*e)).trans
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hx : (t.2:ℝ) ≤ 2*T := by exact_mod_cast hp.2
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h3 := (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hθ)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (z*freq t)) _).trans ?_
  rw [← sub_one_mul,norm_mul,two_mul]
  refine add_le_add ((mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans ?_) h1
  rw [eta,le_div_iff₀ (by positivity)] at he
  linarith

def reading (m : ℕ) (w : ℕ → ℝ) (p : ℕ → Pt) (θ φ : ℝ) (j : ℕ) (x : ℝ) :=
  ∑ i ∈ range (m+1), (w i:ℂ)*entry θ φ j x (p i)

lemma read_small (ht : 1 ≤ T) (hk : 28 ≤ K) (hev : Even K)
    (hc : Real.log 8 + 28 + 10*l*A < K*l)
    (hu : u.natAbs*K ≤ T) (hv : v.natAbs*K ≤ T) (hv' : v ≠ 0)
    {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i ∈ range (K*T+1), w i = 1)
    (hm : ∀ k < K*T, ∑ i ∈ range (K*T+1), w i * (-1)^i * freq (pt K T u v i)^k = 0)
    (hθ : θ+j*l=tau*m+s*l) (hφ : φ+j*r=Real.pi/v+tau*n+s*r+e)
    (he : |e| ≤ eta A T) (hs : |s| ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ‖reading (K*T) w (pt K T u v) θ φ j x‖ ≤ 2*tol A T := by
  let z := (x:ℂ)+Complex.I*s
  let g := cis (T*(Real.pi/v))
  let p := pt K T u v
  have hk0 : 0 < K := by omega
  have ht0 := cancel (v:=fun i => freq (p i)) hm z
  have eq : reading (K*T) w p θ φ j x =
      ∑ i ∈ range (K*T+1), (w i:ℂ)*g*(-1)^i *
        (cis ((p i).2*e)*Complex.exp (z*freq (p i))-trunc (K*T) (z*freq (p i))) := by
    have h0 := congrArg (fun a : ℂ => g*a) ht0
    simp only [mul_zero,mul_sum] at h0
    rw [← sub_zero (reading ..),← h0, reading,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [aligned_entry hθ hφ,alternating hk0 hev hv hv']
    unfold z g p
    ring
  rw [eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (K*T+1), w i*(2*tol A T) := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i),
        show ‖g‖=1 from cis_norm _,norm_pow,norm_neg,norm_one,one_pow,mul_one,mul_one]
      exact mul_le_mul_of_nonneg_left (point_error ht hk hc he
        (pt_bound hk0 hu hv (Nat.le_of_lt_succ (mem_range.mp hi))) (z_bound hx hx' hs)) (hw i)
    _ = _ := by rw [← sum_mul,hw1,one_mul]

end TR
end


noncomputable section
namespace TR
open Finset
open scoped ComplexConjugate

/-! Push the product probability measure through addition of the two
exponents. This takes powers of the test sum without introducing any
new primes. -/
def S (N : ℕ) := (range (N+1) ×ˢ range (N+1)).filter fun t => 2^t.1 * 3^t.2 ≤ N
def cloud (p : ℕ → Pt) {m d : ℕ} (a : Fin d → Fin (m+1)) : Pt :=
   (∑ i, (p (a i)).1, ∑ i, (p (a i)).2)
def prob (w : ℕ → ℝ) {m d : ℕ} (a : Fin d → Fin (m+1)) := ∏ i, w (a i)
def power (m d : ℕ) (w : ℕ → ℝ) (p : ℕ → Pt) (t : Pt) :=
  ∑ a : Fin d → Fin (m+1), if cloud p a = t then prob w a else 0

variable {p : ℕ → Pt} {m d N : ℕ} {w : ℕ → ℝ}

lemma inside {t : Pt} (ht : val t ≤ N) : t ∈ S N := by
  have h1 : t.1 < 2^t.1 := Nat.lt_two_pow_self
  have h2 : t.2 < 3^t.2 := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  have ht1 : t.1 < val t := h1.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have ht2 : t.2 < val t := h2.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,ht⟩

lemma cloud_ok (hp : ∀ i ≤ m, val (p i) ≤ N) (a : Fin d → Fin (m+1)) :
    cloud p a ∈ S (N^d) := by
  apply inside
  simp only [val,cloud,← Finset.prod_pow_eq_pow_sum, ← prod_mul_distrib]
  calc
    _ ≤ ∏ _i : Fin d, N := by
      exact prod_le_prod fun i _ => hp _ (Nat.le_of_lt_succ (a i).isLt)
    _ = _ := by simp

lemma cloud_entry (p : ℕ → Pt) (a : Fin d → Fin (m+1)) (θ φ : ℝ) (j : ℕ) (x : ℝ) :
    entry θ φ j x (cloud p a) = ∏ i, entry θ φ j x (p (a i)) := by
  simp only [entry_simple,freq,cloud,← Complex.exp_sum,Nat.cast_sum,
    sum_mul,← sum_add_distrib,Complex.ofReal_sum,mul_sum]

lemma power_nonneg (hw : ∀ i, 0 ≤ w i) (p : ℕ → Pt) (t : Pt) : 0 ≤ power m d w p t := by
  refine sum_nonneg fun a _ => ?_
  split
  · exact prod_nonneg (fun i _ => hw _)
  · exact le_rfl

lemma pow_sum {R : Type} [CommSemiring R] (m d : ℕ) (g : ℕ → R) :
    (∑ i ∈ range (m+1), g i)^d =
      ∑ a : Fin d → Fin (m+1), ∏ i : Fin d, g (a i) := by
  rw [← Fintype.prod_sum (fun (_i : Fin d) (k : Fin (m+1)) => g k)]
  simp [Fin.sum_univ_eq_sum_range]

lemma power_total (d : ℕ) (hp : ∀ i ≤ m, val (p i) ≤ N)
    (hw : (∑ i ∈ range (m+1), w i) = 1) :
    (∑ t ∈ S (N^d), power m d w p t) = 1 := by
  unfold power
  rw [sum_comm, ← one_pow (M:=ℝ) d,← hw,pow_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq,ite_eq_left (cloud_ok hp a)]
  rfl

lemma power_read (w : ℕ → ℝ) (d : ℕ) (hp : ∀ i ≤ m, val (p i) ≤ N)
    (θ φ : ℝ) (j : ℕ) (x : ℝ) :
    (∑ t ∈ S (N^d), (power m d w p t : ℂ)*entry θ φ j x t) =
    (reading m w p θ φ j x)^d := by
  simp only [power,Complex.ofReal_sum,sum_mul]
  rw [sum_comm,reading,pow_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul]
  rw [sum_ite_eq,ite_eq_left (cloud_ok hp a),cloud_entry,prob,Complex.ofReal_prod,prod_mul_distrib]

lemma amplified {A C : ℝ} {T d : ℕ} (hc : 0 < C) (hd : C < 2^d) :
    (2*tol A T)^d < 1/(C*(((B T)^d:ℕ):ℝ)^A) := by
  have hb : 0 < (B T:ℝ) := by exact_mod_cast Bpos T
  have ht : (((B T)^d:ℕ):ℝ)^A = ((B T:ℝ)^A)^d := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul hb.le,← Real.rpow_mul_natCast hb.le,mul_comm (d:ℝ)]
  rw [ht,show 2*tol A T = 1/(2*(B T:ℝ)^A) by unfold tol;ring,div_pow,one_pow,mul_pow]
  exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_right hd (by positivity))

theorem counter (A C : ℝ) (hc : 0 < C) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ w : Pt → ℝ, (∀ t ∈ S N, 0 ≤ w t) ∧
    (∑ t ∈ S N, w t) = 1 ∧ ∀ θ φ : ℝ, ∃ j ≤ N^3,
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        ‖∑ t ∈ S N, (w t:ℂ)*entry θ φ j x t‖ < 1/(C*(N:ℝ)^A) := by
  obtain ⟨K,hk,hev,hcK⟩ := choose_K A
  have hk0 : 0 < K := by omega
  have hk' : 0 < (K:ℝ) := by positivity
  obtain ⟨u,v,hv0,h0,h1⟩ := tiny (div_pos lp hk')
  rw [lt_div_iff₀ hk',mul_comm] at h1
  let T := u.natAbs*K + v.natAbs*K + 1
  have ht : 1 ≤ T := by unfold T;omega
  have hu : u.natAbs*K ≤ T := by unfold T;omega
  have hv : v.natAbs*K ≤ T := by unfold T;omega
  let p := pt K T u v
  obtain ⟨w,hw,hw1,hwm⟩ := weights (increasing hk0 hu hv h0 h1) (K*T)
  obtain ⟨J,hJ⟩ := aligned (eta_pos A T) (Real.pi/v)
  obtain ⟨D,hD⟩ := exists_nat_gt C
  let d := J+D+1
  have hd0 : 0 < d := by unfold d;omega
  have hcd : C < (2:ℝ)^d := hD.trans (by
    exact_mod_cast (lt_of_le_of_lt (by unfold d;omega : D ≤ d) Nat.lt_two_pow_self))
  have hb : 2 ≤ B T := by
    unfold B
    exact le_trans (by decide : (2:ℕ) ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hn : 2 ≤ (B T)^d := le_trans (by simpa only [pow_one] using hb : 2 ≤ (B T)^1)
    (Nat.pow_le_pow_right (by omega) hd0)
  have hjn : J ≤ ((B T)^d)^3 := by
    have hjd : J ≤ d := by unfold d;omega
    exact hjd.trans (Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hb _).trans
      (le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right (by omega) (by decide)))))
  have hp (i) (hi : i ≤ K*T) : val (p i) ≤ B T := val_bound (pt_bound hk0 hu hv hi)
  refine ⟨(B T)^d,hn,power (K*T) d w p,fun _ _ => power_nonneg hw _ _,
    power_total d hp hw1,fun θ φ => ?_⟩
  obtain ⟨j,hj,s,e,m,n,hs,he,hθ,hφ⟩ := hJ θ φ
  refine ⟨j,hj.trans hjn,fun x hx hx' => ?_⟩
  rw [power_read w d hp,norm_pow]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _)
    (read_small ht hk hev hcK hu hv hv0 hw hw1 hwm hθ hφ he hs x hx hx') d)
    (amplified hc hcd)



end TR
end




theorem Conjectures.Cuts.Refute6c0abcb1fb46c0c55bb79a8d : ¬ (open scoped Classical in
∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
 let S := (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter fun t =>
   2^t.1 * 3^t.2 ≤ N
 ∀ u : ℕ × ℕ → ℝ, (∀ t ∈ S, 0 ≤ u t) → (∑ t ∈ S, u t) = 1 →
 ∃ θ φ : ℝ, ∀ j : ℕ, j ≤ N^3 → ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
  1/(C*(N:ℝ)^A) ≤ ‖∑ t ∈ S, (u t : ℂ) * Complex.exp
    (Complex.I * ((t.1*θ+t.2*φ:ℝ) : ℂ) +
    ((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1 * 3^t.2))‖) := by
  rintro ⟨A,C,_,hc,h⟩
  obtain ⟨N,hn,w,hw,hs,ht⟩ := TR.counter A C hc
  obtain ⟨θ,φ,hf⟩ := h N hn w hw hs
  obtain ⟨j,hj,hx⟩ := ht θ φ
  obtain ⟨x,h0,h1,hb⟩ := hf j hj
  exact (not_le.mpr (hx x h0 h1)) hb
