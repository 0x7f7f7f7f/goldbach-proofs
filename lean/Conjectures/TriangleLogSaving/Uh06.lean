import Mathlib
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms

-- Approximation of log 2 / log 3 and simultaneous phase adjustment.
noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ}

def α : ℝ := Real.log 2 / Real.log 3

lemma α_pos : 0 < α := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

lemma α_lt : α < 1 := (div_lt_one (Real.log_pos (by norm_num : (1:ℝ)<3))).mpr
  (Real.log_lt_log (by norm_num) (by norm_num))

def δ (p q : ℕ) := q*α-p

lemma δ_eq (p q : ℕ) :
    δ p q * Real.log 3 = q*Real.log 2 - p*Real.log 3 := by
  have := Real.log_pos (show (1:ℝ)<3 by norm_num)
  unfold δ α
  field_simp

lemma δ_ne (p : ℕ) (hq : 0 < q) : δ p q ≠ 0 := by
  intro e
  have h := δ_eq p q
  rw [e,zero_mul,eq_comm,sub_eq_zero,← Real.log_pow,← Real.log_pow] at h
  have he : (2:ℝ)^q = 3^p := Real.log_injOn_pos (by simp only [Set.mem_Ioi];positivity) (by simp only [Set.mem_Ioi];positivity) h
  have hh : 2^q = 3^p := by exact_mod_cast he
  have hd : 2 ∣ 3^p := hh ▸ dvd_pow_self 2 hq.ne'
  exact (show ¬(2:ℕ) ∣ 3 by decide) (Nat.prime_two.dvd_of_dvd_pow hd)

structure Approx (p q N : ℕ) : Prop where
  small : p ≤ q
  large : q ≤ N
  pos : 0 < q
  coprime : Nat.Coprime p q
  close : |δ p q| * N ≤ 1

lemma approx (hn : 0 < N) : ∃ p q, Approx p q N := by
  obtain ⟨v,hv,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  have hp : 0 < (v.den:ℝ) := by exact_mod_cast v.den_pos
  have h1 : |(v.den:ℝ)*α-v.num| * (N+1:ℝ) ≤ 1 := by
    have e : (v.den:ℝ)*α-v.num = (α-(v:ℝ))*v.den := by
      rw [Rat.cast_def]
      field_simp
    rw [e,abs_mul,abs_of_pos hp,mul_right_comm,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp hv
  have h2 := mul_le_mul_of_nonneg_left (show (1:ℝ)<N+1 by simp [hn]).le
    (abs_nonneg ((v.den:ℝ)*α-v.num))
  have h3 := abs_le.mp (show |(v.den:ℝ)*α-v.num| ≤ 1 by linarith)
  have hn0 : 0 ≤ (v.num:ℝ) := by
    have h4 := mul_pos hp α_pos
    have h5 : (-1:ℤ) < v.num := by exact_mod_cast (show (-1:ℝ)<v.num by linarith [h3.2])
    exact_mod_cast (show (0:ℤ) ≤ v.num by omega)
  have h4 : (v.num:ℝ) ≤ v.den := by
    have h5 := mul_lt_mul_of_pos_left α_lt hp
    have h6 : v.num < (v.den:ℤ)+1 := by exact_mod_cast (show (v.num:ℝ)<v.den+1 by linarith [h3.1])
    exact_mod_cast (show v.num ≤ (v.den:ℤ) by omega)
  have hn' : (v.num.natAbs:ℝ) = v.num := by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg hn0]
  refine ⟨v.num.natAbs,v.den,?_,hd,v.den_pos,v.reduced,?_⟩
  · exact_mod_cast hn'.trans_le h4
  · unfold δ
    rw [hn']
    nlinarith [abs_nonneg ((v.den:ℝ)*α-v.num)]
end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ}

def W (a b : ℝ) (z : ℕ × ℕ) := a^z.1*b^z.2
def box (d : ℕ) := range (2*d+1) ×ˢ range (2*d+1)

lemma mem_box {z : ℕ × ℕ} : z ∈ box d ↔ z.1 ≤ 2*d ∧ z.2 ≤ 2*d := by
  simp [box]

end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ}

abbrev Pt := ℕ × ℕ
def L (z : Pt) := z.1 * Real.log 2 + z.2 * Real.log 3

end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def truncE (n : ℕ) (z : ℂ) := ∑ k ∈ range n, z^k / (k.factorial:ℂ)

lemma half (hu : 0 ≤ u) : Real.exp (-1-u) ≤ 1/2 := by
  have h1 := Real.add_one_le_exp 1
  calc
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by rw [Real.exp_neg,← one_div];gcongr;linarith

lemma tail (hu : 0 ≤ u) (hr : 10*r ≤ n*u)
    (hz : ‖z‖ ≤ n * Real.exp (-1-u)) :
    ‖Complex.exp z - truncE n z‖ ≤ 2*Real.exp (-10*r) := by
  have h0 : ‖z‖ / (n.succ:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    refine hz.trans ((mul_le_mul_of_nonneg_left (half hu) (Nat.cast_nonneg n)).trans ?_)
    push_cast
    linarith
  refine (Complex.exp_bound' h0).trans ?_
  rw [mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ((n:ℝ)*Real.exp (-1-u))^n / n.factorial := by gcongr
    _ = (n:ℝ)^n / n.factorial * Real.exp (-1-u)^n := by rw [mul_pow,div_mul_eq_mul_div]
    _ ≤ Real.exp n * Real.exp (-1-u)^n :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp n (Nat.cast_nonneg _) _)
        (by positivity)
    _ ≤ _ := by rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp];nlinarith
end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma avg_norm {ι : Type} {S : Finset ι} {w : ι → ℝ} {f : ι → ℂ}
    (hn : ∀ i ∈ S, 0 ≤ w i) (hm : (∑ i ∈ S, w i) = 1)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ r) : ‖∑ i ∈ S, (w i:ℂ) * f i‖ ≤ r := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ S, w i * r := by
      refine sum_le_sum (fun i hi => ?_)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn i hi)]
      exact mul_le_mul_of_nonneg_left (hf i hi) (hn i hi)
    _ = _ := by rw [← Finset.sum_mul,hm,one_mul]

lemma L_nn (z : Pt) : 0 ≤ L z := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))

end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def wave (t : ℝ) := Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I))

lemma wave_add (u v : ℝ) : wave (u+v) = wave u * wave v := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_int (k : ℤ) : wave k = 1 := by
  rw [wave,Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]

lemma wave_eq {x y : ℝ} {k : ℤ} (e : x = y+k) : wave x = wave y := by
  rw [e,wave_add,wave_int,mul_one]

lemma phase (ha : |a|=1) (hz : ‖z‖=1) :
    ∃ t ∈ Set.Ico (0:ℝ) 1, z = (a:ℂ)*wave (-t) := by
  let w := z/(a:ℂ)
  let u := -w.arg / (2*Real.pi)
  have h : ‖w‖ = 1 := by simp [w,hz,Complex.norm_real,Real.norm_eq_abs,ha]
  have e := Complex.norm_mul_exp_arg_mul_I w
  rw [h,Complex.ofReal_one,one_mul] at e
  refine ⟨Int.fract u,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  have he : wave (-Int.fract u) = wave (-u) :=
    wave_eq (k:=⌊u⌋) (by linarith [Int.fract_add_floor u])
  have hu : -u*(2*Real.pi) = w.arg := by
    unfold u
    have := Real.pi_pos
    field_simp
  have hu' : ((-u:ℝ):ℂ)*(2*Real.pi*Complex.I) = w.arg*Complex.I := by
    rw [← mul_assoc]
    congr 1
    exact_mod_cast hu
  rw [he,wave,hu',e]
  have h0 : (a:ℂ) ≠ 0 := by
    have : a ≠ 0 := by intro h; simp [h] at ha
    exact_mod_cast this
  rw [show w=z/(a:ℂ) from rfl,mul_div_cancel₀ _ h0]

def Lower (C : ℝ) := ∀ {p q N : ℕ}, 2 ≤ N → Approx p q N →
  1 ≤ 2 * (N:ℝ)^C * |δ p q|
end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma step_pos (x : ℝ) (hy : 0 < y) :
    ∃ n : ℕ, ∃ k : ℤ, (n:ℝ)*y ≤ 1 ∧ |x+n*y-k| ≤ y := by
  let u := (⌈x⌉-x)/y
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Int.le_ceil _)) hy.le
  have h1 := (le_div_iff₀ hy).mp (Nat.floor_le hu)
  have h2 := (div_lt_iff₀ hy).mp (Nat.lt_floor_add_one u)
  refine ⟨⌊u⌋₊,⌈x⌉,by linarith [Int.ceil_lt_add_one x],abs_le.mpr ?_⟩
  constructor <;> linarith

lemma step (x : ℝ) (hy : y ≠ 0) :
    ∃ n : ℕ, ∃ k : ℤ, (n:ℝ)*|y| ≤ 1 ∧ |x+n*y-k| ≤ |y| := by
  rcases hy.lt_or_gt with h|h
  · obtain ⟨n,k,hn,hk⟩ := step_pos (-x) (neg_pos.mpr h)
    rw [abs_of_neg h]
    refine ⟨n,-k,hn,?_⟩
    rw [Int.cast_neg,show x+n*y- -k = -(-x+n*(-y)-k) by ring,abs_neg]
    exact hk
  rw [abs_of_pos h]
  exact step_pos x h

lemma aligned {C : ℝ} (hc : Lower C) (hn : 2 ≤ N) (x y : ℝ) :
    ∃ l : ℕ, ∃ k : ℤ, (l:ℝ) ≤ 2*(N:ℝ)^C*N ∧ |(y+l)*α-x-k| * N ≤ 1 := by
  obtain ⟨p,q,ha⟩ := approx (show 0 < N by omega)
  obtain ⟨n,k,hn',hk⟩ := step (y*α-x) (δ_ne p ha.pos)
  have h1 := le_of_mul_le_mul_right (hn'.trans (hc hn ha)) (abs_pos.mpr (δ_ne _ ha.pos))
  refine ⟨n*q,k+(n:ℤ)*p,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul h1 (by exact_mod_cast ha.large) (Nat.cast_nonneg _) (by positivity)
  · push_cast
    rw [show (y+n*q)*α-x-(k+n*p) = y*α-x+n*δ p q-k by unfold δ;ring]
    exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans ha.close
end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma align_size {C : ℝ} (hc : 0 < C) (hk : 2*κ*(C+1)=1) (hh : 10 ≤ κ*H) :
    ∃ Q : ℕ, 2 ≤ Q ∧ 8 * Real.exp (κ*H) ≤ Q ∧ (Q:ℝ)^C*Q ≤ Real.exp H := by
  let Q := ⌊Real.exp (2*κ*H)⌋₊
  have h1 := Nat.lt_floor_add_one (Real.exp (2*κ*H))
  have h2 := Real.add_one_le_exp (κ*H)
  have e : Real.exp (2*κ*H) = Real.exp (κ*H) * Real.exp (κ*H) := by
    rw [← Real.exp_add];congr 1;ring
  have h3 : 8 * Real.exp (κ*H) ≤ Q := by
    change Real.exp (2*κ*H) < (Q:ℝ)+1 at h1
    rw [e] at h1
    nlinarith
  have hQ : 2 ≤ Q := by exact_mod_cast (show (2:ℝ) ≤ Q by linarith)
  refine ⟨Q,hQ,h3,?_⟩
  rw [← Real.rpow_add_one (by exact_mod_cast (show Q ≠ 0 by omega) : (Q:ℝ) ≠ 0)]
  calc
    _ ≤ Real.exp (2*κ*H) ^ (C+1) := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.floor_le (by positivity)) (by positivity)
    _ = _ := by rw [← Real.exp_mul];congr 1;nlinarith [congrArg (fun t => t*H) hk]

lemma align_scaled {C : ℝ} (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1)
    (hh : 10 ≤ κ*H) (x y : ℝ) :
    ∃ l : ℕ, ∃ k : ℤ, (l:ℝ) ≤ 2 * Real.exp H ∧
      |(y+l)*α-x-k| * (2*Real.pi) ≤ Real.exp (-κ*H) := by
  obtain ⟨Q,hq,he,hf⟩ := align_size hc hk hh
  obtain ⟨l,k,hu,hv⟩ := aligned hl hq x y
  refine ⟨l,k,by linarith,?_⟩
  rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_assoc]
  have hπ := mul_le_mul_of_nonneg_right (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four])
    (Real.exp_pos (κ*H)).le
  exact (mul_le_mul_of_nonneg_left (hπ.trans he) (abs_nonneg _)).trans hv
end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def tm (u : ℝ) := u * (2*Real.pi) / Real.log 3
def err (u : ℝ) := ((u*(2*Real.pi):ℝ):ℂ)*Complex.I

lemma tm_bound (hn : 10 ≤ N) (h0 : 0 ≤ y) (hy : y ≤ 1+2*N) :
    0 ≤ tm y ∧ tm y+1 ≤ (N:ℝ)^3 := by
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have hl : (1:ℝ)/2 < Real.log 3 := by
    linarith [Real.log_two_gt_d9,Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)]
  have ht : tm y ≤ 16*y := by
    rw [tm,div_le_iff₀ hp]
    nlinarith [Real.pi_lt_four]
  have hN : (10:ℝ) ≤ N := by exact_mod_cast hn
  refine ⟨by unfold tm;positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right (show (100:ℝ) ≤ (N:ℝ)^2 by nlinarith)
    (Nat.cast_nonneg N)]

lemma err_norm (x : ℝ) : ‖err x‖ = |x| * (2*Real.pi) := by
  rw [err,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (show 0 < 2*Real.pi by positivity)]

lemma tm_id (x y : ℝ) (k : ℤ) :
    wave (-x) = Complex.exp (err (y*α-x-k)-Complex.I*tm y*Real.log 2) := by
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have h : (y*α-x-k)*(2*Real.pi)-tm y*Real.log 2 = (-x-k)*(2*Real.pi) := by
    unfold α tm
    field_simp
    ring
  have hh := congrArg (fun t : ℝ => (t:ℂ)) h
  simp only [Complex.ofReal_sub,Complex.ofReal_mul] at hh
  rw [show wave (-x) = wave (-x-k) from wave_eq (k:=k) (by ring),wave,err]
  rw [mul_comm Complex.I, mul_right_comm (tm y:ℂ) Complex.I]
  rw [← sub_mul]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul]
  rw [hh]
  push_cast
  congr 1
  ring

lemma tm_id' (y : ℝ) (n : ℕ) :
    wave (-y) = Complex.exp (-Complex.I*tm (y+n)*Real.log 3) := by
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  rw [show wave (-y) = wave (-(y+n)) from wave_eq (k:=n) (by push_cast;ring),wave]
  have h : tm (y+n) * Real.log 3 = (y+n)*(2*Real.pi) := by unfold tm;field_simp
  rw [mul_assoc (-Complex.I),← Complex.ofReal_mul,h]
  push_cast
  congr 1
  ring
end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def waveTerm (s z w : ℂ) (e : Pt) :=
  z^e.1 * w^e.2 * Complex.exp (s*L e)

def slot (x : ℝ) (j : ℕ) := (x:ℂ)+Complex.I*j

def red (s : ℂ) (t : ℝ) := s - Complex.I*t

lemma red_slot (ht : 0 ≤ t) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖red (slot x ⌈t⌉₊) t‖ ≤ 2 := by
  rw [red,slot,show (x:ℂ)+Complex.I*⌈t⌉₊-Complex.I*t =
    (x:ℂ)+Complex.I*((⌈t⌉₊-t:ℝ):ℂ) by push_cast;ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1,
    abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil _))]
  linarith [hx.2,Nat.ceil_lt_add_one ht]

lemma waveTerm_eq (s : ℂ) (e : Pt)
    (hz : z = (a:ℂ) * Complex.exp (B-Complex.I*t*Real.log 2))
    (hw : w = (b:ℂ) * Complex.exp (-Complex.I*t*Real.log 3)) :
    waveTerm s z w e = (W a b e : ℂ) *
      (Complex.exp (red s t * L e) * Complex.exp (B*e.1)) := by
  rw [waveTerm,hz,hw,W,mul_pow,mul_pow,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  push_cast
  rw [show ∀ A B C D E : ℂ, A*B*(C*D)*E=A*C*(B*D*E) by intros;ring]
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  unfold red L
  push_cast
  congr 2
  ring

lemma align {C : ℝ} (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1)
    (hn : 10 ≤ N) (hh : 10 ≤ κ*Real.log N)
    (ha : |a|=1) (hb : |b|=1) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ∃ t : ℝ, ∃ B : ℂ, 0 ≤ t ∧ ⌈t⌉₊ ≤ N^3 ∧ ‖B‖ ≤ Real.exp (-κ*Real.log N) ∧
      z = (a:ℂ) * Complex.exp (B-Complex.I*t*Real.log 2) ∧
      w = (b:ℂ) * Complex.exp (-Complex.I*t*Real.log 3) := by
  obtain ⟨x,_,ex⟩ := phase ha hz
  obtain ⟨y,hy,ey⟩ := phase hb hw
  obtain ⟨l,k,hl',he⟩ := align_scaled hl hc hk hh x y
  rw [Real.exp_log (by exact_mod_cast (show 0 < N by omega))] at hl'
  obtain ⟨ht,ht'⟩ := tm_bound (y:=y+l) hn (by linarith [hy.1,Nat.cast_nonneg l (α:=ℝ)])
    (by linarith [hy.2])
  refine ⟨tm (y+l),err ((y+l)*α-x-k),ht,?_,by rwa [err_norm],?_,?_⟩
  · exact_mod_cast ((Nat.ceil_lt_add_one ht).le.trans ht')
  · rwa [← tm_id]
  · rwa [← tm_id']
end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def sample (N : ℕ) := (range (N+1) ×ˢ range (N+1)).filter
  (fun t => 2^t.1 * 3^t.2 ≤ N)

lemma log_num (u : Pt) : Real.log ((2:ℝ)^u.1*3^u.2) = L u := by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,L]

lemma mem_sample (hn : 0 < N) {u : Pt} :
    u ∈ sample N ↔ L u ≤ Real.log N := by
  rw [← log_num,Real.log_le_log_iff (by positivity) (by positivity)]
  have he : (2:ℝ)^u.1*3^u.2 ≤ N ↔ 2^u.1*3^u.2 ≤ N := by norm_cast
  rw [he,sample,mem_filter,mem_product,mem_range,mem_range]
  refine and_iff_right_of_imp fun h => ?_
  constructor
  · have hh := Nat.lt_two_pow_self (n:=u.1)
    have h' : 2^u.1 ≤ N := (Nat.le_mul_of_pos_right _ (by positivity)).trans h
    omega
  · have hh := Nat.lt_two_pow_self (n:=u.2)
    have h' : 3^u.2 ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans h
    have : 2^u.2 ≤ 3^u.2 := by gcongr; norm_num
    omega
end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma L_add (e f : Pt) : L (e+f) = L e + L f := by
  simp only [L,Prod.fst_add,Prod.snd_add,Nat.cast_add]
  ring

end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma wave_add_pt (s z w : ℂ) (e f : Pt) :
    waveTerm s z w (e+f) = waveTerm s z w e * waveTerm s z w f := by
  simp only [waveTerm,Prod.fst_add,Prod.snd_add,pow_add,L_add,Complex.ofReal_add,
    mul_add,Complex.exp_add]
  ring

lemma wave_norm {e : Pt} (hz : ‖z‖=1) (hw : ‖w‖=1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hle : L e ≤ H) :
    ‖waveTerm (slot x j) z w e‖ ≤ Real.exp H := by
  simp [waveTerm,hz,hw,Complex.norm_exp,slot]
  exact (mul_le_of_le_one_left (L_nn _) hx.2).trans hle
end PhaseGrid
end

noncomputable section
namespace PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def eval (N : ℕ) (u : Pt → ℝ) (s z w : ℂ) :=
  ∑ e ∈ sample N, (u e:ℂ) * waveTerm s z w e

end PhaseGrid
end

noncomputable section
namespace PhaseGrid

lemma lower_exists : ∃ C > (0:ℝ), Lower C := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.Baker1966LinearFormsInLogarithms 2 (by decide)
    ![2,3] (by intro i;fin_cases i <;> decide)
  refine ⟨C,hC,?_⟩
  intro p q N hn ha
  let b : Fin 2 → ℤ := ![(q:ℤ),-(p:ℤ)]
  have he : (∑ i : Fin 2, (b i:ℝ) * Real.log (![2,3] i : ℕ)) = δ p q * Real.log 3 := by
    simp [b,Fin.sum_univ_two,δ_eq,sub_eq_add_neg]
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have hb : ∀ i, (b i).natAbs ≤ N := by
    intro i
    fin_cases i
    · simpa [b] using ha.large
    · simpa [b] using ha.small.trans ha.large
  have hh := h b (by rw [he];exact mul_ne_zero (δ_ne _ ha.pos) hp.ne') N hn hb
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [he,abs_mul,abs_of_pos hp,Real.rpow_neg hN.le,← one_div,ge_iff_le,
    div_le_iff₀ (Real.rpow_pos_of_pos hN _)] at hh
  have hl : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  nlinarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ |δ p q| * (N:ℝ)^C by positivity)]

end PhaseGrid
end

-- Sufficiency. Filter polynomials are measured by their action on bounded complex moments.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def Cost (n : ℕ) (A : ℝ) (P : ℝ → ℝ) := 0 ≤ A ∧
  ∀ (S : Finset Pt) (w : Pt → ℂ) (v : Pt → ℝ) (ε : ℝ), 0 ≤ ε →
  (∀ k ≤ n, ‖∑ i ∈ S, w i * (v i:ℂ)^k‖ ≤ ε) →
  ‖∑ i ∈ S, w i * (P (v i):ℂ)‖ ≤ A*ε

namespace Cost

lemma mono (h : Cost n A P) (hn : n ≤ m) (ha : A ≤ B) : Cost m B P :=
  ⟨h.1.trans ha,fun S w v ε he hh => (h.2 S w v ε he
    (fun i hi => hh i (hi.trans hn))).trans (mul_le_mul_of_nonneg_right ha he)⟩

lemma const (x : ℝ) : Cost 0 |x| (fun _ => x) := by
  refine ⟨abs_nonneg _,?_⟩
  intro S w v ε _ h
  have hh := h 0 le_rfl
  simp only [pow_zero,mul_one] at hh
  rw [← sum_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

lemma var : Cost 1 1 (fun x => x) := by
  refine ⟨by norm_num,?_⟩
  intro S w v ε _ h
  simpa using h 1 le_rfl

lemma add (hp : Cost n A P) (hf : Cost n B F) :
    Cost n (A+B) (fun x => P x + F x) := by
  refine ⟨add_nonneg hp.1 hf.1,?_⟩
  intro S w v ε he h
  simp only [Complex.ofReal_add,mul_add,sum_add_distrib]
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hp.2 S w v ε he h) (hf.2 S w v ε he h))

lemma sub (hp : Cost n A P) (hf : Cost n B F) :
    Cost n (A+B) (fun x => P x - F x) := by
  refine ⟨add_nonneg hp.1 hf.1,?_⟩
  intro S w v ε he h
  simp only [Complex.ofReal_sub,mul_sub,sum_sub_distrib]
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hp.2 S w v ε he h) (hf.2 S w v ε he h))

lemma mul (hp : Cost n A P) (hf : Cost m B F) :
    Cost (n+m) (A*B) (fun x => P x * F x) := by
  refine ⟨mul_nonneg hp.1 hf.1,?_⟩
  intro S w v ε he h
  have hh : ∀ k ≤ n, ‖∑ i ∈ S, w i * (F (v i):ℂ) * (v i:ℂ)^k‖ ≤ B*ε := by
    intro k hk
    simp_rw [mul_right_comm (w _) (F _ : ℂ)]
    refine hf.2 S _ v ε he (fun l hl => ?_)
    simp_rw [mul_assoc,← pow_add]
    exact h _ (Nat.add_le_add hk hl)
  have e := hp.2 S _ v _ (mul_nonneg hf.1 he) hh
  simpa only [Complex.ofReal_mul,mul_assoc,mul_comm (P _ : ℂ) (F _ : ℂ)] using e

end Cost
end OriginGrid
end

-- The Chebyshev recurrence gives a filter with value one at the origin and quantitative decay.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma Cost.pow (h : Cost n A P) (k : ℕ) : Cost (k*n) (A^k) (fun x => P x^k) := by
  induction k with
  | zero => simpa using Cost.const 1
  | succ k ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul h

lemma Cost.div (h : Cost n A P) (x : ℝ) : Cost n (A/|x|) (fun y => P y/x) := by
  simpa [div_eq_mul_inv] using h.mul (Cost.const x⁻¹)

lemma Cost.prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, Cost n A (f i)) :
    Cost (S.card*n) (A^S.card) (fun x => ∏ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using Cost.const 1
  | insert i S hi ih =>
    have h1 := h i (mem_insert_self _ _)
    have h2 := ih (fun j hj => h _ (mem_insert_of_mem hj))
    simpa only [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,pow_succ',
      Nat.add_comm (S.card*n)] using h1.mul h2

def cheb : ℕ → ℝ → ℝ
  | 0,_ => 0
  | 1,_ => 1
  | n+2,v => 2*(2-v)*cheb (n+1) v - cheb n v

lemma cheb_one (n : ℕ) : cheb n 1 = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n ih ih' => rw [cheb,ih,ih'];push_cast;ring

lemma cheb_invariant (n : ℕ) (v : ℝ) :
    cheb n v ^2 + cheb (n+1) v ^2 - 2*(2-v)*cheb n v*cheb (n+1) v = 1 := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    rw [show cheb (n+1+1) v=2*(2-v)*cheb (n+1) v - cheb n v by rw [cheb]]
    linear_combination ih

lemma cheb_est (hv : v ≤ 2) (n : ℕ) : (v-1)*cheb n v^2 ≤ 1 := by
  by_cases h : v < 1
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans zero_le_one
  have h1 := cheb_invariant n v
  have h2 := sq_nonneg (cheb (n+1) v-(2-v)*cheb n v)
  have h3 := mul_nonneg (show 0 ≤ (v-1)*(2-v) by
    exact mul_nonneg (by linarith) (by linarith)) (sq_nonneg (cheb n v))
  linarith
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma cost_cheb (n : ℕ) : Cost n (7^n) (cheb n) := by
  have h1 : Cost 1 6 (fun x => 2*(2-x)) := by
    have h := (Cost.const 2).mul (((Cost.const 2).mono (by decide : 0 ≤ 1) le_rfl).sub Cost.var)
    norm_num at h
    exact h
  induction n using Nat.twoStepInduction with
  | zero =>
    have h : cheb 0 = fun _ => 0 := by funext v;rw [cheb]
    rw [h,pow_zero]
    exact (Cost.const 0).mono le_rfl (by norm_num)
  | one =>
    have h : cheb 1 = fun _ => 1 := by funext v;rw [cheb]
    rw [h,pow_one]
    exact (Cost.const 1).mono (by omega) (by norm_num)
  | more n ih ih' =>
    have h : cheb (n+2) = fun x => 2*(2-x)*cheb (n+1) x - cheb n x := by
      funext v;rw [cheb]
    rw [h]
    refine (((h1.mul ih').mono (by omega : 1+(n+1) ≤ n+2) le_rfl).sub
      (ih.mono (by omega) le_rfl)).mono le_rfl ?_
    rw [pow_succ,pow_add]
    nlinarith [show (0:ℝ) < 7^n by positivity]

def damp (n : ℕ) (v : ℝ) := (cheb n v / n)^2

lemma damp_one (hn : 0 < n) : damp n 1 = 1 := by
  rw [damp,cheb_one,div_self (by positivity),one_pow]

lemma damp_cost (hn : 0 < n) : Cost (2*n) (7^(2*n)) (damp n) := by
  have he := (cost_cheb n).div n
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at he
  have h2 := he.mono le_rfl (div_le_self (by positivity) h1)
  unfold damp
  rw [mul_comm 2 n,pow_mul]
  simpa only [mul_comm n 2] using h2.pow 2

lemma damp_bound (hn : 0 < n) (hQ : 0 < Q) (hx : 0 < x) (h : Real.exp (x/Q) ≤ 2) :
    |damp n (Real.exp (x/Q))| ≤ Q/((n:ℝ)^2*x) := by
  rw [damp,abs_of_nonneg (sq_nonneg _),div_pow]
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x/Q))
    (sq_nonneg (cheb n (Real.exp (x/Q))))
  have h2 := cheb_est h n
  have he : x/Q * cheb n (Real.exp (x/Q)) ^ 2 ≤ 1 := by linarith
  field_simp at he ⊢
  linarith
end OriginGrid
end

-- Count the low lattice points and bound the sum of reciprocal frequencies by rows.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def lowset (t : ℕ) := (box t).erase (0,0)

lemma low_card (ht : 0 < t) : (lowset t).card ≤ 9*t^2 := by
  apply card_erase_le.trans
  rw [PhaseGrid.box,card_product,card_range]
  nlinarith

lemma L_lower (e : Pt) : (e.1:ℝ)+e.2 ≤ 2*L e := by
  unfold L
  nlinarith [Real.log_two_gt_d9,
    Real.log_lt_log (show (0:ℝ)<2 by norm_num) (show (2:ℝ)<3 by norm_num),
    Nat.cast_nonneg e.1 (α:=ℝ),Nat.cast_nonneg e.2 (α:=ℝ)]

lemma L_pos {e : Pt} (h : e ≠ (0,0)) : (1:ℝ)/2 ≤ L e := by
  have h1 : (1:ℝ) ≤ e.1+e.2 := by
    exact_mod_cast (show 1 ≤ e.1+e.2 by
      by_contra! h0;apply h;exact Prod.ext (by simp;omega) (by simp;omega))
  linarith [L_lower e]

lemma low_mem {e : Pt} (h : e ≠ (0,0)) (he : L e ≤ t) : e ∈ lowset t := by
  have h1 := L_lower e
  have h2 := Nat.cast_nonneg e.1 (α:=ℝ)
  have h3 := Nat.cast_nonneg e.2 (α:=ℝ)
  exact mem_erase.mpr ⟨h,mem_box.mpr
    ⟨by exact_mod_cast (show (e.1:ℝ) ≤ 2*t by linarith),
      by exact_mod_cast (show (e.2:ℝ) ≤ 2*t by linarith)⟩⟩

def row (a b : ℕ) := if b ≤ a then (4:ℝ)/(a+1) else 0

lemma row_nn (a b : ℕ) : 0 ≤ row a b := by unfold row;split <;> positivity

lemma row_total (a n : ℕ) : (∑ b ∈ range n, row a b) ≤ 4 := by
  unfold row
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h : (range n).filter (fun b => b ≤ a) ⊆ range (a+1) :=
    fun _ e => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp e).2)
  have hh := card_le_card h
  rw [card_range] at hh
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : (((range n).filter (fun b => b ≤ a)).card:ℝ) ≤ a+1 := by exact_mod_cast hh
  linarith
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma row_cover {e : Pt} (hne : e ≠ (0,0)) :
    1 / L e ≤ row e.1 e.2 + row e.2 e.1 := by
  have hu := L_lower e
  have h0 := L_pos hne
  have h1 : 0 < L e := by linarith
  rcases le_total e.1 e.2 with h|h
  · refine le_add_of_nonneg_of_le (row_nn _ _) ?_
    rw [row,ite_eq_left h,div_le_div_iff₀ h1 (by positivity)]
    linarith [Nat.cast_nonneg e.1 (α:=ℝ)]
  · refine le_add_of_le_of_nonneg ?_ (row_nn _ _)
    rw [row,ite_eq_left h,div_le_div_iff₀ h1 (by positivity)]
    linarith [Nat.cast_nonneg e.2 (α:=ℝ)]

lemma row_double (n : ℕ) : (∑ a ∈ range n, ∑ b ∈ range n, row a b) ≤ 4*n := by
  simpa [mul_comm] using sum_le_sum (s:=range n) (fun a _ => row_total a n)

lemma low_recip (ht : 0 < t) : (∑ e ∈ lowset t, 1 / L e) ≤ 24*t := by
  have h : lowset t ⊆ box t := erase_subset _ _
  calc
    _ ≤ ∑ e ∈ lowset t, (row e.1 e.2 + row e.2 e.1) :=
      sum_le_sum (fun e he => row_cover (mem_erase.mp he).1)
    _ ≤ ∑ e ∈ box t, (row e.1 e.2 + row e.2 e.1) :=
      sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => add_nonneg (row_nn _ _) (row_nn _ _))
    _ ≤ _ := by
      rw [PhaseGrid.box,sum_add_distrib,sum_product,sum_product]
      have he := row_double (2*t+1)
      have he' := he
      rw [sum_comm] at he'
      have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
      push_cast at he he'
      linarith

def stop (Q : ℕ) (e : Pt) (x : ℝ) :=
  (Real.exp (L e/Q)-x)/(Real.exp (L e/Q)-1)

lemma stop_cost (hq : 0 < Q) {e : Pt} (he : e ≠ (0,0)) :
    Cost 1 (5*Q) (stop Q e) := by
  have h0 : 0 < (Q:ℝ) := by exact_mod_cast hq
  have hl := L_pos he
  have hp := Real.add_one_le_exp (L e/Q)
  have hh : 1 < Real.exp (L e/Q) := Real.one_lt_exp_iff.mpr
    (div_pos (by linarith) h0)
  have hx := (((Cost.const (Real.exp (L e/Q))).mono (by omega : 0 ≤ 1) le_rfl).sub
    Cost.var).div (Real.exp (L e/Q)-1)
  refine hx.mono le_rfl ?_
  rw [abs_of_pos (Real.exp_pos _),abs_of_pos (by linarith),div_le_iff₀ (by linarith)]
  have hq1 : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have h1 : L e/Q ≤ Real.exp (L e/Q)-1 := by linarith
  nlinarith [(div_le_iff₀ h0).mp h1]
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma exp_small (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.exp x ≤ 2 ∧ Real.exp x - 1 ≤ 2*x := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  have h : Real.exp x ≤ 2 := by nlinarith [Real.exp_pos x]
  exact ⟨h,by nlinarith⟩

lemma stop_one (hq : 0 < Q) {e : Pt} (he : e ≠ (0,0)) : stop Q e 1 = 1 := by
  have hl := L_pos he
  have hp : 1 < Real.exp (L e/Q) :=
    Real.one_lt_exp_iff.mpr (div_pos (by linarith) (by positivity))
  exact div_self (by linarith : Real.exp (L e/Q)-1 ≠ 0)

lemma stop_bound (hq : 0 < Q) (ht : 0 < t) (hx : (t:ℝ) ≤ x) (hx' : x/Q ≤ 1/2)
    {e : Pt} (he : e ≠ (0,0)) :
    |stop Q e (Real.exp (x/Q))| ≤ x/t * Real.exp (2*t*(1/L e)) := by
  have h0 : (0:ℝ) < Q := by exact_mod_cast hq
  have h1 : (0:ℝ) < t := by exact_mod_cast ht
  have h2 := h1.trans_le hx
  have hl := L_pos he
  have h3 : 0 < L e := by linarith
  have hp : 1 < Real.exp (L e/Q) := Real.one_lt_exp_iff.mpr (by positivity)
  have h4 := Real.one_le_exp (show 0 ≤ x/Q by positivity)
  have h5 := (exp_small (by positivity) hx').2
  have h6 : (Real.exp (x/Q)-1)/(Real.exp (L e/Q)-1) ≤ 2*x/L e := by
    rw [div_le_div_iff₀ (by linarith) h3]
    have h7 := mul_le_mul_of_nonneg_right h5 h3.le
    have h8 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (L e/Q)) (show 0 ≤ 2*x by positivity)
    linarith [show 2*(x/Q)*L e = 2*x*(L e/Q) by ring]
  calc
    _ ≤ 1+(Real.exp (x/Q)-1)/(Real.exp (L e/Q)-1) := by
      rw [stop,abs_div,abs_of_pos (show 0 < Real.exp (L e/Q)-1 by linarith)]
      have he0 : 0 < Real.exp (L e/Q)-1 := by linarith
      field_simp
      rw [abs_le]
      constructor <;> linarith
    _ ≤ 1+2*x/L e := by linarith
    _ ≤ x/t * (2*t*(1/L e)+1) := by field_simp; nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
end OriginGrid
end

-- Kill every low node, then damp the high nodes to suppress the cost of these zeros.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def stops (t Q : ℕ) (v : ℝ) := ∏ e ∈ lowset t, stop Q e v

lemma stops_cost (hq : 0 < Q) (ht : 0 < t) :
    Cost (9*t^2) ((5*Q)^(9*t^2)) (stops t Q) := by
  have h1 := Cost.prod (lowset t) (stop Q)
    (fun e he => stop_cost hq (mem_erase.mp he).1)
  exact h1.mono (by rw [mul_one];exact low_card ht)
    (pow_le_pow_right₀ (by linarith [show 1 ≤ (Q:ℝ) by exact_mod_cast hq]) (low_card ht))

lemma stops_one (hq : 0 < Q) (t : ℕ) : stops t Q 1 = 1 :=
  prod_eq_one (fun _ he => stop_one hq (mem_erase.mp he).1)

lemma stops_zero {e : Pt} (he : e ≠ (0,0)) (hl : L e ≤ t) :
    stops t Q (Real.exp (L e/Q)) = 0 :=
  prod_eq_zero (low_mem he hl) (by simp [stop])

lemma stops_bound (hq : 0 < Q) (ht : 0 < t) (hx : (t:ℝ) ≤ x) (hx' : x/Q ≤ 1/2)
    (hk : 9*t^2 ≤ k) :
    |stops t Q (Real.exp (x/Q))| ≤ (x/t)^k * Real.exp (48*(t:ℝ)^2) := by
  rw [stops,Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ he =>
    stop_bound hq ht hx hx' (mem_erase.mp he).1)).trans ?_
  rw [prod_mul_distrib,prod_const,← Real.exp_sum,← Finset.mul_sum]
  have h1 := one_le_div (by positivity : (0:ℝ) < t) |>.mpr hx
  refine mul_le_mul (pow_le_pow_right₀ h1 ((low_card ht).trans hk)) (Real.exp_le_exp.mpr ?_)
    (by positivity) (by have := zero_lt_one.trans_le h1;positivity)
  linarith! [mul_le_mul_of_nonneg_left (low_recip ht) (Nat.cast_nonneg t)]

def pick (t n k Q : ℕ) (v : ℝ) := stops t Q v * damp n v ^ k

lemma pick_one (hq : 0 < Q) (hn : 0 < n) (t k : ℕ) : pick t n k Q 1 = 1 := by
  rw [pick,stops_one hq,damp_one hn,one_pow,one_mul]

lemma pick_cost (hq : 0 < Q) (ht : 0 < t) (hn : 0 < n) (k : ℕ) :
    Cost (9*t^2+k*(2*n)) ((5*Q)^(9*t^2)*(7^(2*n))^k) (pick t n k Q) :=
  (stops_cost hq ht).mul ((damp_cost hn).pow k)
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma pick_contract (hq : 0 < Q) (ht : 0 < t) (hn : 0 < n) (hk : 9*t^2 ≤ k)
    (he : (Q:ℝ) * Real.exp 1 ≤ (n:ℝ)^2*t) {e : Pt} (hne : e ≠ (0,0))
    (hl : L e/Q ≤ 1/2) :
    |pick t n k Q (Real.exp (L e/Q))| ≤ Real.exp (48*(t:ℝ)^2-k) := by
  rw [pick]
  rcases le_total (L e) (t:ℝ) with hx|hx
  · rw [stops_zero hne hx,zero_mul,abs_zero]
    exact (Real.exp_pos _).le
  have hx' : 0 < L e := by linarith [L_pos hne]
  have hd := damp_bound hn hq hx' (exp_small (by positivity) hl).1
  have hu : L e/t * |damp n (Real.exp (L e/Q))| ≤ Real.exp (-1) := by
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ L e/t)).trans ?_
    rw [Real.exp_neg]
    have h1 := Real.exp_pos 1
    field_simp
    linarith
  rw [abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_right (stops_bound hq ht hx hl hk) (by positivity :
    0 ≤ |damp n (Real.exp (L e/Q))|^k)).trans ?_
  rw [mul_right_comm,← mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu k) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma caps (ht : 0 < t) (hk : 100 ≤ K) :
    let k := K*t^2
    let n := 100*K*t
    let Q := 3*k*n
    0 < n ∧ 0 < Q ∧ 9*t^2 ≤ k ∧ 9*t^2+k*(2*n) ≤ Q ∧
    (Q:ℝ) * Real.exp 1 ≤ (n:ℝ)^2*t ∧ 2*t^3 ≤ Q := by
  dsimp only
  have h0 : 0 < K := by omega
  have h1 : 9*t^2 ≤ K*t^2 := Nat.mul_le_mul_right _ (by omega)
  have h2 : 9*t^2 ≤ K*t^2*(100*K*t) := h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨by positivity,by positivity,h1,by nlinarith,?_,?_⟩
  · push_cast
    have h3 : 0 < (K:ℝ)^2*(t:ℝ)^3 := by positivity
    linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le h3.le]
  · nlinarith [Nat.le_mul_of_pos_left (t^3) (show 0 < K^2 by positivity)]
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def price (K : ℕ) := (20000:ℝ)*K^2

lemma price_bound (ht : 0 < t) (hk : 100 ≤ K) :
    let k := K*t^2
    let n := 100*K*t
    let Q := 3*k*n
    (5*(Q:ℝ))^(9*t^2)*(7^(2*n):ℝ)^k ≤ Real.exp (price K*t^3) := by
  intro k n Q
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h2 : (100:ℝ) ≤ K := by exact_mod_cast hk
  have hQ : 5*(Q:ℝ) = 1500*K^2*(t:ℝ)^3 := by
    unfold Q k n;push_cast;ring
  have h3 : 5*(Q:ℝ) ≤ Real.exp ((1500*K^2+3)*t) := by
    have h4 : 1500*(K:ℝ)^2 ≤ Real.exp (1500*K^2*t) := by
      nlinarith [Real.add_one_le_exp (1500*(K:ℝ)^2*t),
        mul_le_mul_of_nonneg_left h1 (sq_nonneg (K:ℝ))]
    rw [hQ,add_mul,Real.exp_add]
    refine mul_le_mul h4 ?_ (by positivity) (by positivity)
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg t) (show (t:ℝ) ≤ Real.exp t by
      linarith [Real.add_one_le_exp t]) 3
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    exact hh
  have h4 := pow_le_pow_left₀ (by positivity) h3 (9*t^2)
  have h5 := pow_le_pow_left₀ (pow_nonneg (by norm_num : (0:ℝ)≤7) (2*n))
    (pow_le_pow_left₀ (by norm_num) (show 7 ≤ Real.exp 7 by linarith [Real.add_one_le_exp 7])
      (2*n)) k
  refine (mul_le_mul h4 h5 (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  unfold price k n
  push_cast
  linarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ K^2 by nlinarith)
    (show 0 ≤ (t:ℝ)^3 by positivity)]

lemma select (hk : 100 ≤ K) (ht : 0 < t) (hx : x ≤ (t:ℝ)^3) :
    ∃ Q : ℕ, ∃ P : ℝ → ℝ, 0 < Q ∧ Cost Q (Real.exp (price K*t^3)) P ∧ P 1 = 1 ∧
      ∀ e : Pt, e ≠ (0,0) → L e ≤ x →
        |P (Real.exp (L e/Q))| ≤ Real.exp ((48-K:ℝ)*t^2) := by
  let k := K*t^2
  let n := 100*K*t
  let Q := 3*k*n
  obtain ⟨hn,hq,hk',hd,he,hl⟩ := caps ht hk
  refine ⟨Q,pick t n k Q,hq,(pick_cost hq ht hn k).mono hd (price_bound ht hk),
    pick_one hq hn t k,fun e hne hu => ?_⟩
  have hh : 2*(t:ℝ)^3 ≤ Q := by exact_mod_cast hl
  have h1 : L e/Q ≤ 1/2 := (div_le_iff₀ (by exact_mod_cast (show 0 < Q from hq))).mpr
    (by linarith)
  refine (pick_contract hq ht hn hk' he hne h1).trans ?_
  exact Real.exp_le_exp.mpr (by push_cast;linarith)
end OriginGrid
end

-- The sampled exponential sum gives all the required polynomial moments.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

structure Mass (N : ℕ) (u : Pt → ℝ) : Prop where
  nn : ∀ e ∈ sample N, 0 ≤ u e
  sum : (∑ e ∈ sample N, u e) = 1

def height (N : ℕ) (u : Pt → ℝ) (j : ℕ) (z w : ℂ) :=
  sSup ((fun x : ℝ => ‖eval N u (slot x j) z w‖) '' Set.Icc 0 1)

variable {u : Pt → ℝ}

lemma eval_le_height (hu : Mass N u) (hn : 0 < N) (hz : ‖z‖=1) (hw : ‖w‖=1)
    (j : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖eval N u (slot x j) z w‖ ≤ height N u j z w := by
  apply le_csSup (s:=(fun x : ℝ => ‖eval N u (slot x j) z w‖) '' Set.Icc 0 1)
  · refine ⟨Real.exp (Real.log N),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact avg_norm (f:=waveTerm (slot y j) z w) hu.nn hu.sum
      (fun e he => wave_norm hz hw hy ((mem_sample hn).mp he))
  exact ⟨x,hx,rfl⟩

lemma height_le (hu : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖eval N u (slot x j) z w‖ ≤ A) :
    height N u j z w ≤ A := by
  apply csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact hu x hx

def direction (j : ℕ) (u : Pt → ℝ) (e : Pt) :=
  (u e:ℂ) * Complex.exp (Complex.I*j*L e)

lemma dir_norm (j : ℕ) {e : Pt} (hu : Mass N u) (he : e ∈ sample N) :
    ‖direction j u e‖ = u e := by
  simp [direction,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu.nn e he)]

lemma sampled_moment (Q k j : ℕ) (N : ℕ) (u : Pt → ℝ) :
    (∑ e ∈ sample N, direction j u e * ((Real.exp (L e/Q):ℝ):ℂ)^k)
      = eval N u (slot (k/Q:ℝ) j) 1 1 := by
  refine sum_congr rfl (fun e _ => ?_)
  rw [direction,waveTerm,one_pow,one_pow,one_mul,one_mul,slot,
    Complex.ofReal_exp,← Complex.exp_nat_mul,mul_assoc,← Complex.exp_add]
  push_cast
  congr 2
  ring

lemma moment_bound (hn : 0 < N) (hu : Mass N u) (hQ : 0 < Q) (j : ℕ)
    (hk : k ≤ Q) : ‖∑ e ∈ sample N, direction j u e * ((Real.exp (L e/Q):ℝ):ℂ)^k‖ ≤
    height N u j 1 1 := by
  rw [sampled_moment]
  exact eval_le_height hu hn norm_one norm_one _
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

variable {u : Pt → ℝ}

lemma origin_mem (hn : 0 < N) : (0,0) ∈ sample N := by
  rw [mem_sample hn]
  simpa [L] using Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hn)

lemma isolate (hn : 0 < N) (hu : Mass N u) (j : ℕ)
    {w : Pt → ℂ} (he : w (0,0) = 1)
    (hw : ∀ e ∈ sample N, e ≠ (0,0) → ‖w e‖ ≤ A) (ha : 0 ≤ A) :
    u (0,0) ≤ ‖∑ e ∈ sample N, direction j u e * w e‖ + A := by
  let f := fun e => direction j u e * w e
  let T := (sample N).erase (0,0)
  have h1 : ‖∑ e ∈ T, f e‖ ≤ A := by
    refine (norm_sum_le _ _).trans ?_
    have h2 : (∑ e ∈ T, u e) ≤ 1 := by
      rw [← hu.sum]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ he _ => hu.nn _ he)
    calc
      _ ≤ ∑ e ∈ T, u e * A := by
        refine sum_le_sum (fun e h => ?_)
        obtain ⟨hne,he⟩ := mem_erase.mp h
        unfold f
        rw [norm_mul,dir_norm _ hu he]
        exact mul_le_mul_of_nonneg_left (hw e he hne) (hu.nn e he)
      _ ≤ _ := by rw [← sum_mul];exact mul_le_of_le_one_left ha h2
  have h2 : f (0,0) = (∑ e ∈ sample N, f e) - ∑ e ∈ T, f e := by
    rw [eq_sub_iff_add_eq]
    exact add_sum_erase _ _ (origin_mem hn)
  have h3 : ‖f (0,0)‖ = u (0,0) := by
    unfold f
    rw [he,mul_one,dir_norm _ hu (origin_mem hn)]
  rw [← h3,h2]
  exact (norm_sub_le _ _).trans (add_le_add_right h1 _)

lemma origin_cost (hn : 0 < N) (hu : Mass N u) (j : ℕ) (hk : 100 ≤ K)
    (ht : 0 < t) (hx : Real.log N ≤ (t:ℝ)^3) :
    u (0,0) ≤ Real.exp (price K*t^3) * height N u j 1 1 + Real.exp ((48-K:ℝ)*t^2) := by
  obtain ⟨Q,P,hq,hp,h1,h2⟩ := select hk ht hx
  have h0 : 0 ≤ height N u j 1 1 :=
    (norm_nonneg _).trans (moment_bound hn hu hq j (Nat.zero_le _))
  have h3 := hp.2 (sample N) (direction j u) (fun e => Real.exp (L e/Q))
    _ h0 (fun _ h => moment_bound hn hu hq j h)
  exact (isolate hn hu j (w:=fun e => (P (Real.exp (L e/Q)):ℂ))
    (by simp [L,h1]) (fun e he hne => by
      rw [Complex.norm_real,Real.norm_eq_abs];exact h2 _ hne ((mem_sample hn).mp he))
      (Real.exp_pos _).le).trans (add_le_add_left h3 _)
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def root (x : ℝ) := x^(1/3:ℝ)

lemma root_cube (hx : 0 ≤ x) : (root x)^3 = x := by
  rw [root,← Real.rpow_mul_natCast hx]
  norm_num

lemma root_sq (hx : 0 ≤ x) : (root x)^2 = x^(2/3:ℝ) := by
  rw [root,← Real.rpow_mul_natCast hx]
  norm_num

lemma root_pos (hx : 0 < x) : 0 < root x := by unfold root;positivity

lemma choose_t (hx : 1/2 ≤ x) : ∃ t : ℕ, 0 < t ∧ x ≤ (t:ℝ)^3 ∧
    (t:ℝ)^3 ≤ 8*x ∧ x^(2/3:ℝ) ≤ (t:ℝ)^2 := by
  have hx0 : 0 < x := by linarith
  have hh := root_pos hx0
  have hr := root_cube hx0.le
  by_cases h : root x ≤ 1
  · have h1 := pow_le_pow_left₀ hh.le h 3
    refine ⟨1,by decide,?_,?_,?_⟩
    · norm_num at h1 ⊢
      linarith
    · norm_num;linarith
    · rw [← root_sq hx0.le,Nat.cast_one]
      exact pow_le_pow_left₀ hh.le h _
  let t := ⌈root x⌉₊
  have ht : root x ≤ t := Nat.le_ceil _
  have ht' : (t:ℝ) < root x + 1 := Nat.ceil_lt_add_one hh.le
  refine ⟨t,by exact_mod_cast hh.trans_le ht,
    hr.symm.trans_le (pow_le_pow_left₀ hh.le ht _),?_,?_⟩
  · have he := pow_le_pow_left₀ (Nat.cast_nonneg t) (show (t:ℝ) ≤ 2*root x by linarith) 3
    linarith
  · rw [← root_sq hx0.le]
    exact pow_le_pow_left₀ hh.le ht _

def Protect (h : ℕ → ℝ) (A : ℝ) := ∀ N : ℕ, 2 ≤ N → ∀ u, Mass N u →
  Real.exp (-h N) ≤ u (0,0) → ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧
  ∀ j : ℕ, j ≤ N^3 → (N:ℝ)^(-A) ≤ height N u j z w

def Mild (h : ℕ → ℝ) (C : ℝ) := ∀ N : ℕ, 2 ≤ N → h N ≤ C*(Real.log N)^(2/3:ℝ)
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma log_half (hn : 2 ≤ N) : 1/2 ≤ Real.log N := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hn
  linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<2) h]

lemma two_terms (hy : y+1 ≤ x) : Real.exp y + Real.exp y < Real.exp x := by
  have he := mul_lt_mul_of_pos_left Real.exp_one_gt_two (Real.exp_pos y)
  rw [← Real.exp_add] at he
  linarith [Real.exp_le_exp.mpr hy]

lemma sufficiency {h : ℕ → ℝ} (hc : 0 < C) (hm : Mild h C) : ∃ A > 0, Protect h A := by
  let K := ⌈C+100⌉₊
  have hK : C+100 ≤ K := Nat.le_ceil _
  have hk : 100 ≤ K := by exact_mod_cast (show (100:ℝ) ≤ K by linarith)
  have hp : 0 ≤ price K := by unfold price;positivity
  let A := 8*(price K+C+2)
  refine ⟨A,by unfold A;positivity,?_⟩
  intro N hN u hu h0
  refine ⟨1,1,norm_one,norm_one,?_⟩
  intro j _
  have hn : 0 < N := by omega
  obtain ⟨t,ht,ht1,ht2,ht3⟩ := choose_t (log_half hN)
  have ht0 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h1 : (t:ℝ)^2 ≤ (t:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left ht0 (sq_nonneg (t:ℝ))]
  have h2 := (hm N hN).trans (mul_le_mul_of_nonneg_left ht3 hc.le)
  let y := -(C+2)*(t:ℝ)^2
  have hy : y+1 ≤ -h N := by unfold y;nlinarith
  have ha : price K*(t:ℝ)^3 + Real.log N*(-A) ≤ y := by
    unfold A y
    linarith [mul_le_mul_of_nonneg_left ht2 (show 0 ≤ price K+C+2 by positivity),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ C+2 by positivity)]
  have hb : (48-K:ℝ)*t^2 ≤ y := by
    unfold y
    nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg (t:ℝ))]
  by_contra! hbad
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn)] at hbad
  have he := mul_le_mul_of_nonneg_left hbad.le (Real.exp_pos (price K*t^3)).le
  rw [← Real.exp_add] at he
  exact (two_terms hy).not_ge (h0.trans ((origin_cost hn hu j hk ht ht1).trans
    (add_le_add (he.trans (Real.exp_le_exp.mpr ha)) (Real.exp_le_exp.mpr hb))))
end OriginGrid
end

-- Necessity. Two consecutive fractional parts cannot have matching parity in both coordinates.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def whole (a : ℕ) := ⌊a*α⌋₊
def frac (a : ℕ) := a*α-whole a

lemma whole_mono : Monotone whole :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) α_pos.le)

lemma whole_le (a : ℕ) : whole a ≤ a := by
  have he := Nat.floor_le (show 0 ≤ a*α by have := α_pos;positivity)
  exact_mod_cast he.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) α_lt.le)

lemma frac_range (a : ℕ) : 0 ≤ frac a ∧ frac a < 1 := by
  have hp := α_pos
  rw [frac,whole]
  exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),by linarith [Nat.lt_floor_add_one (a*α)]⟩

lemma frac_inj : Function.Injective frac := by
  have h : ∀ a b : ℕ, a < b → frac a ≠ frac b := by
    intro a b hab he
    apply δ_ne (whole b-whole a) (Nat.sub_pos_of_lt hab)
    rw [δ,Nat.cast_sub hab.le,Nat.cast_sub (whole_mono hab.le)]
    unfold frac at he
    linarith
  exact fun a b he => le_antisymm (not_lt.mp (fun e => h b a e he.symm))
    (not_lt.mp (fun e => h a b e he))

lemma midpoint (h1 : a % 2 = b % 2) (h2 : whole a % 2 = whole b % 2) :
    frac ((a+b)/2) = (frac a+frac b)/2 := by
  let c := (a+b)/2
  let d := (whole a+whole b)/2
  have hc : 2*(c:ℝ)=a+b := by exact_mod_cast (show 2*c=a+b by unfold c;omega)
  have hd : 2*(d:ℝ)=whole a+whole b := by
    exact_mod_cast (show 2*d=whole a+whole b by unfold d;omega)
  have he : (c:ℝ)*α-d = (frac a+frac b)/2 := by
    unfold frac
    linarith [congrArg (fun x => x*α) hc]
  have hp := α_pos
  have hw : whole c=d := by
    rw [whole,Nat.floor_eq_iff (by positivity)]
    obtain ⟨h3,h4⟩ := frac_range a
    obtain ⟨h5,h6⟩ := frac_range b
    constructor <;> linarith
  exact (show frac c = (frac a+frac b)/2 by rw [frac,hw];exact he)
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

structure Sorted (n : ℕ) where
  row : ℕ → ℕ
  small : ∀ i < n, row i < n
  lt : ∀ i j, i < j → j < n → frac (row i) < frac (row j)
  onto : ∀ a < n, ∃ i < n, row i = a

lemma sorted_exists (n : ℕ) : Nonempty (Sorted n) := by
  let S := (range n).image frac
  have h : S.card = n := by rw [show S=(range n).image frac from rfl,
    card_image_of_injective _ frac_inj,card_range]
  let f := S.orderIsoOfFin h
  have he : ∀ i : Fin n, ∃ a ∈ range n, frac a = (f i).val :=
    fun i => mem_image.mp (f i).property
  choose g hg hG using he
  let r := fun i => if hi : i < n then g ⟨i,hi⟩ else 0
  have hr : ∀ i (hi : i < n), r i = g ⟨i,hi⟩ := fun i hi => by simp [r,hi]
  refine ⟨r,fun i hi => by rw [hr i hi];exact mem_range.mp (hg _),?_,?_⟩
  · intro i j hij hj
    rw [hr i (hij.trans hj),hr j hj,hG,hG]
    exact f.strictMono (Fin.mk_lt_mk.mpr hij)
  intro a ha
  let z : S := ⟨frac a,mem_image_of_mem _ (mem_range.mpr ha)⟩
  obtain ⟨i,hi⟩ := f.surjective z
  refine ⟨i.val,i.isLt,frac_inj ?_⟩
  rw [hr i.val i.isLt,Fin.eta,hG,hi]

lemma Sorted.neighbor (s : Sorted n) (hi : i+1 < n) :
    s.row i % 2 ≠ s.row (i+1) % 2 ∨ whole (s.row i) % 2 ≠ whole (s.row (i+1)) % 2 := by
  by_contra! hh
  have e := midpoint hh.1 hh.2
  have h := s.lt i (i+1) (by omega) hi
  have hx := s.small i (by omega)
  have hy := s.small (i+1) hi
  obtain ⟨k,hk,hk'⟩ := s.onto ((s.row i+s.row (i+1))/2) (by omega)
  rw [← hk'] at e
  rcases le_or_gt k i with h1|h1
  · rcases h1.eq_or_lt with he|he
    · rw [he] at e;linarith
    · linarith [s.lt k i he (by omega)]
  · rcases (show i+1 ≤ k by omega).eq_or_lt with he|he
    · rw [← he] at e;linarith
    · linarith [s.lt _ _ he hk]
end OriginGrid
end

-- Choose a single coordinate that changes on enough of the disjoint pairs.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def digit (s : Bool) (a : ℕ) := if s then a else whole a

def changes (r : Sorted (4*t)) (s : Bool) := (range (2*t)).filter
  (fun i => digit s (r.row (2*i)) % 2 ≠ digit s (r.row (2*i+1)) % 2)

lemma many_changes (r : Sorted (4*t)) : ∃ s, t ≤ (changes r s).card := by
  have he : range (2*t) ⊆ changes r true ∪ changes r false := by
    intro i hi
    have h := mem_range.mp hi
    rcases r.neighbor (i:=2*i) (by omega) with e|e
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,e⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,e⟩))
  have hc := (card_le_card he).trans (card_union_le _ _)
  rw [card_range] at hc
  by_cases h : t ≤ (changes r true).card
  · exact ⟨true,h⟩
  exact ⟨false,by omega⟩

lemma chosen (t : ℕ) :
    ∃ s : Bool, ∃ f : ℕ → ℕ → ℕ,
      (∀ i < t, ∀ j, f i j < 4*t ∧ digit s (f i j) % 2 = j % 2) ∧
      (∀ i k, i < k → k < t → ∀ j l, frac (f i j) < frac (f k l)) := by
  obtain ⟨r⟩ := sorted_exists (4*t)
  obtain ⟨s,h⟩ := many_changes r
  let T := changes r s
  let e := T.orderEmbOfFin rfl
  let p := fun i => if hi : i < t then e ⟨i,hi.trans_le h⟩ else 0
  let f := fun i j => if digit s (r.row (2*p i)) % 2 = j % 2 then 2*p i else 2*p i+1
  have hp : ∀ i (hi : i < t), p i = e ⟨i,hi.trans_le h⟩ := by
    intro i hi;unfold p;rw [dite_eq_left hi]
  have ht : ∀ i < t, p i ∈ T := by
    intro i hi
    rw [hp i hi]
    exact orderEmbOfFin_mem _ _ _
  have hf (i j : ℕ) : 2*p i ≤ f i j ∧ f i j ≤ 2*p i+1 := by unfold f;split <;> omega
  have hl : ∀ i < t, ∀ j, f i j < 4*t := by
    intro i hi j
    have hb := mem_range.mp (mem_filter.mp (ht i hi)).1
    have := hf i j
    omega
  refine ⟨s,fun i j => r.row (f i j),?_,?_⟩
  · intro i hi j
    refine ⟨r.small _ (hl i hi j),?_⟩
    have h1 := (mem_filter.mp (ht i hi)).2
    dsimp only [f]
    split <;> omega
  intro i k hik hk j l
  have h1 : p i < p k := by
    rw [hp i (hik.trans hk),hp k hk]
    exact e.strictMono (Fin.mk_lt_mk.mpr hik)
  exact r.lt _ _ (by have := hf i j;have := hf k l;omega) (hl k hk l)
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def raw (e : Pt) := e.1*α+e.2

lemma raw_L (e : Pt) : raw e * Real.log 3 = L e := by
  have := Real.log_pos (show (1:ℝ)<3 by norm_num)
  unfold raw α L
  field_simp

structure Rack (t : ℕ) where
  a : ℝ
  b : ℝ
  a1 : |a|=1
  b1 : |b|=1
  atRow : ℕ → ℕ → ℕ → Pt
  small : ∀ k, 4*t ≤ k → ∀ i < t, ∀ j, (atRow k i j).1 < 4*t
  place : ∀ k, 4*t ≤ k → ∀ i < t, ∀ j, raw (atRow k i j) ∈ Set.Ico (k:ℝ) (k+1)
  lt : ∀ k, 4*t ≤ k → ∀ i l, i < l → l < t → ∀ j r, raw (atRow k i j) < raw (atRow k l r)
  sign : ∀ k, 4*t ≤ k → ∀ i < t, ∀ j, W a b (atRow k i j) = (-1)^j

lemma rack (t : ℕ) : Nonempty (Rack t) := by
  obtain ⟨s,f,hf,hg⟩ := chosen t
  let r := fun k i j => f i (if s then j else j+k)
  let z := fun k i j => (r k i j,k-whole (r k i j))
  have h1 : ∀ k i, i < t → ∀ j, r k i j < 4*t := fun _ _ hi _ => (hf _ hi _).1
  have h2 : ∀ k, 4*t ≤ k → ∀ i < t, ∀ j, whole (r k i j) ≤ k :=
    fun k hk i hi j => (whole_le _).trans ((h1 k i hi j).le.trans hk)
  have h3 : ∀ k, 4*t ≤ k → ∀ i < t, ∀ j, raw (z k i j) = k+frac (r k i j) := by
    intro k hk i hi j
    simp only [raw,z,frac,Nat.cast_sub (h2 k hk i hi j)]
    ring
  refine ⟨if s then -1 else 1,if s then 1 else -1,by split <;> simp,by split <;> simp,z,
    fun k _ i hi j => h1 k i hi j,?_,?_,?_⟩
  · intro k hk i hi j
    rw [h3 k hk i hi j]
    have h := frac_range (r k i j)
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · intro k hk i l hil hl j u
    rw [h3 k hk i (hil.trans hl) j,h3 k hk l hl u]
    exact add_lt_add_right (hg i l hil hl _ _) _
  intro k hk i hi j
  have h4 := (hf i hi (if s then j else j+k)).2
  have h5 := h2 k hk i hi j
  cases s
  · simp [digit] at h4
    simp [W,z,r]
    rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two j]
    congr 1
    simp [r] at h5
    omega
  · simp [digit] at h4
    simp [W,z,r]
    rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two j,h4]
end OriginGrid
end

-- The target ordinates are quadratic with a linear correction near zero.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

structure Scheme (t D X T : ℕ) : Prop where
  tpos : 0 < t
  size : 1000 ≤ D
  cube : X=t^3
  shape : T=100*D*t^2
  margin : 10*T ≤ X

def ideal (T i : ℕ) := i^2 + T^2 + T*min i T
def bucket (D X T i : ℕ) := ideal T i / (D*X)

lemma ideal_lo (T i : ℕ) : i^2+T^2 ≤ ideal T i := Nat.le_add_right _ _
lemma ideal_hi (T i : ℕ) : ideal T i ≤ i^2+2*T^2 := by
  unfold ideal
  nlinarith [Nat.mul_le_mul_left T (min_le_right i T)]

lemma ideal_step (T i j : ℕ) (hij : i ≤ j) :
    ideal T i + (j^2-i^2) ≤ ideal T j ∧ ideal T i + T*(j-i) ≤ ideal T j := by
  have h := Nat.mul_le_mul_left T (min_le_min hij (le_refl T))
  have hsq := Nat.pow_le_pow_left hij 2
  unfold ideal
  constructor
  · omega
  rw [Nat.mul_sub]
  have h1 := Nat.mul_le_mul_left T hij
  rcases le_total j T with hj|hj
  · rw [min_eq_left hj,min_eq_left (hij.trans hj)];omega
  rw [min_eq_right hj]
  have h2 := Nat.mul_le_mul_left T (min_le_right i T)
  have h3 := Nat.mul_le_mul_right (j-i) hj
  rw [Nat.mul_sub,Nat.mul_sub] at h3
  have h4 : i^2 ≤ j*i := by nlinarith
  have h5 : j^2 = j*j := sq _
  omega

namespace Scheme
variable (h : Scheme t D X T)
include h

lemma dpos : 0 < D := by have := h.size;omega
lemma xpos : 0 < X := by rw [h.cube];have := h.tpos;positivity
lemma spos : 0 < T := by rw [h.shape];have := h.tpos;have := h.dpos;positivity

lemma unit : 0 < D*X := Nat.mul_pos h.dpos h.xpos

lemma relation : T*t = 100*(D*X) := by rw [h.shape,h.cube];ring

lemma square : 4*t*(D*X) ≤ T^2 := by
  rw [h.shape,h.cube]
  nlinarith [Nat.mul_le_mul_right (D*t^4) (h.dpos : 1 ≤ D)]

lemma base (i : ℕ) : 4*t ≤ bucket D X T i :=
  (Nat.le_div_iff_mul_le h.unit).mpr
    (h.square.trans ((Nat.le_add_left _ _).trans (ideal_lo T i)))

omit h in
lemma low (i : ℕ) : bucket D X T i * (D*X) ≤ ideal T i := Nat.div_mul_le_self _ _

lemma high (i : ℕ) : ideal T i < (bucket D X T i + 1)*(D*X) :=
  (Nat.div_lt_iff_lt_mul h.unit).mp (Nat.lt_succ_self _)

end Scheme
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma first_of (f : ℕ → ℕ) (i : ℕ) : ∃ j, f j = f i := ⟨i,rfl⟩
def beginAt (f : ℕ → ℕ) (i : ℕ) := Nat.find (first_of f i)
def offset (f : ℕ → ℕ) (i : ℕ) := i-beginAt f i

lemma begin_le (f : ℕ → ℕ) (i : ℕ) : beginAt f i ≤ i :=
  Nat.find_min' (first_of f i) rfl

lemma offset_lt {f : ℕ → ℕ} (h : f i = f j) (hi : i < j) : offset f i < offset f j := by
  have he : beginAt f i = beginAt f j := by
    apply le_antisymm
    · exact Nat.find_min' _ ((Nat.find_spec (first_of f j)).trans h.symm)
    · exact Nat.find_min' _ ((Nat.find_spec (first_of f i)).trans h)
  unfold offset
  have := begin_le f i
  omega

def cell (R : Rack t) (D X T i : ℕ) :=
  R.atRow (bucket D X T i) (offset (bucket D X T) i) i

namespace Scheme
variable (h : Scheme t D X T)
include h

lemma off (i : ℕ) : offset (bucket D X T) i < t := by
  let f := bucket D X T
  let j := beginAt f i
  have h1 : j ≤ i := begin_le f i
  have h2 : bucket D X T j = bucket D X T i := Nat.find_spec (first_of f i)
  have h3 := (ideal_step T j i h1).2
  have h4 := low (D:=D) (X:=X) (T:=T) j
  rw [h2] at h4
  have h5 := h.high i
  rw [Nat.add_mul,one_mul] at h5
  change i-j < t
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le T)
  have := h.relation
  have := h.unit
  omega

lemma place (R : Rack t) (i : ℕ) :
    raw (cell R D X T i) ∈ Set.Ico (bucket D X T i:ℝ) (bucket D X T i+1) :=
  R.place _ (h.base _) _ (h.off _) _

lemma increasing (R : Rack t) (hij : i < j) :
    raw (cell R D X T i) < raw (cell R D X T j) := by
  have he : bucket D X T i ≤ bucket D X T j :=
    Nat.div_le_div_right ((Nat.le_add_right _ _).trans (ideal_step T i j hij.le).1)
  rcases he.eq_or_lt with he|he
  · have e := R.lt _ (h.base j) _ _ (offset_lt he hij) (h.off j) i j
    unfold cell
    rw [he]
    exact e
  have he' : (bucket D X T i:ℝ)+1 ≤ bucket D X T j := by exact_mod_cast he
  exact (h.place R i).2.trans_le (he'.trans (h.place R j).1)

end Scheme
end OriginGrid
end

-- The realized ordinates differ from the target by at most one bucket width.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def ordY (R : Rack t) (D X T i : ℕ) : ℝ := raw (cell R D X T i) * (D*X:ℝ)

namespace Scheme
variable (h : Scheme t D X T)
include h

lemma track (R : Rack t) (i : ℕ) :
    ideal T i - (D:ℝ)*X ≤ ordY R D X T i ∧ ordY R D X T i ≤ ideal T i + (D:ℝ)*X := by
  have h1 : (ideal T i:ℝ) ≤ ((bucket D X T i:ℝ)+1)*(D*X:ℝ) := by exact_mod_cast (h.high i).le
  have h2 : (bucket D X T i:ℝ) * (D*X:ℝ) ≤ ideal T i := by exact_mod_cast low i
  have h3 := mul_le_mul_of_nonneg_right (h.place R i).1 (show 0 ≤ (D*X:ℝ) by positivity)
  have h4 := mul_le_mul_of_nonneg_right (h.place R i).2.le (show 0 ≤ (D*X:ℝ) by positivity)
  unfold ordY
  constructor <;> linarith

lemma rough (R : Rack t) (i : ℕ) :
    0 < ordY R D X T i ∧ ordY R D X T i ≤ (i:ℝ)^2 + 4*(T:ℝ)^2 := by
  have hs : 4*((D:ℝ)*X) ≤ (T:ℝ)^2 := by
    exact_mod_cast le_trans (Nat.mul_le_mul_right (D*X) (show 4 ≤ 4*t by have := h.tpos;omega)) h.square
  have hu : 0 < (D*X:ℝ) := by exact_mod_cast h.unit
  have hl : (i:ℝ)^2 + (T:ℝ)^2 ≤ ideal T i := by exact_mod_cast ideal_lo T i
  have hu' : (ideal T i:ℝ) ≤ (i:ℝ)^2 + 2*(T:ℝ)^2 := by exact_mod_cast ideal_hi T i
  obtain ⟨h1,h2⟩ := h.track R i
  constructor <;> nlinarith

lemma ord_lt (R : Rack t) (hij : i < j) : ordY R D X T i < ordY R D X T j :=
  mul_lt_mul_of_pos_right (h.increasing R hij) (by exact_mod_cast h.unit)
end Scheme
end OriginGrid
end

-- Shift out common powers of three before using the integer gap for two exponentials.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma exp_gap (hx : x ≤ B) (he : Real.exp y + 1 ≤ Real.exp x) :
    1 ≤ Real.exp B * (x-y) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_sub_cancel] at h
  have hh : 1 ≤ Real.exp x * (x-y) := by linarith
  have hxy : y ≤ x := Real.exp_le_exp.mp (by linarith)
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (sub_nonneg.mpr hxy))

lemma exp_sep (hx : x ≤ B) (hy : y ≤ B) (hx' : Real.exp x = i)
    (hy' : Real.exp y = j) (he : x ≠ y) : 1 ≤ Real.exp B * |x-y| := by
  have hne : i ≠ j := fun e => he (Real.exp_injective (hx'.trans (e ▸ hy'.symm)))
  rcases hne.lt_or_gt with h|h
  · have hh := exp_gap hy (y:=x) (by rw [hx',hy'];exact_mod_cast h)
    rw [abs_sub_comm]
    exact hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hh := exp_gap hx (y:=y) (by rw [hx',hy'];exact_mod_cast h)
  exact hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

lemma exp_shift {e : Pt} (hk : k ≤ e.2) :
    Real.exp (L e - k * Real.log 3) = ((2^e.1*3^(e.2-k):ℕ):ℝ) := by
  have h1 := Real.exp_log (by norm_num : (0:ℝ)<2)
  have h2 := Real.exp_log (by norm_num : (0:ℝ)<3)
  rw [L,add_sub_assoc,← sub_mul,← Nat.cast_sub hk,Real.exp_add,
    Real.exp_nat_mul,Real.exp_nat_mul,h1,h2]
  norm_cast

lemma sep {e f : Pt} (ht : 1 ≤ t) (he : e.1 < 4*t) (hf : f.1 < 4*t)
    (hl : L e < L f) : 1 ≤ Real.exp (5*t) * (L f-L e) := by
  by_cases hd : 1 ≤ L f-L e
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hd
  let k := min e.2 f.2
  have hh : L f-k*Real.log 3 ≤ 5*t := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have h2 : (1:ℝ) ≤ t := by exact_mod_cast ht
    have h3 : (e.1:ℝ) < 4*t := by exact_mod_cast he
    have h4 : (f.1:ℝ) < 4*t := by exact_mod_cast hf
    unfold L at hd ⊢
    rcases min_choice e.2 f.2 with h|h <;> unfold k <;> rw [h] <;> nlinarith
  have hs := exp_sep hh (show L e-k*Real.log 3 ≤ 5*t by linarith)
    (exp_shift (e:=f) (min_le_right e.2 f.2)) (exp_shift (e:=e) (min_le_left e.2 f.2))
    (by linarith)
  rw [sub_sub_sub_cancel_right,abs_of_pos (sub_pos.mpr hl)] at hs
  exact hs
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

namespace Scheme
variable (h : Scheme t D X T)
include h

lemma unit2 : Real.log 3 ≤ (D:ℝ)*X := by
  have hh : (2:ℝ) ≤ (D:ℝ)*X := by exact_mod_cast le_trans (show 2 ≤ D by have := h.size;omega) (Nat.le_mul_of_pos_right _ h.xpos)
  exact le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by linarith)

lemma gap (R : Rack t) (hi : i < j) :
    1 ≤ Real.exp (5*t) * (ordY R D X T j - ordY R D X T i) := by
  have hm := h.increasing R hi
  have ha : L (cell R D X T i) < L (cell R D X T j) := by
    rw [← raw_L,← raw_L]
    exact mul_lt_mul_of_pos_right hm (Real.log_pos (by norm_num))
  have he : ∀ k, (cell R D X T k).1 < 4*t := fun _ => R.small _ (h.base _) _ (h.off _) _
  refine (sep h.tpos (he _) (he _) ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold ordY
  rw [← raw_L,← raw_L,← sub_mul,← sub_mul]
  exact mul_le_mul_of_nonneg_left h.unit2 (sub_nonneg.mpr hm.le)

lemma crude (R : Rack t) (hi : i < j) (hj : j ≤ X) :
    (j:ℝ)^2 - (i:ℝ)^2 ≤ Real.exp (11*t) * (ordY R D X T j - ordY R D X T i) := by
  have ht : (t:ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hj' : (j:ℝ) ≤ (t:ℝ)^3 := by exact_mod_cast hj.trans_eq h.cube
  have hp : (j:ℝ)^2 - (i:ℝ)^2 ≤ Real.exp (6*t) := by
    rw [show 6*(t:ℝ)=(6:ℕ)*(t:ℝ) by norm_num,Real.exp_nat_mul]
    calc
      _ ≤ (j:ℝ)^2 := sub_le_self _ (sq_nonneg _)
      _ ≤ ((Real.exp t)^3)^2 := by gcongr;exact hj'.trans (by gcongr)
      _ = _ := by ring
  rw [show 11*(t:ℝ)=6*t+5*t by ring,Real.exp_add,mul_assoc]
  exact hp.trans (le_mul_of_one_le_right (by positivity) (h.gap R hi))

end Scheme
end OriginGrid
end

-- For distant indices use the spacing of target ordinates instead of the integer gap.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma Scheme.far (h : Scheme t D X T) (R : Rack t) (hi : i < j) (hj : t ≤ j-i) :
    (j:ℝ)^2 - (i:ℝ)^2 ≤ Real.exp ((t:ℝ)/(j-i:ℕ)) * (ordY R D X T j - ordY R D X T i) := by
  let g : ℝ := (j-i:ℕ)
  let d := ordY R D X T j - ordY R D X T i
  have hg : (t:ℝ) ≤ g := by unfold g;exact_mod_cast hj
  have hgp : 0 < g := by unfold g;exact_mod_cast Nat.sub_pos_of_lt hi
  have hd : 0 < d := sub_pos.mpr (h.ord_lt R hi)
  have hh := (h.track R j).1
  have hk := (h.track R i).2
  have hu : 0 ≤ (D:ℝ)*X := by positivity
  have he : (T:ℝ)*t = 100*((D:ℝ)*X) := by exact_mod_cast h.relation
  have h1 : (ideal T i:ℝ)+T*g ≤ ideal T j := by unfold g;exact_mod_cast (ideal_step T i j hi.le).2
  have h2 : (ideal T i:ℝ)+((j:ℝ)^2-(i:ℝ)^2) ≤ ideal T j := by
    have hc : (ideal T i:ℝ)+ ((j^2-i^2:ℕ):ℝ) ≤ ideal T j :=
      by exact_mod_cast (ideal_step T i j hi.le).1
    rw [Nat.cast_sub (Nat.pow_le_pow_left hi.le 2)] at hc
    push_cast at hc
    exact hc
  have h3 : T*g ≤ 2*d := by
    unfold d
    linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg T)]
  have h4 : 2*((D:ℝ)*X) ≤ (t/g)*d := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hgp]
    linarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg t),congrArg (·*g) he,
      mul_nonneg hu hgp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t/g)) hd.le)
  change _ ≤ (t/g + 1)*d
  have h5 : (j:ℝ)^2-(i:ℝ)^2 ≤ d + 2*((D:ℝ)*X) := by unfold d;linarith
  linarith
end OriginGrid
end

-- The accumulated logarithmic loss is quadratic in t, uniformly in the omitted index.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def toll (t d : ℕ) : ℝ := (if d ∈ Icc 1 t then 11*(t:ℝ) else 0) + (t:ℝ)/d
lemma toll_nn (t d : ℕ) : 0 ≤ toll t d := by unfold toll;split <;> positivity
lemma toll_zero (t : ℕ) : toll t 0 = 0 := by simp [toll]

namespace Scheme
variable (h : Scheme t D X T)
include h

lemma total : ∑ d ∈ Icc 1 X, toll t d ≤ 15*(t:ℝ)^2 := by
  have ht : (1:ℝ) ≤ t := by exact_mod_cast h.tpos
  have hh := harmonic_le_one_add_log X
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have hr : (∑ d ∈ Icc 1 X, (d:ℝ)⁻¹) ≤ 4*t := by
    refine hh.trans ?_
    rw [h.cube,Nat.cast_pow,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<t by linarith)]
  have hc : ((Icc 1 X).filter fun d => d ∈ Icc 1 t).card ≤ t := by
    refine (card_le_card (show (Icc 1 X).filter (fun d => d ∈ Icc 1 t) ⊆ Icc 1 t
      from fun _ hd => (mem_filter.mp hd).2)).trans ?_
    simp
  simp only [toll,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv,← mul_sum]
  have hc' : (((Icc 1 X).filter fun d => d ∈ Icc 1 t).card:ℝ) ≤ t := by exact_mod_cast hc
  nlinarith

lemma gap_toll (R : Rack t) (hi : i < j) (hj : j ≤ X) :
    (j:ℝ)^2 - (i:ℝ)^2 ≤ Real.exp (toll t (j-i)) * (ordY R D X T j - ordY R D X T i) := by
  have hd := sub_nonneg.mpr (h.ord_lt R hi).le
  unfold toll
  split
  · refine (h.crude R hi hj).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hd)
    exact le_add_of_nonneg_right (by positivity)
  next ho =>
    rw [zero_add]
    simp only [mem_Icc] at ho
    exact h.far R hi (by omega)
end Scheme
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def fee (t i j : ℕ) := toll t (i-j)+toll t (j-i)

lemma Scheme.fee_sum (h : Scheme t D X T) (hi : i ≤ X) :
    ∑ j ∈ (Icc 1 X).erase i, fee t i j ≤ 30*(t:ℝ)^2 := by
  simp only [fee,sum_add_distrib]
  rw [show 30*(t:ℝ)^2=15*(t:ℝ)^2+15*(t:ℝ)^2 by ring]
  apply add_le_add
  · rw [← sum_filter_of_ne (p:=fun j : ℕ => j < i) (fun j _ h => by
      by_contra! he;rw [Nat.sub_eq_zero_of_le he,toll_zero] at h;exact h rfl)]
    refine (sum_le_sum_of_injOn (f:=fun j : ℕ => toll t (i-j)) (g:=toll t) (fun j : ℕ => i-j) ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => toll_nn _ _)).trans h.total
    · intro x hx y hy he;dsimp at he
      simp only [mem_coe,mem_filter] at hx hy
      omega
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      have := (mem_filter.mp hj).2
      exact mem_Icc.mpr (by omega)
  rw [← sum_filter_of_ne (p:=fun j => i < j) (fun j _ h => by
    by_contra! he;rw [Nat.sub_eq_zero_of_le he,toll_zero] at h;exact h rfl)]
  refine (sum_le_sum_of_injOn (f:=fun j : ℕ => toll t (j-i)) (g:=toll t) (fun j : ℕ => j-i) ?_ ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => toll_nn _ _)).trans h.total
  · intro x hx y hy he;dsimp at he
    simp only [mem_coe,mem_filter] at hx hy
    omega
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    simp only [mem_filter,mem_erase,mem_Icc] at hj
    exact mem_Icc.mpr (by omega)

lemma Scheme.pair (h : Scheme t D X T) (R : Rack t) (hi : i ≤ X) (hj : j ≤ X) (hij : i ≠ j) :
    |(j:ℝ)^2 - (i:ℝ)^2| ≤ Real.exp (fee t i j) * |ordY R D X T j - ordY R D X T i| := by
  unfold fee
  rcases hij.lt_or_gt with hlt|hlt
  · have hlt' : (i:ℝ)^2 ≤ (j:ℝ)^2 := by gcongr
    rw [abs_of_nonneg (sub_nonneg.mpr hlt'),abs_of_pos (sub_pos.mpr (h.ord_lt R hlt)),
      Nat.sub_eq_zero_of_le hlt.le,toll_zero,zero_add]
    exact h.gap_toll R hlt hj
  have hlt' : (j:ℝ)^2 ≤ (i:ℝ)^2 := by gcongr
  rw [abs_sub_comm,abs_sub_comm (ordY R D X T j),abs_of_nonneg (sub_nonneg.mpr hlt'),
    abs_of_pos (sub_pos.mpr (h.ord_lt R hlt)),Nat.sub_eq_zero_of_le hlt.le,toll_zero,add_zero]
  exact h.gap_toll R hlt hi
end OriginGrid
end

-- Bound the numerator distortion by a factorial estimate followed by a telescoping tail.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma prod_fac (X : ℕ) : ∏ i ∈ Icc 1 X, (i:ℝ) = X.factorial := by
  induction X with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega),ih,Nat.factorial_succ,Nat.cast_mul,mul_comm]

def overhead (T i : ℕ) := ((i:ℝ)^2+4*(T:ℝ)^2)/(i:ℝ)^2

lemma overhead_one (T : ℕ) (hi : 0 < i) : 1 ≤ overhead T i := by
  unfold overhead
  exact (one_le_div (by positivity)).mpr (le_add_of_nonneg_right (by positivity))

lemma over_begin (T : ℕ) :
    ∏ i ∈ Icc 1 T, overhead T i ≤ Real.exp (6*T) := by
  have h : ∀ i ∈ Icc 1 T, overhead T i ≤ 5*(T:ℝ)^2/(i:ℝ)^2 := by
    intro i hi
    have hi' := (mem_Icc.mp hi).2
    have hs : (i:ℝ)^2 ≤ (T:ℝ)^2 := by gcongr
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine (Finset.prod_le_prod₀ (fun i _ => by unfold overhead;positivity) h).trans ?_
  rw [prod_div_distrib,prod_const,prod_pow,prod_fac,mul_pow]
  simp only [Nat.card_Icc,Nat.add_sub_cancel]
  rw [← pow_mul, mul_comm 2 T,pow_mul,mul_div_assoc,← div_pow]
  have hp := Real.pow_div_factorial_le_exp T (by positivity) T
  have h5 : (5:ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  calc
    _ ≤ (Real.exp 4)^T * (Real.exp T)^2 := by gcongr
    _ = Real.exp (6*T) := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add];congr 1;push_cast;ring
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma over_step (T : ℕ) (hi : 0 < i) :
    overhead T (i+1) ≤ Real.exp (4*(T:ℝ)^2/i - 4*(T:ℝ)^2/(i+1)) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold overhead
  push_cast
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  field_simp
  nlinarith

lemma over_prod (ht : 0 < T) (hx : T ≤ X) :
    ∏ i ∈ Icc 1 X, overhead T i ≤ Real.exp (10*T - 4*(T:ℝ)^2/X) := by
  induction X, hx using Nat.le_induction with
  | base =>
    rw [show 10*T - 4*(T:ℝ)^2/T = 6*T by field_simp;ring]
    exact over_begin _
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega)]
    refine (mul_le_mul ih (over_step T (show 0 < n by omega)) (by unfold overhead;positivity)
      (by positivity)).trans ?_
    rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
    exact Real.exp_le_exp.mpr (by linarith)

lemma Scheme.overhead_bound (h : Scheme t D X T) (i : ℕ) :
    ∏ j ∈ (Icc 1 X).erase i, overhead T j ≤ Real.exp (10*T) := by
  have hh := h.margin
  have he := over_prod h.spos (show T ≤ X by omega)
  refine le_trans ?_ (he.trans (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))))
  by_cases hi : i ∈ Icc 1 X
  · rw [← prod_erase_mul _ _ hi]
    exact le_mul_of_one_le_right (prod_nonneg fun _ _ => by unfold OriginGrid.overhead;positivity)
      (overhead_one _ (mem_Icc.mp hi).1)
  rw [erase_eq_of_notMem hi]
end OriginGrid
end

-- The ideal quadratic grid has relative Lagrange weights bounded by two.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma first_nodes (X : ℕ) : range (X+1) = insert 0 (Icc 1 X) := by
  ext x
  simp only [mem_insert,mem_range,mem_Icc]
  omega

lemma abs_linear (hi : i ≤ X) :
    ∏ j ∈ (range (X+1)).erase i, |(j:ℝ)-i| =
      (i.factorial:ℝ)*(X-i).factorial := by
  induction X, hi using Nat.le_induction with
  | base =>
    rw [range_add_one,erase_insert (notMem_range_self),Nat.sub_self,Nat.factorial_zero,
      Nat.cast_one,mul_one,← prod_fac]
    refine prod_bij' (fun j _ => i-j) (fun j _ => i-j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_range] at hj
      exact mem_Icc.mpr (by omega)
    · intro j hj
      simp only [mem_Icc] at hj
      exact mem_range.mpr (by omega)
    · intro j hj; simp only [mem_range] at hj;omega
    · intro j hj; simp only [mem_Icc] at hj;omega
    · intro j hj
      have he := (mem_range.mp hj).le
      rw [Nat.cast_sub he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast he))]
  | succ n hn ih =>
    have hn' : n+1 ≠ i := by omega
    have hne : n+1 ∉ (range (n+1)).erase i := by simp
    rw [range_add_one,erase_insert_of_ne hn',prod_insert hne,ih,
      show n+1-i = (n-i)+1 by omega,Nat.factorial_succ,Nat.cast_mul,
      ← Nat.cast_sub (show i ≤ n+1 by omega),abs_of_nonneg (Nat.cast_nonneg _),
      show n+1-i = (n-i)+1 by omega]
    ring

lemma shifted (i X : ℕ) :
    (i.factorial:ℝ) * ∏ j ∈ Icc 1 X, ((j:ℝ)+i) = (X+i).factorial := by
  induction X with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega),← mul_assoc,ih,show n+1+i=n+i+1 by omega,
      Nat.factorial_succ,Nat.cast_mul]
    push_cast
    ring
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma abs_quad (hp : 0 < i) (hi : i ≤ X) :
    2 * ∏ j ∈ (range (X+1)).erase i, |(j:ℝ)^2-(i:ℝ)^2| =
      ((X+i).factorial:ℝ)*(X-i).factorial := by
  have he : 2*i.factorial*(∏ j ∈ (range (X+1)).erase i, ((j:ℝ)+i)) =
      (↑(X+i).factorial:ℝ) := by
    apply mul_right_cancel₀ (show (i:ℝ) ≠ 0 by positivity)
    calc
      _ = i.factorial * ((∏ j ∈ (range (X+1)).erase i, ((j:ℝ)+i))*((i:ℝ)+i)) := by ring
      _ = _ := by
        rw [prod_erase_mul _ (fun j : ℕ => (j:ℝ)+i) (mem_range.mpr (by omega)),first_nodes,
          prod_insert (by simp),Nat.cast_zero,zero_add,mul_left_comm,shifted,mul_comm]
  have ha : ∀ j : ℕ, |(j:ℝ)^2-(i:ℝ)^2|=|(j:ℝ)-i| *((j:ℝ)+i) := by
    intro j
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ j+i by positivity),mul_comm]
  simp_rw [ha]
  rw [prod_mul_distrib,abs_linear hi,← he]
  ring

lemma fac_balance (hi : i ≤ X) :
    (X.factorial:ℝ)^2 ≤ (X+i).factorial*((X-i).factorial:ℝ) := by
  have h1 := shifted (X-i) i
  rw [Nat.add_sub_of_le hi] at h1
  have h2 := shifted X i
  rw [add_comm i X] at h2
  have h3 : (∏ j ∈ Icc 1 i, ((j:ℝ)+(X-i:ℕ))) ≤ ∏ j ∈ Icc 1 i, ((j:ℝ)+X) := by
    apply Finset.prod_le_prod₀ (by intros;positivity)
    intro j _
    gcongr
    omega
  calc
    _ = X.factorial*((X-i).factorial * ∏ j ∈ Icc 1 i, ((j:ℝ)+(X-i:ℕ))) := by rw [h1,sq]
    _ ≤ X.factorial*((X-i).factorial * ∏ j ∈ Icc 1 i, ((j:ℝ)+X)) := by gcongr
    _ = _ := by rw [← h2];ring
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def den (X : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∏ j ∈ (range (X+1)).erase i, |f j - f i|

def massRatio (X : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∏ j ∈ (Icc 1 X).erase i, f j / |f j-f i|

lemma den_pos {f : ℕ → ℝ} (hf : StrictMono f) (X i : ℕ) : 0 < den X f i := by
  refine prod_pos fun j hj => abs_pos.mpr (sub_ne_zero.mpr ?_)
  exact hf.injective.ne (mem_erase.mp hj).1

lemma den_zero {f : ℕ → ℝ} (hf : StrictMono f) (h0 : f 0=0) (X : ℕ) :
    den X f 0 = ∏ j ∈ Icc 1 X, f j := by
  rw [den,first_nodes,erase_insert (by simp)]
  refine prod_congr rfl fun j hj => ?_
  rw [h0,sub_zero,abs_of_pos (h0 ▸ hf (show 0 < j from (mem_Icc.mp hj).1))]

lemma massRatio_eq {f : ℕ → ℝ} (hf : StrictMono f) (h0 : f 0=0) (hp : 0 < i) (hi : i ≤ X) :
    massRatio X f i = den X f 0 / den X f i := by
  have hpos : 0 < f i := h0 ▸ hf hp
  rw [massRatio,prod_div_distrib,den_zero hf h0,
    ← prod_erase_mul _ f (show i ∈ Icc 1 X from mem_Icc.mpr ⟨hp,hi⟩),den,
    first_nodes,erase_insert_of_ne hp.ne,prod_insert (by simp),h0,zero_sub,abs_neg,abs_of_pos hpos,
    mul_comm (f i),mul_div_mul_right _ _ hpos.ne']

def quad (i : ℕ) := (i:ℝ)^2

lemma quad_mono : StrictMono quad := by
  intro i j hij
  unfold quad
  gcongr

lemma quad_bound (hp : 0 < i) (hi : i ≤ X) : massRatio X quad i ≤ 2 := by
  have h0 : quad 0 = 0 := by simp [quad]
  rw [massRatio_eq quad_mono h0 hp hi,div_le_iff₀ (den_pos quad_mono _ _),den_zero quad_mono h0]
  unfold den quad
  rw [prod_pow,prod_fac,abs_quad hp hi]
  exact fac_balance hi
end OriginGrid
end

-- Return to the actual logarithms. Insert the origin as the zeroth node.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

def spot (R : Rack t) (D X T i : ℕ) : Pt :=
  if i=0 then (0,0) else cell R D X T i

def loc (R : Rack t) (D X T i : ℕ) : ℝ := L (spot R D X T i)

lemma loc_zero (R : Rack t) (D X T : ℕ) : loc R D X T 0 = 0 := by simp [loc,spot,L]

namespace Scheme
variable (h : Scheme t D X T)
include h

lemma loc_eq (R : Rack t) (hp : 0 < i) :
    loc R D X T i = ordY R D X T i * (Real.log 3 / ((D:ℝ)*X)) := by
  have hh : 0 < (D:ℝ)*X := by exact_mod_cast h.unit
  rw [loc,spot,ite_eq_right hp.ne',← raw_L,ordY,mul_assoc,mul_div_cancel₀ _ hh.ne']

lemma scale_pos : 0 < Real.log 3 / ((D:ℝ)*X) :=
  div_pos (Real.log_pos (by norm_num)) (by exact_mod_cast h.unit)

lemma loc_mono (R : Rack t) : StrictMono (loc R D X T) := by
  intro i j hij
  rw [h.loc_eq R (show 0 < j by omega)]
  by_cases hi : i=0
  · rw [hi,loc_zero]
    exact mul_pos (h.rough R j).1 h.scale_pos
  rw [h.loc_eq R (show 0 < i by omega)]
  exact mul_lt_mul_of_pos_right (h.ord_lt R hij) h.scale_pos

lemma loc_hi (R : Rack t) (hi : i ≤ X) : loc R D X T i ≤ 4*(X:ℝ)/D := by
  by_cases hp : i = 0
  · rw [hp,loc_zero];positivity
  have h1 : 10*(T:ℝ) ≤ X := by exact_mod_cast h.margin
  have h2 : (i:ℝ)^2 ≤ (X:ℝ)^2 := by gcongr
  have h3 : ordY R D X T i ≤ 2*(X:ℝ)^2 := by
    refine (h.rough R i).2.trans ?_
    nlinarith [sq_nonneg ((X:ℝ)-10*T),mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T)]
  have hd := h.dpos
  have hx := h.xpos
  rw [h.loc_eq R (show 0 < i by omega)]
  calc
    _ ≤ 2*(X:ℝ)^2 * (2 / ((D:ℝ)*X)) := by
      refine mul_le_mul h3 (div_le_div_of_nonneg_right ?_ (by positivity)) h.scale_pos.le (by positivity)
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    _ = _ := by field_simp;norm_num

lemma sign (R : Rack t) (i : ℕ) : W R.a R.b (spot R D X T i) = (-1)^i := by
  by_cases hp : i=0
  · simp [hp,W,spot]
  rw [spot,ite_eq_right hp]
  exact R.sign _ (h.base _) _ (h.off _) _
end Scheme
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma Scheme.one_term (h : Scheme t D X T) (R : Rack t) (hp : 0 < i) (hi : i ≤ X)
    (hj : j ∈ (Icc 1 X).erase i) :
    loc R D X T j / |loc R D X T j - loc R D X T i| ≤
      overhead T j * Real.exp (fee t i j) * (quad j / |quad j-quad i|) := by
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨hpj,hj⟩ := mem_Icc.mp hj
  have hq := abs_pos.mpr (sub_ne_zero.mpr (quad_mono.injective.ne hne))
  have hm : StrictMono (ordY R D X T) := fun _ _ hij => h.ord_lt R hij
  have hd := abs_pos.mpr (sub_ne_zero.mpr (hm.injective.ne hne))
  have he : 0 < quad j := by unfold quad;positivity
  rw [h.loc_eq R hpj,h.loc_eq R hp,← sub_mul,abs_mul,abs_of_pos h.scale_pos,
    mul_div_mul_right _ _ h.scale_pos.ne',← mul_div_assoc,div_le_div_iff₀ hd hq]
  have hc : overhead T j * quad j = (j:ℝ)^2 + 4*(T:ℝ)^2 := div_mul_cancel₀ _ he.ne'
  calc
    _ ≤ (overhead T j * quad j) * (Real.exp (fee t i j) * |ordY R D X T j-ordY R D X T i|) :=
      mul_le_mul ((h.rough R j).2.trans_eq hc.symm) (h.pair R hi hj hne.symm) hq.le
        (by rw [hc];positivity)
    _ = _ := by ring

lemma Scheme.ratio_bound (h : Scheme t D X T) (R : Rack t) (hp : 0 < i) (hi : i ≤ X) :
    massRatio X (loc R D X T) i ≤ Real.exp (10*T + 30*(t:ℝ)^2) * 2 := by
  have hn : ∀ j ∈ (Icc 1 X).erase i, 0 ≤ loc R D X T j / |loc R D X T j-loc R D X T i| :=
    fun _ _ => div_nonneg (L_nn _) (abs_nonneg _)
  refine (Finset.prod_le_prod₀ hn (fun j hj => h.one_term R hp hi hj)).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib,← Real.exp_sum,Real.exp_add]
  have hq : 0 ≤ massRatio X quad i := by
    unfold massRatio quad
    exact prod_nonneg fun j _ => by positivity
  exact mul_le_mul (mul_le_mul (h.overhead_bound i) (Real.exp_le_exp.mpr (h.fee_sum hi))
    (by positivity) (by positivity)) (quad_bound hp hi) hq (by positivity)
end OriginGrid
end

-- The signs are exactly those of the denominators in Lagrange interpolation at negative nodes.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma alt_den {f : ℕ → ℝ} (hf : StrictMono f) (hi : i ≤ X) :
    ∏ j ∈ (range (X+1)).erase i, (-f i - -f j) = (-1)^i * den X f i := by
  have h : ∀ j, -f i - -f j = (if j < i then (-1:ℝ) else 1) * |f j - f i| := by
    intro j
    split
    next hji => rw [abs_of_neg (sub_neg.mpr (hf hji))];ring
    next hji => rw [abs_of_nonneg (sub_nonneg.mpr (hf.monotone (le_of_not_gt hji)))];ring
  have he : ((range (X+1)).erase i).filter (fun j => j < i) = range i := by
    ext j
    simp only [mem_filter,mem_erase,mem_range]
    omega
  simp_rw [h]
  rw [prod_mul_distrib,prod_ite (fun _ => (-1:ℝ)) (fun _ => (1:ℝ)),he,prod_const,card_range,
    prod_const_one,mul_one]
  rfl

lemma alt_cancel {f : ℕ → ℝ} (hf : StrictMono f) (hk : k < X) :
    ∑ i ∈ range (X+1), (den X f i)⁻¹ * (-1)^i * f i^k = 0 := by
  let v := fun i => -f i
  have hv : Set.InjOn v ↑(range (X+1)) := by
    intro i _ j _ he
    exact hf.injective (neg_inj.mp he)
  have he := Lagrange.coeff_eq_sum hv (P:=Polynomial.X^k) (by
    rw [Polynomial.degree_X_pow,card_range]
    exact_mod_cast Nat.lt_succ_of_lt hk)
  simp only [card_range,Nat.add_sub_cancel,Polynomial.coeff_X_pow,ite_eq_right hk.ne',
    Polynomial.eval_X_pow] at he
  apply mul_left_cancel₀ (show (-1:ℝ)^k ≠ 0 by simp)
  rw [mul_zero,mul_sum,he]
  refine sum_congr rfl fun i hi => ?_
  unfold v
  rw [alt_den hf (Nat.le_of_lt_succ (mem_range.mp hi)),div_eq_mul_inv,mul_inv_rev,
    ← inv_pow,inv_neg,inv_one,← neg_one_mul (f i),mul_pow]
  ring
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma Scheme.count_bound (h : Scheme t D X T) : ((X:ℝ)+1)*2 ≤ Real.exp (10*(t:ℝ)^2) := by
  have h1 : (t:ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h2 : (X:ℝ) ≤ (Real.exp t)^3 := by rw [h.cube,Nat.cast_pow];gcongr
  have h3 : 4 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast h.tpos
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast h.xpos
  calc
    _ ≤ 4*(X:ℝ) := by linarith
    _ ≤ Real.exp 3 * (Real.exp t)^3 := by gcongr
    _ ≤ _ := by rw [← Real.exp_nat_mul,← Real.exp_add];apply Real.exp_le_exp.mpr;push_cast;nlinarith

lemma Scheme.sum_bound (h : Scheme t D X T) (R : Rack t) :
    (∑ i ∈ range (X+1), den X (loc R D X T) 0 / den X (loc R D X T) i)
      ≤ Real.exp (10*T+40*(t:ℝ)^2) := by
  let f := loc R D X T
  have hm := h.loc_mono R
  have hh : ∀ i ∈ range (X+1), den X f 0 / den X f i ≤ Real.exp (10*T+30*(t:ℝ)^2)*2 := by
    intro i hi
    by_cases hi0 : i=0
    · rw [hi0,div_self (den_pos hm X 0).ne']
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (by norm_num)
    have hip : 0 < i := by omega
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [← massRatio_eq hm (loc_zero R D X T) hip hi']
    exact h.ratio_bound R hip hi'
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,
    show 10*T+40*(t:ℝ)^2 = (10*T+30*(t:ℝ)^2)+10*(t:ℝ)^2 by ring,Real.exp_add (10*T+30*(t:ℝ)^2),mul_left_comm ((X:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left h.count_bound (Real.exp_pos _).le
end OriginGrid
end

-- Normalize to a probability and retain the origin mass bound.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

structure Balanced (R : Rack t) (D X T : ℕ) (u : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ u i
  total : ∑ i ∈ range (X+1), u i = 1
  zero : Real.exp (-(10*T+40*(t:ℝ)^2)) ≤ u 0
  vanish : ∀ k < X, ∑ i ∈ range (X+1), u i * W R.a R.b (spot R D X T i) * loc R D X T i^k = 0

lemma Scheme.balanced (h : Scheme t D X T) (R : Rack t) :
    ∃ u, Balanced R D X T u := by
  let f := loc R D X T
  let v := fun i => den X f 0 / den X f i
  let S := ∑ i ∈ range (X+1), v i
  have hv : ∀ i, 0 < v i := fun i =>
    div_pos (den_pos (h.loc_mono R) X 0) (den_pos (h.loc_mono R) X i)
  have hs : 0 < S := sum_pos (fun i _ => hv i) ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨fun i => v i / S, fun i => (div_pos (hv i) hs).le,?_,?_,?_⟩
  · rw [← sum_div];exact div_self hs.ne'
  · have hv0 : v 0 = 1 := div_self (den_pos (h.loc_mono R) X 0).ne'
    rw [hv0,Real.exp_neg,one_div]
    exact inv_anti₀ hs (h.sum_bound R)
  intro k hk
  have he := alt_cancel (h.loc_mono R) hk
  calc
    _ = den X f 0 / S * (∑ i ∈ range (X+1), (den X f i)⁻¹ * (-1)^i * f i^k) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [h.sign R]
      unfold v f
      ring
    _ = 0 := by unfold f;rw [he,mul_zero]
end OriginGrid
end

-- The transversal perturbation is small enough to use just the constant Taylor term.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}

lemma exp_aux : 1/10 ≤ Real.exp (-1-1) := by
  rw [show (-1-1:ℝ) = -(1+1) by ring,Real.exp_neg,Real.exp_add,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by nlinarith [Real.exp_one_lt_three,Real.exp_pos 1])

lemma tail2 {a b : ℂ} (hr : 1 ≤ r) (hx : 10*r ≤ X) (ha : ‖a‖ ≤ r)
    (hb : ‖b‖ ≤ r * Real.exp (-20*r)) :
    ‖Complex.exp a * Complex.exp b - truncE X a‖ ≤ Real.exp (-r) := by
  have ha' : ‖a‖ ≤ (X:ℝ) * Real.exp (-1-1) := ha.trans
    ((show r ≤ (X:ℝ)*(1/10) by linarith).trans (mul_le_mul_of_nonneg_left exp_aux (by positivity)))
  have ta := tail (r:=r) (u:=1) (by norm_num) (by linarith) ha'
  have hb' : ‖b‖ ≤ ((1:ℕ):ℝ) * Real.exp (-1-10*r) := by
    refine hb.trans ?_
    rw [Nat.cast_one,one_mul]
    calc
      _ ≤ Real.exp r * Real.exp (-20*r) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp r]) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith)
  have tb := tail (r:=r) (u:=10*r) (by linarith) (by push_cast;linarith) hb'
  simp only [truncE,range_one,sum_singleton,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at tb
  have hc := (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ha)
  rw [show Complex.exp a * Complex.exp b - truncE X a =
    Complex.exp a * (Complex.exp b - 1) + (Complex.exp a - truncE X a) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (mul_le_mul hc tb (norm_nonneg _) (by positivity)) ta).trans ?_
  have h2 := Real.one_le_exp (show 0 ≤ r by linarith)
  calc
    _ ≤ Real.exp (2+r) * Real.exp (-10*r) := by
      rw [Real.exp_add]
      have he : 4 ≤ Real.exp 2 := by
        rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
        nlinarith [Real.exp_one_gt_two]
      have h3 : Real.exp r * 2 + 2 ≤ Real.exp 2 * Real.exp r := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-10*r)).le]
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}
  {u : ℕ → ℝ} {R : Rack t} {s c : ℂ} {γ κ H : ℝ}

lemma Balanced.trunc (hu : Balanced R D X T u) (s : ℂ) :
    ∑ i ∈ range (X+1), (u i:ℂ) * ((W R.a R.b (spot R D X T i):ℂ) *
      truncE X (s*loc R D X T i)) = 0 := by
  simp only [truncE,← mul_assoc,Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  have hh := congrArg (fun t : ℝ => (t:ℂ)) (hu.vanish k (mem_range.mp hk))
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zero] at hh
  calc
    _ = (∑ i ∈ range (X+1), (u i:ℂ) * (W R.a R.b (spot R D X T i):ℂ) *
        (loc R D X T i:ℂ)^k) * (s^k/k.factorial) := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_pow]
      ring
    _ = 0 := by rw [hh,zero_mul]

lemma Balanced.small (hu : Balanced R D X T u) (h : Scheme t D X T)
    (hr : 1 ≤ r) (hx : 10*r ≤ X) (hd : 8*(X:ℝ)/D ≤ r)
    (hs : ‖s‖ ≤ 2) (hc : ‖c‖ ≤ Real.exp (-20*r)) :
    ‖∑ i ∈ range (X+1), (u i:ℂ) * ((W R.a R.b (spot R D X T i):ℂ) *
      (Complex.exp (s*loc R D X T i) * Complex.exp (c*(spot R D X T i).1)))‖ ≤ Real.exp (-r) := by
  conv_lhs =>
    arg 1
    rw [← sub_zero (∑ i ∈ range (X+1), _),← hu.trunc s,← sum_sub_distrib]
  simp only [← mul_sub]
  refine avg_norm (fun i _ => hu.nn i) hu.total (fun i hi => ?_)
  have hs' : ‖(W R.a R.b (spot R D X T i):ℂ)‖ = 1 :=
    by simp [W,Complex.norm_real,Real.norm_eq_abs,R.a1,R.b1]
  rw [norm_mul,hs',one_mul]
  have h1 := h.loc_hi R (Nat.le_of_lt_succ (mem_range.mp hi))
  have h2 : 2*loc R D X T i ≤ r := by rw [div_eq_mul_inv] at h1 hd;linarith
  have h3 : 0 ≤ loc R D X T i := L_nn _
  apply tail2 hr hx
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h3]
    exact (mul_le_mul_of_nonneg_right hs h3).trans h2
  rw [norm_mul,Complex.norm_natCast,mul_comm]
  have h4 : ((spot R D X T i).1:ℝ) ≤ r := by
    unfold loc at h2
    linarith [L_lower (spot R D X T i),Nat.cast_nonneg (spot R D X T i).2 (α:=ℝ)]
  exact mul_le_mul h4 hc (norm_nonneg _) (by linarith)
end OriginGrid
end

-- Multiplying finitely supported sums amplifies the decay while adding support radii.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}
  {u : ℕ → ℝ} {R : Rack t} {s c : ℂ} {γ κ H : ℝ}

def chart (R : Rack t) (D X T : ℕ) (u : ℕ → ℝ) (s z w : ℂ) :=
  ∑ i ∈ range (X+1), (u i:ℂ)*waveTerm s z w (spot R D X T i)

lemma Balanced.chart_bound (hu : Balanced R D X T u) (h : Scheme t D X T)
    (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1)
    (hn : 10 ≤ N) (hh : 20*r ≤ κ*Real.log N)
    (hr : 1 ≤ r) (hx : 10*r ≤ X) (hd : 8*(X:ℝ)/D ≤ r)
    (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ∃ j ≤ N^3, ∀ x ∈ Set.Icc (0:ℝ) 1, ‖chart R D X T u (slot x j) z w‖ ≤ Real.exp (-r) := by
  obtain ⟨y,c,hy,hj,hc',hz',hw'⟩ := align hl hc hk hn (by linarith) R.a1 R.b1 hz hw
  refine ⟨_,hj,fun x hx' => ?_⟩
  simp only [chart,waveTerm_eq _ _ hz' hw']
  exact hu.small h hr hx hd (red_slot hy hx') (hc'.trans (Real.exp_le_exp.mpr (by linarith)))

structure AtomSum (x y : ℝ) (G : ℂ → ℂ → ℂ → ℂ) where
  ι : Type
  S : Finset ι
  a : ι → Pt
  b : ι → ℝ
  i0 : ι
  origin : i0 ∈ S
  zero : a i0 = (0,0)
  mass : Real.exp (-y) ≤ b i0
  nn : ∀ i ∈ S, 0 ≤ b i
  total : ∑ i ∈ S, b i = 1
  support : ∀ i ∈ S, L (a i) ≤ x
  eval : ∀ s z w, ∑ i ∈ S, (b i:ℂ)*waveTerm s z w (a i) = G s z w

def Balanced.atoms (hu : Balanced R D X T u) (h : Scheme t D X T) :
    AtomSum (4*(X:ℝ)/D) (10*T+40*(t:ℝ)^2) (chart R D X T u) where
  ι := ℕ
  S := range (X+1)
  a := spot R D X T
  b := u
  i0 := 0
  origin := by simp
  zero := by simp [spot]
  mass := hu.zero
  nn := fun i _ => hu.nn i
  total := hu.total
  support := fun _ hi => h.loc_hi R (Nat.le_of_lt_succ (mem_range.mp hi))
  eval := fun _ _ _ => rfl
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}
  {u : ℕ → ℝ} {R : Rack t} {s c : ℂ} {γ κ H : ℝ}
  {G : ℂ → ℂ → ℂ → ℂ}

lemma AtomSum.iterate (a : AtomSum x y G) (d : ℕ) :
    Nonempty (AtomSum (d*x) (d*y) (fun s z w => (G s z w)^d)) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero]
    exact ⟨⟨ℕ,{0},fun _ => (0,0),fun _ => 1,0,by simp,rfl,by simp,by simp,
      by simp,by simp [L],by simp [waveTerm,L]⟩⟩
  | succ d ih =>
    obtain ⟨b⟩ := ih
    simp only [Nat.cast_succ,add_mul,one_mul,pow_succ]
    refine ⟨⟨b.ι × a.ι, b.S ×ˢ a.S,fun i => b.a i.1+a.a i.2,fun i => b.b i.1*a.b i.2,
      (b.i0,a.i0),mem_product.mpr ⟨b.origin,a.origin⟩,?_,?_,?_,?_,?_,?_⟩⟩
    · simp [a.zero,b.zero]
    · rw [neg_add,Real.exp_add]
      exact mul_le_mul b.mass a.mass (by positivity) (b.nn _ b.origin)
    · intro i hi
      exact mul_nonneg (b.nn _ (mem_product.mp hi).1) (a.nn _ (mem_product.mp hi).2)
    · rw [sum_product]
      simp only [← mul_sum,a.total,mul_one,b.total]
    · intro i hi
      rw [L_add]
      exact add_le_add (b.support _ (mem_product.mp hi).1) (a.support _ (mem_product.mp hi).2)
    · intro s z w
      rw [sum_product,← b.eval s z w,← a.eval s z w,Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_mul,wave_add_pt]
      ring
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}
  {u : ℕ → ℝ} {R : Rack t} {s c : ℂ} {γ κ H : ℝ}
  {G : ℂ → ℂ → ℂ → ℂ}

lemma AtomSum.realize (a : AtomSum x y G) (hn : 0 < N) (hx : x ≤ Real.log N) :
    ∃ u, Mass N u ∧ Real.exp (-y) ≤ u (0,0) ∧ ∀ s z w, PhaseGrid.eval N u s z w = G s z w := by
  let u := fun e => ∑ i ∈ a.S, if a.a i = e then a.b i else 0
  have h0 : ∀ e, ∀ i ∈ a.S, 0 ≤ (if a.a i = e then a.b i else 0) := by
    intro e i hi
    split
    · exact a.nn i hi
    · exact le_rfl
  have he : ∀ i ∈ a.S, a.a i ∈ sample N := fun i hi => (mem_sample hn).mpr ((a.support i hi).trans hx)
  refine ⟨u,⟨fun e _ => sum_nonneg (h0 e),?_⟩,?_,?_⟩
  · unfold u
    rw [sum_comm,← a.total]
    refine sum_congr rfl fun i hi => ?_
    simp [he i hi]
  · refine le_trans ?_ (single_le_sum (h0 _) a.origin)
    simpa [a.zero] using a.mass
  · intro s z w
    simp only [PhaseGrid.eval,u,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
      Finset.sum_mul,ite_mul,zero_mul]
    rw [sum_comm,← a.eval]
    refine sum_congr rfl fun i hi => ?_
    simp [he i hi]
end OriginGrid
end

-- Protection precludes this construction whenever the allowed loss at zero is too large.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}
  {u : ℕ → ℝ} {R : Rack t} {s c : ℂ} {γ κ H : ℝ}
  {G : ℂ → ℂ → ℂ → ℂ}

lemma Scheme.forces (h : Scheme t D X T) (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1)
    (hn : 10 ≤ N) (hh : 20*r ≤ κ*Real.log N)
    (hr : 1 ≤ r) (hx : 10*r ≤ X) (hd : 8*(X:ℝ)/D ≤ r)
    (hy : d*(4*(X:ℝ)/D) ≤ Real.log N) (ha : A*Real.log N < d*r)
    {g : ℕ → ℝ} (hp : Protect g A) : g N ≤ d*(10*T+40*(t:ℝ)^2) := by
  obtain ⟨R⟩ := rack t
  obtain ⟨v,hv⟩ := h.balanced R
  obtain ⟨a⟩ := (hv.atoms h).iterate d
  have hn0 : 0 < N := by omega
  obtain ⟨u,hu,hm,he⟩ := a.realize hn0 hy
  by_contra! hg
  obtain ⟨z,w,hz,hw,hs⟩ := hp N (by omega) u hu ((Real.exp_le_exp.mpr (neg_le_neg hg.le)).trans hm)
  obtain ⟨j,hj,hc'⟩ := hv.chart_bound h hl hc hk hn hh hr hx hd hz hw
  have hu' : height N u j z w ≤ Real.exp (d*(-r)) := by
    apply height_le
    intro x hx'
    rw [he,norm_pow,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc' x hx') _
  have hh' := (hs j hj).trans hu'
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn0),Real.exp_le_exp] at hh'
  linarith
end OriginGrid
end

-- Take the integer part of the cube root of log N. Constants depend only on the protection exponent.
noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}
  {u : ℕ → ℝ} {R : Rack t} {s c : ℂ} {γ κ H : ℝ}
  {G : ℂ → ℂ → ℂ → ℂ}

lemma choose_scheme (hd : 1000 ≤ D) (hh : 0 < H) (hh' : (1000*(D:ℝ))^3 ≤ H) :
    ∃ t X T, Scheme t D X T ∧ (X:ℝ) ≤ H ∧ H ≤ 8*X ∧ (t:ℝ)^2 ≤ H^(2/3:ℝ) := by
  let t := ⌊root H⌋₊
  have hu := root_pos hh
  have he := root_cube hh.le
  have ht : (t:ℝ) ≤ root H := Nat.floor_le hu.le
  have ht' : root H < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have ht0 : 1000*D ≤ t := by
    apply Nat.le_floor
    push_cast
    by_contra! h
    exact (pow_lt_pow_left₀ h hu.le (by decide : 3 ≠ 0)).not_ge (he.symm ▸ hh')
  have ht1 : 0 < t := by omega
  have ht2 : 1 ≤ (t:ℝ) := by exact_mod_cast ht1
  refine ⟨t,t^3,100*D*t^2,⟨ht1,hd,rfl,rfl,?_⟩,?_,?_,?_⟩
  · nlinarith [Nat.mul_le_mul_right (t^2) ht0]
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) ht _).trans_eq he
  · rw [Nat.cast_pow]
    have h1 := pow_le_pow_left₀ hu.le (show root H ≤ 2*t by linarith) 3
    linarith
  · rw [← root_sq hh.le];gcongr
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}
  {u : ℕ → ℝ} {R : Rack t} {s c : ℂ} {γ κ H : ℝ}
  {G : ℂ → ℂ → ℂ → ℂ}

lemma forced_tail (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1)
    (hg : 0 < γ) (hg' : 20*γ ≤ κ) (hg'' : 80*γ ≤ 1)
    (hd : A < d*γ) (hd' : 4*d ≤ D) (hD : 1000 ≤ D) (hD' : 8 ≤ γ*D)
    {g : ℕ → ℝ} (hp : Protect g A) :
    ∀ᶠ N : ℕ in atTop, g N ≤ d*(1000*(D:ℝ)+40)*(Real.log N)^(2/3:ℝ) := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10,ht.eventually (eventually_ge_atTop ((1000*(D:ℝ))^3)),
    ht.eventually (eventually_ge_atTop (1/γ))] with N hn hh hh'
  have hH : 0 < Real.log N := by linarith [log_half (N:=N) (by omega)]
  obtain ⟨t,X,T,hs,h1,h2,h3⟩ := choose_scheme hD hH hh
  have h4 : 1 ≤ γ*Real.log N := by rw [mul_comm];exact (div_le_iff₀ hg).mp hh'
  have h5 : 20*(γ*Real.log N) ≤ κ*Real.log N := by
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hg' hH.le
  have h6 : 10*(γ*Real.log N) ≤ X := by
    linarith [mul_le_mul_of_nonneg_right hg'' hH.le]
  have h7 : 8*(X:ℝ)/D ≤ γ*Real.log N := by
    rw [div_le_iff₀ (show (0:ℝ) < D by exact_mod_cast hs.dpos)]
    linarith [mul_le_mul_of_nonneg_right hD' hH.le]
  have h8 : d*(4*(X:ℝ)/D) ≤ Real.log N := by
    rw [← mul_div_assoc,div_le_iff₀ (show (0:ℝ) < D by exact_mod_cast hs.dpos)]
    have he : 4*(d:ℝ) ≤ D := by exact_mod_cast hd'
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg X),mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D)]
  have h9 : A*Real.log N < d*(γ*Real.log N) := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hd hH
  refine (hs.forces hl hc hk hn h5 h4 h6 h7 h8 h9 hp).trans ?_
  rw [hs.shape]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ d*(1000*(D:ℝ)+40) by positivity)]
end OriginGrid
end

noncomputable section
namespace OriginGrid
open PhaseGrid
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m n i j k l a b d t D K Q X Y T N : ℕ} {x y A B C v r ε : ℝ}
  {z w : ℂ} {P F : ℝ → ℝ}
  {u : ℕ → ℝ} {R : Rack t} {s c : ℂ} {γ κ H : ℝ}
  {G : ℂ → ℂ → ℂ → ℂ}

lemma absorb_initial {g : ℕ → ℝ}
    (ht : ∀ᶠ N : ℕ in atTop, g N ≤ C*(Real.log N)^(2/3:ℝ)) : ∃ B > 0, Mild g B := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ht
  let f := fun N : ℕ => g N / (Real.log N)^(2/3:ℝ)
  obtain ⟨K,hK⟩ := ((Set.finite_Iio M).image f).bddAbove
  refine ⟨max 1 (max K C),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro N hn
  have h0 : 0 < Real.log N := by linarith [log_half hn]
  have h1 : 0 < (Real.log N)^(2/3:ℝ) := by positivity
  rcases lt_or_ge N M with hm|hm
  · apply (div_le_iff₀ h1).mp
    exact (show f N ≤ K from hK ⟨N,hm,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact (hM N hm).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h1.le)

lemma necessity {g : ℕ → ℝ} (hp : Protect g A) (hl : Lower C) (hc : 0 < C) :
    ∃ B > 0, Mild g B := by
  let κ := 1/(2*(C+1))
  have hk : 2*κ*(C+1) = 1 := by unfold κ;field_simp
  have hk' : 0 < κ := by unfold κ;positivity
  let γ := min (κ/20) (1/80)
  have hg : 0 < γ := by unfold γ;positivity
  have hg' : 20*γ ≤ κ := by unfold γ;linarith [min_le_left (κ/20) (1/80)]
  have hg'' : 80*γ ≤ 1 := by unfold γ;linarith [min_le_right (κ/20) (1/80)]
  obtain ⟨d,hd⟩ := exists_nat_gt (A/γ)
  let D := 1000 + 4*d + ⌈8/γ⌉₊
  have hD : 8/γ ≤ (D:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈8/γ⌉₊ ≤ D by unfold D;omega))
  rw [div_le_iff₀ hg,mul_comm] at hD
  exact absorb_initial (forced_tail hl hc hk hg hg' hg'' ((div_lt_iff₀ hg).mp hd)
    (by unfold D;omega) (by unfold D;omega) hD hp)
end OriginGrid
end

namespace OriginGrid
open PhaseGrid
lemma height_id (N : ℕ) (u : ℕ × ℕ → ℝ) (j : ℕ) (z w : ℂ) :
    sSup ((fun x : ℝ => ‖∑ t ∈ sample N, (u t : ℂ)*z^t.1*w^t.2 *
      Complex.exp (((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1*3^t.2))‖) '' Set.Icc 0 1)
      = height N u j z w := by
  simp only [height,eval,waveTerm,slot,log_num,mul_assoc]
end OriginGrid

theorem Conjectures.TriangleLogSaving.Uh06 : (open scoped Classical in
let S := fun N : ℕ => (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
 (fun t => 2^t.1 * 3^t.2 ≤ N)
let prob := fun (N : ℕ) (u : ℕ × ℕ → ℝ) => (∀ t ∈ S N, 0 ≤ u t) ∧
 (∑ t ∈ S N, u t) = 1
let R := fun (N : ℕ) (u : ℕ × ℕ → ℝ) (j : ℕ) (z w : ℂ) =>
 sSup ((fun x : ℝ => ‖∑ t ∈ S N, (u t : ℂ)*z^t.1*w^t.2 *
 Complex.exp (((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1*3^t.2))‖) '' Set.Icc 0 1)
∀ h : ℕ → ℝ, (∀ n : ℕ, 2 ≤ n → 0 ≤ h n) →
((∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N → ∀ u, prob N u → Real.exp (-h N) ≤ u (0,0) →
 ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ ∀ j : ℕ, j ≤ N^3 → (N:ℝ)^(-A) ≤ R N u j z w) ↔
 (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → h N ≤ C*(Real.log N)^(2/3:ℝ)))) := by
  dsimp only
  intro h _
  constructor
  · rintro ⟨A,_,ha⟩
    obtain ⟨C,hc,hl⟩ := PhaseGrid.lower_exists
    refine OriginGrid.necessity (A:=A) (g:=h) ?_ hl hc
    intro N hn u hu h0
    obtain ⟨z,w,hz,hw,hj⟩ := ha N hn u ⟨hu.nn,hu.sum⟩ h0
    refine ⟨z,w,hz,hw,fun j hj' => ?_⟩
    rw [← OriginGrid.height_id]
    exact hj j hj'
  · rintro ⟨C,hc,hm⟩
    obtain ⟨A,ha,hp⟩ := OriginGrid.sufficiency (h:=h) hc hm
    refine ⟨A,ha,fun N hn u hu h0 => ?_⟩
    obtain ⟨z,w,hz,hw,hj⟩ := hp N hn u ⟨hu.1,hu.2⟩ h0
    refine ⟨z,w,hz,hw,fun j hj' => ?_⟩
    exact (hj j hj').trans_eq (OriginGrid.height_id N u j z w).symm
