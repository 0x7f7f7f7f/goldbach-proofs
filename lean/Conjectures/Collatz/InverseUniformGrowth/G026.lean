import Conjectures.Collatz.InverseUniformGrowth.G022
import Conjectures.Collatz.InverseUniformGrowth.G034
import Mathlib.Data.ZMod.ValMinAbs
section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Prefix MathFind.Full Finset Real

variable {m d t r : ℕ} {v u : Ring3 m}

def centre (v : Ring3 m) : ℝ := (v.valMinAbs : ℝ)/3^m
def scaled (d : ℕ) (v : Ring3 m) : ℝ := 2^d * centre v

theorem centre_bound (v : Ring3 m) : |centre v| ≤ 1/2 := by
  have hh := v.valMinAbs_mem_Ioc
  have h₁ : |v.valMinAbs| * 2 ≤ ((3^m:ℕ):ℤ) := by
    rw [show |v.valMinAbs| * 2 = |v.valMinAbs * 2| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℤ)<2)]]
    exact abs_le.mpr ⟨hh.1.le,hh.2⟩
  rw [centre,abs_div,abs_of_pos (by positivity : (0:ℝ)<3^m),
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast h₁

theorem scaled_bound (d : ℕ) (v : Ring3 m) : |scaled d v| ≤ 2^d := by
  rw [scaled,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^d)]
  exact mul_le_of_le_one_right (by positivity) ((centre_bound v).trans (by norm_num))

theorem centre_injective (m : ℕ) : Function.Injective (centre (m:=m)) := by
  intro u v he
  apply ZMod.valMinAbs_inj.mp
  unfold centre at he
  exact_mod_cast (div_left_inj₀ (by positivity : (3:ℝ)^m ≠ 0)).mp he

theorem scaled_injective (d m : ℕ) : Function.Injective (scaled d (m:=m)) :=
  fun _ _ h => centre_injective _ (mul_left_cancel₀ (by positivity : (2:ℝ)^d ≠ 0) h)

theorem centre_zero (m : ℕ) : centre (0:Ring3 m) = 0 := by simp [centre,ZMod.valMinAbs_zero]

theorem centre_nonzero (h : v ≠ 0) : centre v ≠ 0 :=
  fun e => h (centre_injective _ (e.trans (centre_zero _).symm))

structure OpenRun (d t : ℕ) (v : Ring3 m) : Prop where
  pos : d ≤ t
  grid : d ∣ t
  nonzero : v ≠ 0
  divides : (2:ℤ)^(t-d) ∣ v.valMinAbs

structure Canonical (d t : ℕ) (v : Ring3 m) : Prop extends OpenRun d t v where
  stop : ¬ (2:ℤ)^t ∣ v.valMinAbs

theorem after_div {a : ℤ} (h : v.valMinAbs = (2:ℤ)^t * a) (r : ℕ) :
    advance t r v = (3:Ring3 m)^r * (a:Ring3 m) := by
  have he : v = (2:Ring3 m)^t * (a:Ring3 m) := by
    rw [← ZMod.coe_valMinAbs v,h]
    push_cast
    rfl
  apply scale_cancel t
  rw [after_eq,he,mul_left_comm]

theorem short_div {a : ℤ} (ht : d ≤ t)
    (h : v.valMinAbs = (2:ℤ)^(t-d) * a) (r : ℕ) :
    (2:Ring3 m)^d * advance t r v = (3:Ring3 m)^r * (a:Ring3 m) := by
  have he : advance (t-d) r v = (3:Ring3 m)^r * (a:Ring3 m) := after_div h r
  apply scale_cancel (t-d)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ht,after_eq,← he,after_eq]

theorem Canonical.motion (h : Canonical d t v) (hr : r ≤ t) :
    ∃ c : ℤ, Motion d (scaled d (advance t r v)) ⟨t,r,c⟩ (scaled d v) := by
  obtain ⟨a,ha⟩ := h.divides
  let b := (advance t r v).valMinAbs
  have hd : ((3^m:ℕ):ℤ) ∣ (3:ℤ)^r * a - 2^d * b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (b : Ring3 m) = advance t r v from ZMod.coe_valMinAbs _,
      short_div h.pos ha,sub_self]
  obtain ⟨c,hc⟩ := hd
  have hn : ¬ (2:ℤ)^d ∣ c := by
    intro h₁
    have h₂ : (2:ℤ)^d ∣ 3^r*a :=
      (dvd_sub_left (dvd_mul_right _ _)).mp (hc.symm ▸ dvd_mul_of_dvd_right h₁ _)
    have h₃ := (prime23.pow).dvd_of_dvd_mul_left h₂
    exact h.stop (by
      rw [ha]
      simpa only [← pow_add,Nat.sub_add_cancel h.pos] using
        mul_dvd_mul_left ((2:ℤ)^(t-d)) h₃)
  refine ⟨c,h.pos,hr,hn,scaled_bound _ _,?_⟩
  change (3:ℝ)^r * scaled d v = 2^t * (scaled d (advance t r v) + (c:ℝ))
  have hf : (3:ℝ)^r * a - 2^d * (b:ℝ) = 3^m * c := by exact_mod_cast hc
  have hp : (2:ℝ)^d * v.valMinAbs = 2^t * (a:ℝ) := by
    rw [ha]
    push_cast
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h.pos]
  unfold scaled centre
  change (3:ℝ)^r * (2^d * ((v.valMinAbs:ℝ)/3^m)) =
    2^t * (2^d * ((b:ℝ)/3^m) + (c:ℝ))
  field_simp
  linear_combination (3:ℝ)^r * hp + (2:ℝ)^t * hf

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Prefix Finset Real

variable {d t r m B : ℕ} {v : Ring3 m}

theorem phase_integer (a : ℤ) (m : ℕ) :
    phase (a:Ring3 m) = Complex.exp ((a:ℂ) * (2 * π * Complex.I) / (3:ℂ)^m) := by
  let q := (a:Ring3 m)
  have he : ((3^m:ℕ):ℤ) ∣ a - (q.val:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact sub_self q
  obtain ⟨n,hn⟩ := he
  have hh : (a:ℂ) - (q.val:ℂ) = 3^m*(n:ℂ) := by exact_mod_cast hn
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-n,?_⟩
  change (q.val:ℂ) * _ / _ = _
  push_cast
  field_simp
  linear_combination -hh

theorem phase_eval (n : ℕ) (v : Ring3 m) :
    phase (v * (n:Ring3 m)) = Complex.exp
      (((centre v*n*(2*π):ℝ):ℂ)*Complex.I) := by
  have he : v * (n:Ring3 m) = ((v.valMinAbs * n : ℤ) : Ring3 m) := by
    rw [Int.cast_mul,ZMod.coe_valMinAbs,Int.cast_natCast]
  rw [he,phase_integer,centre]
  push_cast
  congr 1
  ring

def gap (d t : ℕ) := t-d-4
def cloud (d t r : ℕ) : Block where
  t := t
  r := r
  alphabet := (range (2^gap d t)).image (fun j => 2^d*j)
  inhabited := ⟨_,mem_image.mpr ⟨0,mem_range.mpr (by positivity),rfl⟩⟩
  distinguish := by
    intro a ha b hb h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    by_cases ht : d ≤ t
    · have hv : 2^(gap d t) ≤ (2:ℕ)^(t-d) :=
        pow_le_pow_right₀ (by decide) (by unfold gap; omega)
      rw [show (2:ℕ)^t = 2^d*2^(t-d) by rw [← pow_add,Nat.add_sub_of_le ht]] at h
      rw [(Nat.ModEq.mul_left_cancel' (by positivity) h).eq_of_lt_of_lt
        ((mem_range.mp hu).trans_le hv) ((mem_range.mp hw).trans_le hv)]
    · have he : gap d t = 0 := by unfold gap; omega
      simp [he] at hu hw
      rw [hu,hw]

theorem cloud_size (d t r : ℕ) : (cloud d t r).alphabet.card = 2^gap d t := by
  simp only [cloud,card_image_of_injOn (show Function.Injective
    (fun j : ℕ => 2^d*j) from fun _ _ he => Nat.eq_of_mul_eq_mul_left (by positivity) he).injOn,
    card_range]

theorem cloud_row (hb : d+4 ≤ B) (ht : d+4 ≤ t) (h₁ : t ≤ 8*r) (h₂ : 2*r ≤ t) :
    Row B (cloud d t r) := by
  refine ⟨(by change 0<t;omega),(by change r≤t;omega),
    Or.inr ⟨h₁,h₂,?_,?_⟩⟩
  · rw [cloud_size,← pow_add]
    apply pow_le_pow_right₀ (by decide)
    change t ≤ B+gap d t
    unfold gap
    omega
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    change 2^d*j ≤ 2^t
    exact (Nat.mul_le_mul_left _ (mem_range.mp hj).le).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by unfold gap; omega))

theorem cloud_zero (ht : 8*(d+4) ≤ t) (hr : 2*r ≤ t) :
    shortfall (cloud d t r) = 0 := by
  rw [shortfall,max_eq_right_iff,sub_nonpos,size,cloud_size]
  push_cast
  change full r ≤ _
  rw [← show log ((3:ℝ)^r) = full r from log_pow _ _]
  apply log_le_log (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^(d+4))
  rw [← pow_add,show d+4+gap d t=t by unfold gap;omega,mul_comm]
  have he : (3:ℝ)^r * 2^(t/8) ≤ 2^t := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by positivity) (by norm_num)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm r 4,pow_mul]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3^4) (by norm_num : (3:ℝ)^4 ≤ 2^7) r
    rw [← pow_mul (2:ℝ)] at hh
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^((t/8)*4))).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
      (by positivity)) he

theorem cloud_real (h : OpenRun d t v) (ht : d+4 ≤ t)
    {n : ℕ} (hn : n < 2^gap d t) :
    (1:ℝ)/2 ≤ (phase (advance t 0 v * ((2^d*n:ℕ):Ring3 m))).re := by
  obtain ⟨a,ha⟩ := h.divides
  have hd : (2:Ring3 m)^d * advance t 0 v = a := by simpa using short_div h.pos ha 0
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,mul_comm _ ((2:Ring3 m)^d),
    hd,← Int.cast_natCast,← Int.cast_mul,phase_integer]
  let x : ℝ := (a:ℝ)*n*(2*π)/3^m
  have he : ((↑(a*(n:ℤ)):ℂ)*(2*π*Complex.I))/(3:ℂ)^m = (x:ℂ)*Complex.I := by
    unfold x
    push_cast
    ring
  rw [he,Complex.exp_ofReal_mul_I_re,← cos_pi_div_three,← cos_abs x]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [pi_pos])
  have hs := h.pos
  have hh := centre_bound v
  rw [centre,ha,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3^m)] at hh
  push_cast at hh
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(t-d)),div_le_div_iff₀
    (by positivity) (by norm_num),one_mul] at hh
  have hu : 16*(n:ℝ) ≤ 2^(t-d) := by
    have hg : (n:ℝ) ≤ 2^gap d t := by exact_mod_cast hn.le
    rw [show t-d=4+gap d t by unfold gap;omega,pow_add]
    exact mul_le_mul (by norm_num) hg (by positivity) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hu (abs_nonneg (a:ℝ))
  unfold x
  rw [abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π),
    abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),abs_of_pos (by positivity : (0:ℝ)<3^m)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hm pi_pos.le,
    mul_le_mul_of_nonneg_right hh pi_pos.le,show 0 ≤ π * (3:ℝ)^m by positivity]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Prefix Finset Real
open scoped Classical

variable {m d B t r : ℕ} {v : Ring3 m}

def gate (d t : ℕ) (v : Ring3 m) : ℝ := if OpenRun d t v then 1 else 0

theorem cloud_level (h : OpenRun d t v) (ht : d+4 ≤ t) (r : ℕ) :
    (1:ℝ)/2 ≤ level (cloud d t r) v := by
  let p := cloud d t r
  have hh (a : ℕ) (ha : a ∈ p.alphabet) :
      (1:ℝ)/2 ≤ (phase (advance p.t 0 v * (a:Ring3 m))).re := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    exact cloud_real h ht (mem_range.mp hn)
  have he : size p * (1/2) ≤ (rawSum p (advance p.t 0 v)).re := by
    rw [rawSum,Complex.re_sum]
    simpa only [sum_const,nsmul_eq_mul,size] using sum_le_sum hh
  rw [signal_norm,le_div_iff₀ (size_pos _),mul_comm]
  exact he.trans (Complex.re_le_norm _)

theorem gate_dom (hB : d+4 ≤ B) (ht : 8*(d+4) ≤ t)
    (hr₁ : t ≤ 8*r) (hr₂ : 2*r ≤ t) (m : ℕ) (ε : ℝ) :
    Dom B ε t r (gate d t (m:=m)) (4*exp (rowPrice ε t)) := by
  have hn (v : Ring3 m) : 0 ≤ gate d t v := by unfold gate; split <;> norm_num
  have he (v : Ring3 m) : gate d t v ≤ 4 * level (cloud d t r) v ^ 2 := by
    unfold gate
    split
    next hv =>
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
        (cloud_level hv (by omega) r) 2
      linarith only [hh]
    next => positivity
  have hd := Dom.single (ε:=ε) (cloud_row hB (by omega : d+4 ≤ t) hr₁ hr₂)
    (by norm_num : (0:ℝ) ≤ 4) hn he
  rw [cloud_zero ht hr₂,zero_add] at hd
  exact hd

end MathFind.Raw
end
end
