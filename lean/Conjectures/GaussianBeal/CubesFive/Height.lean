import Conjectures.GaussianBeal.CubesFive.Arch
import Conjectures.GaussianBeal.CubesFive.Separate
import Conjectures.GaussianBeal.CubesFive.Limits

noncomputable section
namespace CubesFive.Data
open Real SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber
open SquareProfile (Identifies cost)

variable (s : Data)

private lemma recover {i w t : Qbar} {j : Ix}
    (h : Identifies (turn i j.1*(2*spin w j.2+1)) t) :
    Identifies (i*(2*w+1)) t := by
  intro σ τ e
  have hs := h σ τ e
  rcases j with ⟨j,l⟩
  cases j <;> cases l <;>
    simp only [spin,turn,Bool.false_eq_true,↓reduceIte,map_mul,map_add,map_neg,map_sub,
      map_ofNat,map_one] at hs ⊢
  · linear_combination hs
  · linear_combination -hs
  · linear_combination -hs
  · exact hs

private lemma recover4 {i w : Qbar} (par : s.a.re*s.b.im ≠ s.a.im*s.b.re)
    (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) (x : Ix → Qbar)
    (hx : ∀ j, (x j)^4=s.A b hi w j / s.B b hi w j) (j : J) :
    Identifies w (mark4 i x j) := by
  rcases j with ⟨⟨a,c⟩,e⟩
  let u := turn i a
  let r := if e then x (a,c) else u*x (a,c)
  have hu : u^2 = -1 := turn_sq hi a
  have he : r^4=s.A b hi w (a,c)/s.B b hi w (a,c) := by
    have hu' : u^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hu]; norm_num
    cases e <;> simp [r,mul_pow,hu',hx]
  have h : Identifies (spin w c) (u*mark r) :=
    s.separate_four par hu (spin_root hw c) b he
  intro σ τ eq
  have hm := h σ τ eq
  cases c
  · simp only [spin,Bool.false_eq_true,↓reduceIte,map_sub,map_neg,map_one] at hm
    linear_combination -hm
  · exact hm

private lemma transfer {L : Type} [Field L] [CharZero L] {i w : Qbar} {n : ℕ}
    (σ : Qbar →+* L) (b : Bool) (hi : i^2 = -1) (hi' : (σ i)^2 = -1) (x : Ix → Qbar)
    (hx : ∀ j, (x j)^n=s.A b hi w j/s.B b hi w j) (j : Ix) :
    (σ (x j))^n=s.A b hi' (σ w) j/s.B b hi' (σ w) j := by
  rw [← map_pow,hx,map_div₀,(s.transport σ b hi w j).1,(s.transport σ b hi w j).2]

def fixed2 := log 2/2-0.43275 + (0.241*log 2+s.cost3 0.1963 0.105*log 3)
def fixed4 := log 2/2-0.43215 + (0.579*log 2+s.cost3 0.1843 0.110*log 3)

set_option maxHeartbeats 1600000 in
private lemma bound2 (hr : s.r=5) (par : s.a.re*s.b.im ≠ s.a.im*s.b.re) (b : Bool) :
    0.08335*((s.level true + 2*s.level false) - s.level b) - 0.13752*s.level b ≤
      s.fixed2 + (s.cap2 b - log 2/2) := by
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  obtain ⟨i,hi⟩ := square.exists_root Qbar
  have hi' : i^2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Root,Shape.e] using hi)
  choose x hx using fun j => IsAlgClosed.exists_pow_nat_eq (s.A b hi' w j / s.B b hi' w j)
    (show 0 < 2 by decide)
  have hs (j : Ix) : Identifies (i*(2*w+1)) (mark (x j)) :=
    recover (j:=j) (s.separate par (turn_sq hi' j.1) (spin_root hw j.2) b (hx j))
  have hp := (s.price2_sum b).const_mul 4
  have h : primeSum (fun p => 4*s.price2 b p) ≤ 4*s.cap2 b - (Fintype.card Ix:ℝ)*0.43275 := by
    refine compare_two (t:=fun j => mark (x j)) hi' hw hs hp.fin ?_ ?_
    · intro σ
      have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
      simpa only [mark,map_div₀,map_sub,map_add,map_one] using
        s.arch2 hiσ (hw.map σ) b (fun j => σ (x j)) (s.transfer σ b hi' hiσ x hx)
    · intro p σ
      have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
      simpa only [mark,map_div₀,map_sub,map_add,map_one] using
        s.finite2 hr hiσ (hw.map σ) b (fun j => σ (x j)) (s.transfer σ b hi' hiσ x hx)
  rw [hp.eq,show (Fintype.card Ix:ℝ)=4 by norm_num [Ix]] at h
  unfold fixed2
  linarith only [h]

set_option maxHeartbeats 1600000 in
private lemma bound4 (hr : s.r=5) (par : s.a.re*s.b.im ≠ s.a.im*s.b.re) (b : Bool) :
    0.02866*s.level b ≤ s.fixed4 + (s.cap4 b - log 2/2) := by
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  obtain ⟨i,hi⟩ := square.exists_root Qbar
  have hi' : i^2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Root,Shape.e] using hi)
  choose x hx using fun j => IsAlgClosed.exists_pow_nat_eq (s.A b hi' w j / s.B b hi' w j)
    (show 0 < 4 by decide)
  have hp := (s.price4_sum b).const_mul 8
  have h : primeSum (fun p => 8*s.price4 b p) ≤ 8*s.cap4 b - (Fintype.card J:ℝ)*0.43215 := by
    refine compare_four (t:=mark4 i x) hw (s.recover4 par hi' hw b x hx) hp.fin ?_ ?_
    · intro σ
      have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
      simpa only [marks_map] using
        s.arch4 hiσ (hw.map σ) b (fun j => σ (x j)) (s.transfer σ b hi' hiσ x hx)
    · intro p σ
      have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
      simpa only [marks_map] using
        s.finite4 hr hiσ (hw.map σ) b (fun j => σ (x j)) (s.transfer σ b hi' hiσ x hx)
  rw [hp.eq,show (Fintype.card J:ℝ)=8 by norm_num [J,Ix]] at h
  unfold fixed4
  linarith only [h]

private lemma to_range {z k : ℕ} (hz : 0 < z) (h : log (z:ℝ) < k * log 2) :
    z < 2^k := by
  rw [← log_pow] at h
  exact_mod_cast (log_lt_log_iff (by exact_mod_cast hz) (by positivity)).mp h

theorem bounds (hr : s.r=5) (par : s.a.re*s.b.im ≠ s.a.im*s.b.re) :
    gN (s.d^s.r) < 2^(if s.k=0 then 68 else 64) ∧
    gN (s.e^s.r) < 2^(if s.k=0 then 135 else 120) := by
  have hc : s.fixed2 ≤ if s.k=0 then 0.29654 else 0.19624 := by
    by_cases h : s.k=0 <;> simp [fixed2,cost3,h] <;>
      linarith only [log_two_lt_d9,log_three_lt_d9]
  have hd : s.fixed4 ≤ if s.k=0 then 0.51824 else 0.43662 := by
    by_cases h : s.k=0 <;> simp [fixed4,cost3,h] <;>
      linarith only [log_two_lt_d9,log_three_lt_d9]
  have h1 := s.bound2 hr par true
  have h2 := s.bound2 hr par false
  have h3 := s.bound4 hr par true
  have h4 := s.bound4 hr par false
  simp only [cap2,cap4,↓reduceIte,Bool.false_eq_true] at h1 h2 h3 h4
  obtain ⟨ha,hb⟩ := limits (A:=s.level true) (B:=s.level false) (y:=s.ratio)
    s.hk (exp_pos _) (log_exp _) hc hd (by linarith only [h1]) (by linarith only [h2])
    (by linarith only [h3]) (by linarith only [h4])
  constructor
  · apply to_range (gN_pos_iff.mpr (pow_ne_zero _ s.hd0))
    by_cases hk : s.k=0 <;> norm_num [level,hk] at ha ⊢ <;> linarith only [ha]
  apply to_range (gN_pos_iff.mpr (pow_ne_zero _ s.he0))
  by_cases hk : s.k=0 <;> norm_num [level,hk] at hb ⊢ <;> linarith only [hb]

end CubesFive.Data
