import Mathlib
namespace DScale

open Finset
noncomputable section
def S (z : ℂ) (n : ℕ) := ∑ j ∈ range n, z ^ j
def D (n : ℕ) (z : ℂ) (j : ℕ) := (j:ℂ)/(n:ℂ) * S z n - S z j
def N (n : ℕ) (z : ℂ) := ∑ j ∈ Ico 1 n, ‖D n z j‖^2
variable {z : ℂ} {n : ℕ}

theorem step (z : ℂ) (k : ℕ) : ‖1-z^k‖ = ‖S z k‖ * ‖1-z‖ := by
  rw [← norm_mul]
  unfold S
  rw [geom_sum_mul_neg]

theorem unitSum (hz : ‖z‖ = 1) (k : ℕ) : ‖S z k‖ ≤ k := by
  apply le_trans (norm_sum_le _ _)
  simp [norm_pow,hz]

theorem near (hz : ‖z‖ = 1) (k : ℕ) :
    ‖(k:ℂ) - S z k‖ ≤ k * (((k:ℝ)-1) * ‖1-z‖) := by
  have per (i : ℕ) (hi : i ∈ range k) : ‖1-z^i‖ ≤ ((k:ℝ)-1) * ‖1-z‖ := by
    rw [step]
    have e : (i:ℝ)+1 ≤ k := by exact_mod_cast (mem_range.mp hi)
    exact mul_le_mul_of_nonneg_right ((unitSum hz i).trans (by linarith)) (norm_nonneg _)
  have t := norm_sum_le_of_le (range k) per
  rw [sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,mul_one] at t
  exact t

theorem scaled (hn : 0 < n) (hz : ‖z‖ = 1) {j : ℕ} (hj : j ≤ n) :
    (1 + (n:ℝ)^2 * ‖1-z‖^2) * ‖D n z j‖ ≤ 6*(n:ℝ)^2*‖1-z‖ := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have jj : (j:ℝ) ≤ n := by exact_mod_cast hj
  have q : ‖(j:ℂ)/(n:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact div_le_one_of_le₀ jj nn.le
  have mult (u : ℂ) : ‖(j:ℂ)/(n:ℂ) * u‖ ≤ ‖u‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) q
  have sm (i : ℕ) (hi : i ≤ n) : ‖(i:ℂ) - S z i‖ ≤ (n:ℝ)^2 * ‖1-z‖ := by
    have t : (i:ℝ) ≤ n := by exact_mod_cast hi
    have b : (i:ℝ)*(i-1:ℝ) ≤ (n:ℝ)^2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    apply (near hz i).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
  have low : ‖D n z j‖ ≤ 2*(n:ℝ)^2*‖1-z‖ := by
    have eq : D n z j = ((j:ℂ)-S z j) - (j:ℂ)/n*((n:ℂ)-S z n) := by
      unfold D
      field_simp
      ring
    rw [eq]
    refine (norm_sub_le _ _).trans ?_
    linarith [sm j hj, (mult _).trans (sm n le_rfl)]
  have far (i : ℕ) : ‖S z i‖ * ‖1-z‖ ≤ 2 := by
    rw [← step]
    have u := norm_sub_le (1:ℂ) (z^i)
    norm_num [norm_pow,hz] at u
    exact u
  have high : ‖D n z j‖ * ‖1-z‖ ≤ 4 := by
    have parts : ‖D n z j‖ ≤ ‖S z n‖ + ‖S z j‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (mult _) _)
    linarith [mul_le_mul_of_nonneg_right parts (norm_nonneg (1-z)),far n,far j]
  linarith [mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ (n:ℝ)^2 * ‖1-z‖)]

theorem whole (hn : 0 < n) (z : ℂ) :
    (∑ j ∈ range (n+1), ‖D n z j‖^2) = N n z := by
  rw [sum_range_succ,← sum_range_add_sum_Ico (fun j => ‖D n z j‖^2) (show 1 ≤ n from hn)]
  have zero : D n z 0 = 0 := by simp [D,S]
  have top : D n z n = 0 := by simp [D,hn.ne']
  simp [N,zero,top]

theorem upper (hn : 0 < n) (hz : ‖z‖ = 1) :
    N n z ≤ 36 * ((n:ℝ)^5*‖1-z‖^2 / (1+(n:ℝ)^2*‖1-z‖^2)^2) := by
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  have per (j : ℕ) (hj : j ∈ Ico 1 n) :
      ‖D n z j‖^2 * (1+(n:ℝ)^2 * ‖1-z‖^2)^2 ≤ (6*(n:ℝ)^2*‖1-z‖)^2 := by
    rw [mul_comm,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (scaled hn hz (mem_Ico.mp hj).2.le) _
  have t := sum_le_sum per
  rw [←Finset.sum_mul,sum_const,nsmul_eq_mul,Nat.card_Ico] at t
  have q : ((n-1 : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  exact t.trans ((mul_le_mul_of_nonneg_right q (sq_nonneg _)).trans (by ring_nf;exact le_rfl))

theorem addS (z : ℂ) (j k : ℕ) : S z (j+k) = S z j + z^j * S z k := by
  unfold S
  rw [sum_range_add,Finset.mul_sum]
  simp only [pow_add]

theorem second (n : ℕ) (hz : ‖z‖ = 1) (j k : ℕ) :
    (‖1-z‖ * ‖S z k‖^2)^2 ≤
      8 * (‖D n z j‖^2 + ‖D n z (j+k)‖^2 + ‖D n z (j+(k+k))‖^2) := by
  let a := D n z j
  let b := D n z (j+k)
  let c := D n z (j+(k+k))
  have eq : c - b - (b - a) = z^j * (1-z^k) * S z k := by
    unfold c b a D
    rw [← add_assoc j k k,addS z (j+k) k,addS z j k,pow_add]
    push_cast
    ring
  have ex : ‖c-b-(b-a)‖ = ‖1-z‖ * ‖S z k‖^2 := by
    rw [eq,norm_mul,norm_mul,norm_pow,hz,step]; ring
  have low : ‖c-b-(b-a)‖ ≤ ‖c‖ + ‖b‖ + (‖b‖ + ‖a‖) :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  rw [←ex]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) low 2)
  change _ ≤ 8 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2)
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖c‖-‖b‖),
    sq_nonneg (‖a‖-‖c‖),sq_nonneg ‖a‖,sq_nonneg ‖b‖,sq_nonneg ‖c‖]

theorem second_sum (hn : 0 < n) (hz : ‖z‖ = 1) {k : ℕ} (hk : k+k ≤ n) :
    ((n+1-(k+k) : ℕ) : ℝ) * (‖1-z‖ * ‖S z k‖^2)^2 ≤ 24*N n z := by
  let m := n+1-(k+k)
  let f j := ‖D n z j‖^2
  have bound (s : ℕ) (hs : s ≤ k+k) : (∑ j ∈ range m, f (j+s)) ≤ N n z := by
    have e : (∑ j ∈ range (s+m), f j) ≤ (∑ j ∈ range (n+1), f j) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by dsimp [m];omega))
      exact fun i _ _ => sq_nonneg _
    rw [sum_range_add f s m, (show (∑ j ∈ range (n+1), f j) = N n z from whole hn z)] at e
    have pos : 0 ≤ ∑ j ∈ range s, f j := sum_nonneg fun _ _ => sq_nonneg _
    simp_rw [add_comm _ s]
    exact le_trans (le_add_of_nonneg_left pos) e
  have h0 : (∑ j ∈ range m, f j) ≤ N n z := by simpa using bound 0 (by omega)
  have h := sum_le_sum (s := range m) (fun j _ => second n hz j k)
  rw [sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_add_distrib,sum_add_distrib] at h
  exact le_trans h (by unfold f at *; linarith [bound k (by omega),bound (k+k) le_rfl])

theorem chooseBlock (hn : 2 ≤ n) (hz : ‖z‖ = 1) :
    ∃ k : ℕ, k+k ≤ n ∧ (n:ℝ) ≤ 4*((n+1-(k+k) : ℕ) : ℝ) ∧
      (n:ℝ)^2 ≤ 128*‖S z k‖^2 * (1+(n:ℝ)^2*‖1-z‖^2) := by
  let d := ‖1-z‖
  let den := 4*(1+(n:ℝ)*d)
  have dp : 0 ≤ d := norm_nonneg _
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have denp : 0 < den := by unfold den; positivity
  let l := ⌊(n:ℝ)/den⌋₊
  let k := l+1
  have le : (l:ℝ)*den ≤ n := (le_div_iff₀ denp).mp (Nat.floor_le (by positivity))
  have hi : (n:ℝ) ≤ (k:ℝ)*den := (div_le_iff₀ denp).mp (by
    simp only [k,l,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le)
  have le4 : 4*l ≤ n := by
    have h : 4*(l:ℝ) ≤ n := by
      unfold den at le
      linarith [show 0 ≤ (n:ℝ)*d*l by positivity]
    exact_mod_cast h
  refine ⟨k,by unfold k;omega,?_,?_⟩
  · exact_mod_cast (by unfold k;omega : n ≤ 4*(n+1-(k+k)))
  have lsmall : (l:ℝ)*d ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ np
    unfold den at le
    linarith [Nat.cast_nonneg (α := ℝ) l]
  have close := (norm_sub_norm_le (k:ℂ) (S z k)).trans (near hz k)
  rw [Complex.norm_natCast] at close
  have small : ((k:ℝ)-1)*‖1-z‖ ≤ 1/2 := by simpa [k,d] using lsmall
  have sh : (k:ℝ) ≤ 2*‖S z k‖ := by
    linarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) k)]
  have h1 := pow_le_pow_left₀ np.le hi 2
  have h2 : den^2 ≤ 32 * (1 + (n:ℝ)^2*d^2) := by
    unfold den
    nlinarith [sq_nonneg (1-(n:ℝ)*d)]
  have h3 := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) sh 2) h2
    (sq_nonneg den) (sq_nonneg _)
  rw [mul_pow] at h1
  apply h1.trans
  apply h3.trans
  unfold d
  exact le_of_eq (by ring)

theorem lower (hn : 2 ≤ n) (hz : ‖z‖ = 1) :
    (1:ℝ)/1572864 * ((n:ℝ)^5*‖1-z‖^2 / (1+(n:ℝ)^2*‖1-z‖^2)^2) ≤ N n z := by
  obtain ⟨k,hk,hm,hs⟩ := chooseBlock hn hz
  have h := second_sum (by omega : 0 < n) hz hk
  have p := mul_le_mul hm (pow_le_pow_left₀ (sq_nonneg _) hs 2)
    (sq_nonneg _) (by positivity)
  have a := mul_le_mul_of_nonneg_right p (sq_nonneg ‖1-z‖)
  have b := mul_le_mul_of_nonneg_right h (sq_nonneg (1+(n:ℝ)^2*‖1-z‖^2))
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem drop (n : ℕ) (hz : ‖z‖ = 1) :
    (∑ j ∈ Ico 1 n, ‖(star z)^j * ((j:ℂ)/(n:ℂ)* S z n - S z j)‖^2) = N n z := by
  unfold N D
  simp only [norm_mul,norm_pow,norm_star,hz,one_pow,one_mul]

end
end DScale

namespace ZDrift
open Finset

private theorem prod_star (x : ℂ) : x * star x = ((‖x‖^2 : ℝ) : ℂ) := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem greatest (L : Finset ℕ) (G : ℕ → ℂ) (err : (ℕ → ℂ) → ℕ → ℂ)
    (P : (ℕ → ℂ) → ℂ) (sur : Function.Surjective err)
    (eq : ∀ v, P v = ∑ j ∈ L, G j * err v j) :
    IsGreatest {q : ℝ | ∃ v : ℕ → ℂ, (∑ j ∈ L, ‖err v j‖^2) ≤ 1 ∧
      q = ‖P v‖^2} (∑ j ∈ L, ‖G j‖^2) := by
  let N := ∑ j ∈ L, ‖G j‖^2
  have hn : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · by_cases h : N = 0
    · obtain ⟨v,hv⟩ := sur (fun _ => 0)
      refine ⟨v,by simp [hv],?_⟩
      change N = _
      simp [eq,hv,h]
    let r := (Real.sqrt N : ℂ)
    have rr : ‖r‖^2 = N := by
      unfold r
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg N),Real.sq_sqrt hn]
    obtain ⟨v,hv⟩ := sur (fun j => star (G j)/r)
    refine ⟨v,?_,?_⟩
    · simp only [hv,norm_div,norm_star,div_pow,rr,← Finset.sum_div]
      exact (div_self h).le
    · have ev : P v = (N:ℂ) / r := by
        rw [eq,hv]
        simp only [←mul_div_assoc,prod_star,←Finset.sum_div,←Complex.ofReal_sum,N]
      change N = _
      rw [ev,norm_div,div_pow,rr,Complex.norm_real,Real.norm_of_nonneg hn,
        sq,mul_div_cancel_right₀ _ h]
  · rintro q ⟨v,hv,rfl⟩
    rw [eq]
    have h := norm_sum_le L (fun j => G j * err v j)
    simp only [norm_mul] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    refine (sum_mul_sq_le_sq_mul_sq L (fun j => ‖G j‖) (fun j => ‖err v j‖)).trans ?_
    exact mul_le_of_le_one_right hn hv

private theorem telescope (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (G v : ℕ → ℂ)
    (g₀ : G 0 = 0) (gₙ : G n = 0) :
    (∑ j ∈ Icc 1 n, (G (j-1) - z * G j) * v j) =
      ∑ j ∈ Ico 1 n, G j * (v (j+1) - z * v j) := by
  let F := fun j => G j * v (j+1)
  have idx : Icc 1 n = Ico 1 (n+1) := by ext j; simp only [mem_Icc,mem_Ico]; omega
  have zero : (∑ j ∈ Icc 1 n, (F (j-1) - F j)) = 0 := by
    rw [idx,sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel,Nat.add_comm 1]
    rw [sum_range_sub']
    simp [F,g₀,gₙ]
  calc
    _ = ∑ j ∈ Icc 1 n, (G j * (v (j+1) - z * v j) + (F (j-1) - F j)) := by
      apply sum_congr rfl
      intro j hj
      simp only [F,Nat.sub_add_cancel (mem_Icc.mp hj).1]
      ring
    _ = _ := by
      rw [sum_add_distrib,zero,add_zero,idx,sum_Ico_succ_top hn,gₙ,zero_mul,add_zero]

theorem exactResult (n : ℕ) (hn : 2 ≤ n) (z : ℂ) (hz : ‖z‖=1) :
    let S := fun m : ℕ => ∑ j ∈ Finset.range m, z^j
    let J₀ := Finset.Icc 1 n
    let b := fun v : ℕ → ℂ => (∑ j ∈ J₀, (star z)^(j-1) * v j) / (n:ℂ)
    let L₀ := Finset.Ico 1 n
    let G := fun j : ℕ => (star z)^j * ((j:ℂ)/(n:ℂ)*S n - S j)
    let err := fun (v : ℕ → ℂ) (j : ℕ) => v (j+1) - z*v j
    let N := ∑ j ∈ L₀, ‖G j‖^2
    (∀ v : ℕ → ℂ, (∑ j ∈ J₀, v j) - b v*S n = ∑ j ∈ L₀, G j*err v j) ∧
    IsGreatest {q : ℝ | ∃ v : ℕ → ℂ, (∑ j ∈ L₀, ‖err v j‖^2) ≤ 1 ∧
       q = ‖(∑ j ∈ J₀, v j) - b v*S n‖^2} N := by
  intro S J b L G err N
  have np : 0 < n := by omega
  have nc : (n:ℂ) ≠ 0 := by exact_mod_cast np.ne'
  have unit : z * star z = 1 := by rw [prod_star];simp [hz]
  have dif (j : ℕ) : G j - z * G (j+1) = 1 - (star z)^j / (n:ℂ) * S n := by
    have u : (star z)^j * z^j = 1 := by rw [←mul_pow,mul_comm,unit,one_pow]
    have step : S (j+1) = S j + z^j := sum_range_succ _ _
    unfold G
    rw [step,pow_succ (star z),Nat.cast_add,Nat.cast_one]
    linear_combination u - (star z)^j * (((j:ℂ)+1)/(n:ℂ)*S n - (S j + z^j)) * unit
  have eq (v : ℕ → ℂ) : (∑ j ∈ J, v j) - b v*S n = ∑ j ∈ L, G j*err v j := by
    have g₀ : G 0 = 0 := by simp [G,S]
    have gₙ : G n = 0 := by simp [G,div_self nc]
    refine Eq.trans ?_ (telescope n (by omega) z G v g₀ gₙ)
    unfold b
    rw [Finset.sum_div,Finset.sum_mul,←sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by
      have := (mem_Icc.mp hj).1
      omega)
    rw [Nat.succ_sub_one,dif]
    ring
  have sur : Function.Surjective err := by
    intro f
    let v := Nat.rec (motive := fun _ => ℂ) 0 (fun j w => f j + z * w)
    refine ⟨v,?_⟩
    funext j
    change f j + z * v j - z * v j = f j
    ring
  exact ⟨eq,greatest L G err (fun v => (∑ j ∈ J, v j) - b v*S n) sur eq⟩
end ZDrift

theorem Conjectures.TriangleLogSaving.Zh04 : (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ z : ℂ, ‖z‖ = 1 →
let d := ‖1-z‖
let S := fun m : ℕ => ∑ j ∈ Finset.range m, z^j
let J₀ := Finset.Icc 1 n
let b := fun v : ℕ → ℂ => (∑ j ∈ J₀, (star z)^(j-1) * v j) / (n:ℂ)
let L₀ := Finset.Ico 1 n
let G := fun j : ℕ => (star z)^j * ((j:ℂ)/(n:ℂ)*S n - S j)
let err := fun (v : ℕ → ℂ) (j : ℕ) => v (j+1) - z*v j
let N := ∑ j ∈ L₀, ‖G j‖^2
let B₀ := (n:ℝ)^5*d^2 / (1+(n:ℝ)^2*d^2)^2
(∀ v : ℕ → ℂ, (∑ j ∈ J₀, v j) - b v*S n = ∑ j ∈ L₀, G j*err v j) ∧
IsGreatest {q : ℝ | ∃ v : ℕ → ℂ, (∑ j ∈ L₀, ‖err v j‖^2) ≤ 1 ∧
   q = ‖(∑ j ∈ J₀, v j) - b v*S n‖^2} N ∧
c*B₀ ≤ N ∧ N ≤ C*B₀) := by
  refine ⟨1/1572864,36,by norm_num,by norm_num,?_⟩
  intro n hn z hz
  obtain ⟨eq,mx⟩ := ZDrift.exactResult n hn z hz
  refine ⟨eq,mx,?_,?_⟩
  · exact (DScale.lower hn hz).trans_eq (DScale.drop n hz).symm
  · exact (DScale.drop n hz).trans_le (DScale.upper (by omega) hz)
