import Conjectures.Collatz.InverseUniformGrowth.G007
import Conjectures.Collatz.InverseUniformGrowth.G053
section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

def AtCost {m : ℕ} (a : Ring3 m → ℝ) (j D : ℕ) (P : ℝ) : Prop :=
  ∀ s : Ring3 j, 0 < push (low j) a s →
    (D:ℝ)*log 3 + log (moment 2 (cond a (low j) (block j D) s)) ≤ P

def diff (f : ℕ → ℝ) (j t : ℕ) := f (j+t) - f j

def full (k : ℕ) := (k:ℝ)*log 3
theorem full_nonneg (k : ℕ) : 0 ≤ full k := mul_nonneg (Nat.cast_nonneg k) (log_prime_pos 3).le
theorem full_mono : Monotone full :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (log_prime_pos 3).le

@[simp] theorem full_zero : full 0 = 0 := by simp [full]
@[simp] theorem full_add (n m : ℕ) : full (n+m) = full n + full m := by simp [full,add_mul]

theorem diff_sum (f : ℕ → ℝ) (j t u : ℕ) :
    diff f j (t+u) = diff f j t + diff f (j+t) u := by
  simp only [diff,add_assoc]
  ring

variable {Ω : Type*} [Fintype Ω] {m j D k K : ℕ} {Q : Ω → ℝ}
    {a : Ring3 m → ℝ} (X Y : Ω → Ring3 m) {P α T M γ : ℝ}

def profit (Q : Ω → ℝ) (a : Ring3 m → ℝ) (k : ℕ) :=
  full k + potential X Y Q a 2 k

def deficit (Q : Ω → ℝ) (k : ℕ) := full k - prefixH Y X Q k

theorem profit_diff (j D : ℕ) :
    diff (profit X Y Q a) j D =
    full D + diff (potential X Y Q a 2) j D := by
  simp only [diff,profit,full_add]
  ring

theorem deficit_diff (j D : ℕ) :
    diff (deficit X Y Q) j D = full D - diff (prefixH Y X Q) j D := by
  simp only [diff,deficit,full_add]
  ring

theorem deficit_mono (hQ : Law Q) : Monotone (deficit X Y Q) := by
  intro j l hj
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hj
  have he := (prefixH_step_rev X Y hQ j D).trans
    (condH_le_card hQ (past j X Y) (block j D ∘ Y))
  rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat,log_pow] at he
  apply sub_nonneg.mp
  change 0 ≤ diff (deficit X Y Q) j D
  rw [deficit_diff]
  exact sub_nonneg.mpr he

theorem basic_step (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    (hc : AtCost a j D P) : diff (profit X Y Q a) j D ≤ P := by
  rw [profit_diff,add_comm,← le_sub_iff_add_le]
  apply (potential_step X Y hQ ha hs 2 j D).trans
  let w := push (past j X Y) Q
  have hw := hQ.push (past j X Y)
  refine le_trans (sum_le_sum (g:=fun s => w s * (P-full D)) ?_) ?_
  · intro s _
    rcases (hw.nonneg s).eq_or_lt with h | h
    · simp [w,← h]
    obtain ⟨hp,hb⟩ := reference_support X Y hQ ha hs j D h
    apply mul_le_mul_of_nonneg_left _ h.le
    have he := score_le (ha.cond _ _ hp)
      (hQ.cond (past j X Y) (block j D ∘ X) h) hb 2
    exact he.trans (le_sub_iff_add_le.mpr (by rw [add_comm]; exact hc _ hp))
  · rw [← sum_mul]
    exact le_of_eq (by unfold w; rw [hw.total,one_mul])

theorem priced_step (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    (hc : AtCost a j D P) (hj : j+D ≤ m)
    (hα : 0 < α) (hT : 0 < T) (hM : 0 < M) (hγ : 0 ≤ γ) (hr : Rigid K α T)
    (hD : D ≤ K) (hk : k ≤ D) (hm : full k + 1 ≤ M)
    (hP : M + γ*M ≤ P) :
    diff (profit X Y Q a) j D + γ * (full k - diff (deficit X Y Q) j k) ≤
      P + γ*α + γ*M*T * diff (info X Y Q) j D := by
  let w := push (past j X Y) Q
  let S := score X Y Q a 2 j D
  let U := blockInfo X Y Q j D
  let H := headH X Y Q j D k
  have hw : Law w := hQ.push _
  have hpt (s : Ring3 j × Ring3 j) (hp : 0 < w s) :
      S s + γ * H s ≤ P + γ*α - full D + γ*M*T*U s := by
    obtain ⟨hz,hb⟩ := reference_support X Y hQ ha hs j D hp
    have hJ := hQ.cond (past j X Y) (current j D X Y) hp
    have hA := ha.cond (low j) (block j D) hz
    have hdom : Dominated (left (cond Q (past j X Y) (current j D X Y) s))
        (cond a (low j) (block j D) s.1) := by rw [current,left_cond]; exact hb
    have he := score_point hα hT hM hγ hr hD hk hm hP hJ hA hdom (hc _ hz)
    simp only [current,left_cond,right_cond] at he
    unfold S H U score headH blockInfo full current
    linarith only [he]
  have hsum : (∑ s, w s * S s) + γ * ∑ s, w s * H s ≤
      (∑ s, w s) * (P+γ*α-full D) + γ*M*T * ∑ s, w s * U s := by
    rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum ?_
    intro s _
    rcases (hw.nonneg s).eq_or_lt with hp | hp
    · simp [← hp]
    linarith only [mul_le_mul_of_nonneg_left (hpt s hp) hp.le]
  rw [hw.total,one_mul] at hsum
  rw [profit_diff,deficit_diff,sub_sub_cancel]
  have hs₀ : diff (potential X Y Q a 2) j D ≤ ∑ s, w s * S s :=
    potential_step X Y hQ ha hs 2 j D
  have hh : diff (prefixH Y X Q) j k ≤ ∑ s, w s * H s := head_step X Y hQ j hk
  have hu : (∑ s, w s * U s) ≤ diff (info X Y Q) j D := info_step X Y hQ hj
  linarith only [hs₀,hsum,mul_le_mul_of_nonneg_left hh hγ,
    mul_le_mul_of_nonneg_left hu (mul_nonneg (mul_nonneg hγ hM.le) hT.le)]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary.ModBlock Real Finset

variable {n l : ℕ} {M B γ α T : ℝ} {f g a w u e : ℕ → ℝ}

theorem slide_upper (f : ℕ → ℝ) (n l : ℕ)
    (h : ∀ j ≤ n+l, 0 ≤ f j ∧ f j ≤ f (n+l)) :
    ∑ i ∈ range n, diff f i l ≤ l * f (n+l) := sliding_upper f n l h

theorem slide_lower (f : ℕ → ℝ) (hf : f 0 = 0)
    (hb : ∀ j t, j+t ≤ n+l → diff f j t ≤ B*t) :
    l * (f (n+l)-B*l) ≤ ∑ i ∈ range n, diff f i l := by
  simp only [diff]
  rw [sliding_sum]
  have he : ∑ _i ∈ range l, (f (n+l)-B*l) = l * (f (n+l)-B*l) := by
    simp only [sum_const,card_range,nsmul_eq_mul]
  rw [← he]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have h₁ := hb 0 i (by omega)
  have h₂ := hb (n+i) (l-i) (by omega)
  rw [diff,zero_add,hf] at h₁
  rw [diff,show n+i+(l-i)=n+l by omega,Nat.cast_sub hi'.le] at h₂
  linarith only [h₁,h₂]

structure Scores (n : ℕ) (f g a w u e : ℕ → ℝ) (B M : ℝ) : Prop where
  fzero : f 0 = 0
  gzero : g 0 = 0
  ezero : e 0 = 0
  gmono : ∀ j ≤ n, 0 ≤ g j ∧ g j ≤ g n
  amono : ∀ j ≤ n, 0 ≤ a j ∧ a j ≤ a n
  wmono : ∀ j ≤ n, 0 ≤ w j ∧ w j ≤ w n
  umono : ∀ j ≤ n, 0 ≤ u j ∧ u j ≤ u n
  fcap : ∀ j t, j+t ≤ n → diff f j t ≤ B*t
  ecap : ∀ j t, j+t ≤ n → diff e j t ≤ M*t

def Bills (n l : ℕ) (f g a w u e : ℕ → ℝ) (α γ T : ℝ) : Prop :=
  ∀ i, i+l ≤ n →
    diff f i l + γ*l*(diff e i 1 - diff g i 1) ≤
      diff a i l + γ*l*α + γ*α*diff w i l + γ*l*T*diff u i l

def fee (B M γ : ℝ) (l : ℕ) := (M+B/γ)*l

theorem slide_sum (hs : Scores (n+l) f g a w u e B M)
    (h : Bills (n+l) l f g a w u e α γ T)
    (hg : 0 < γ) (ha : 0 < α) (ht : 0 < T) :
    l*(f (n+l)-B*l) + γ*l*(e (n+l)-M*l-g (n+l)) ≤
      l*a (n+l) + n*(γ*l*α) + γ*α*(l*w (n+l)) + γ*l*T*(l*u (n+l)) := by
  have hb := sum_le_sum (s:=range n) (fun i hi => h i
    (Nat.add_le_add_right (mem_range.mp hi).le l))
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_sum] at hb
  have he (F : ℕ → ℝ) : ∑ i ∈ range n, diff F i 1 = F n - F 0 := sum_range_sub F n
  rw [he,he,hs.ezero,hs.gzero,sub_zero,sub_zero] at hb
  refine le_trans ?_ (hb.trans ?_)
  · have h₁ := hs.ecap n l le_rfl
    have h₂ := (hs.gmono n (by omega)).2
    rw [diff] at h₁
    exact add_le_add (slide_lower f hs.fzero hs.fcap)
      (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (by positivity))
  · exact add_le_add
      (add_le_add (add_le_add (slide_upper a n l hs.amono) le_rfl)
        (mul_le_mul_of_nonneg_left (slide_upper w n l hs.wmono) (by positivity)))
      (mul_le_mul_of_nonneg_left (slide_upper u n l hs.umono) (by positivity))

theorem slide_bill (hs : Scores n f g a w u e B M)
    (h : Bills n l f g a w u e α γ T)
    (hl : 0 < l) (hg : 0 < γ) (ha : 0 < α) (ht : 0 < T)
    (hm : 0 ≤ M) (hb : 0 ≤ B) :
    e n ≤ g n + α*(n+w n) + fee B M γ l + max (a n - f n) 0 / γ + T*l*u n := by
  have hu := (hs.umono n le_rfl).1
  have hw := (hs.wmono n le_rfl).1
  have hd := (hs.gmono n le_rfl).1
  have hx := le_max_right (a n - f n) 0
  by_cases hn : l ≤ n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hh := slide_sum hs h hg ha ht
    have hy := le_max_left (a (j+l) - f (j+l)) 0
    have hz : (0:ℝ) ≤ l * (γ*l*α) := by positivity
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<l*γ)
    rw [fee,Nat.cast_add]
    have h₁ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg l)
    have h₂ := congrArg (fun x : ℝ => l*x) (mul_div_cancel₀
      (max (a (j+l)-f (j+l)) 0) hg.ne')
    have h₃ := congrArg (fun x : ℝ => (l:ℝ)*l*x) (mul_div_cancel₀ B hg.ne')
    linarith only [hh,h₁,h₂,h₃,hz]
  · have he := hs.ecap 0 n (by omega)
    rw [diff,zero_add,hs.ezero,sub_zero] at he
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hn)) hm
    unfold fee
    linarith only [he,hh,hd,show 0 ≤ α*(n+w n) by positivity,
      show 0 ≤ B / γ * l by positivity,div_nonneg hx hg.le,
      show 0 ≤ T*l*u n by positivity]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

def span (r : ℕ → ℕ) (i j : ℕ) := r (i+j) - r i

structure Profile {m : ℕ} (a : Ring3 m → ℝ) (n : ℕ) (r k : ℕ → ℕ)
    (A w e : ℕ → ℝ) (B M : ℝ) : Prop where
  law : Law a
  mono : Monotone r
  start : r 0 = 0
  finish : r n = m
  azero : A 0 = 0
  amono : Monotone A
  wzero : w 0 = 0
  wmono : Monotone w
  ezero : e 0 = 0
  head : ∀ i < n, k i ≤ span r i 1 ∧ diff e i 1 = full (k i) ∧ full (k i)+1 ≤ M
  cap : ∀ i t, i+t ≤ n → AtCost a (r i) (span r i t) (B*t)

structure Pricing {m : ℕ} (a : Ring3 m → ℝ) (n l K : ℕ) (r : ℕ → ℕ)
    (A w : ℕ → ℝ) (M α γ : ℝ) : Prop where
  pos : 0 < l
  margin : ∀ i, i+l ≤ n → M+γ*l*M ≤ diff A i l
  cost : ∀ i, i+l ≤ n → AtCost a (r i) (span r i l) (diff A i l + γ*l*(α/2))
  wide : ∀ i, i+l ≤ n → K < span r i l → l*M ≤ α*diff w i l

variable {m n l K : ℕ} {r k : ℕ → ℕ} {A w e : ℕ → ℝ} {B M α γ T : ℝ}
    {a : Ring3 m → ℝ} {Ω : Type*} [Fintype Ω] {Q : Ω → ℝ}
    (X Y : Ω → Ring3 m)

theorem diff_comp (hr : Monotone r) (f : ℕ → ℝ) (i t : ℕ) :
    diff (f ∘ r) i t = diff f (r i) (span r i t) := by
  simp only [diff,span,Function.comp_apply,Nat.add_sub_of_le (hr (Nat.le_add_right i t))]

theorem Profile.terminal (h : Profile a n r k A w e B M) {i t : ℕ} (hi : i+t ≤ n) :
    r i + span r i t ≤ m := by
  rw [span,Nat.add_sub_of_le (h.mono (Nat.le_add_right ..))]
  exact (h.mono hi).trans_eq h.finish

theorem Profile.head_le (h : Profile a n r k A w e B M) {i t : ℕ} (hi : i+t ≤ n) :
    diff e i t ≤ M*t := by
  induction t with
  | zero => simp [diff]
  | succ t ih =>
    rw [diff_sum,Nat.cast_succ]
    obtain ⟨_,hh,hm⟩ := h.head (i+t) (by omega)
    rw [hh]
    linarith only [hm,ih (by omega)]

theorem Profile.scores (h : Profile a n r k A w e B M) (hQ : Law Q)
    (hs : Dominated (push X Q) a) :
    Scores n (profit X Y Q a ∘ r) (deficit X Y Q ∘ r) A w (info X Y Q ∘ r) e B M := by
  refine ⟨?_,?_,h.ezero,?_,?_,?_,?_,?_,fun _ _ hi => h.head_le hi⟩
  · simp only [Function.comp_apply,h.start,profit,full_zero,potential_zero X Y hQ h.law,add_zero]
  · simp only [Function.comp_apply,h.start,deficit,full_zero,prefixH_zero Y X hQ,sub_zero]
  · intro j hj
    have hg := (deficit_mono X Y hQ).comp h.mono
    have h₀ : (deficit X Y Q ∘ r) 0 = 0 := by
      simp only [Function.comp_apply,h.start,deficit,full_zero,prefixH_zero Y X hQ,sub_zero]
    exact ⟨h₀.symm.le.trans (hg (Nat.zero_le _)),hg hj⟩
  · exact fun _ hj => ⟨h.azero.symm.le.trans (h.amono (Nat.zero_le _)),h.amono hj⟩
  · exact fun _ hj => ⟨h.wzero.symm.le.trans (h.wmono (Nat.zero_le _)),h.wmono hj⟩
  · exact fun _ hj => ⟨info_nonneg X Y hQ _,info_le X Y hQ (h.mono hj) h.finish.le⟩
  · intro i t hi
    rw [diff_comp h.mono]
    exact basic_step X Y hQ h.law hs (h.cap i t hi)

theorem Profile.bills (h : Profile a n r k A w e B M) (hQ : Law Q)
    (hs : Dominated (push X Q) a)
    (hp : Pricing a n l K r A w M α γ)
    (hα : 0 < α) (hγ : 0 < γ) (hT : 0 < T) (hm : 0 < M) (hr : Rigid K (α/2) T) :
    Bills n l (profit X Y Q a ∘ r) (deficit X Y Q ∘ r) A w (info X Y Q ∘ r) e α γ (M*T) := by
  intro i hi
  have hl := hp.pos
  obtain ⟨hk,he,hk'⟩ := h.head i (by omega)
  have hk₁ : k i ≤ span r i l :=
    hk.trans (Nat.sub_le_sub_right (h.mono (by omega)) _)
  have hh : 0 ≤ diff w i l := sub_nonneg.mpr (h.wmono (Nat.le_add_right ..))
  have hg : 0 ≤ diff (deficit X Y Q ∘ r) i 1 :=
    sub_nonneg.mpr (((deficit_mono X Y hQ).comp h.mono) (Nat.le_add_right ..))
  have hu : 0 ≤ diff (info X Y Q ∘ r) i l :=
    sub_nonneg.mpr (info_le X Y hQ (h.mono (Nat.le_add_right ..)) ((h.mono hi).trans h.finish.le))
  rw [diff_comp h.mono,he]
  by_cases hD : span r i l ≤ K
  · have ht : diff (deficit X Y Q) (r i) (k i) ≤ diff (deficit X Y Q ∘ r) i 1 := by
      rw [diff_comp h.mono]
      exact sub_le_sub ((deficit_mono X Y hQ) (Nat.add_le_add_left hk _)) le_rfl
    have h₀ : 0 ≤ γ*l*(α/2) := by positivity
    have h₁ := priced_step X Y hQ h.law hs (hp.cost i hi) (h.terminal hi)
      (half_pos hα) hT hm (by positivity : 0 ≤ γ*l) hr hD hk₁ hk'
      ((hp.margin i hi).trans (le_add_of_nonneg_right h₀))
    rw [diff_comp h.mono (info X Y Q)]
    linarith only [h₁,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ γ*l),
      mul_nonneg (mul_pos hγ hα).le hh]
  · have h₁ := basic_step X Y hQ h.law hs (hp.cost i hi)
    have h₂ := hp.wide i hi (lt_of_not_ge hD)
    have h₃ : full (k i) - diff (deficit X Y Q ∘ r) i 1 ≤ M := by linarith only [hg,hk']
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hγ.le,
      mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ γ*l),
      mul_nonneg (by positivity : 0 ≤ γ*l*(M*T)) hu,
      show 0 ≤ γ*l*α by positivity]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

def logPair {m : ℕ} (a : Ring3 m → ℝ) := full m + log (moment 2 a)

def drop2 {m : ℕ} (a b : Ring3 m → ℝ) :=
  log (moment 2 a / moment 2 (convolve a b))

def excessRate (B M γ T : ℝ) (l : ℕ) :=
  fee B M γ l + γ⁻¹ + 2*M*T*l + 1

variable {m n l K : ℕ} {r k : ℕ → ℕ} {A w e : ℕ → ℝ} {B M α γ T q : ℝ}
    {a b : Ring3 m → ℝ}

theorem gibbs_bounds (ha : Law a) (hb : Law b)
    (hq : ∀ y, b y ≤ exp (-q)) :
    let Q := gibbs 2 a b
    let X : Ring3 m × Ring3 m → Ring3 m := Prod.fst
    let Y : Ring3 m × Ring3 m → Ring3 m := Prod.snd
    let L := drop2 a b
    Law Q ∧ Dominated (push X Q) a ∧
      info X Y Q m ≤ 2*L ∧ deficit X Y Q m ≤ full m - q + L ∧
      logPair a - L ≤ profit X Y Q a m := by
  let Q := gibbs 2 a b
  let X : Ring3 m × Ring3 m → Ring3 m := Prod.fst
  let Y : Ring3 m × Ring3 m → Ring3 m := Prod.snd
  have hl := gibbs_law ha hb (by norm_num : (1:ℝ)<2)
  obtain ⟨hs,he⟩ := gibbs_support_and_loss ha hb (by norm_num : (1:ℝ)<2)
  obtain ⟨hi,_,hh⟩ := gibbs_estimates ha hb (by norm_num : (1:ℝ)<2) hq
  have hs' : Dominated (push X Q) a := by rw [show X = Prod.fst by rfl,push_fst]; exact hs
  refine ⟨hl,hs',?_,?_,?_⟩
  · rw [info_end,push_pair,push_shear]
    unfold drop2
    linarith only [hi]
  · have hpair : SameInfo (pair Y X) (pair X Y) := by
      intro u v
      simp only [pair,Prod.mk.injEq,and_comm]
    change full m - prefixH Y X Q m ≤ _
    rw [prefixH_end,hpair.H_eq]
    unfold H X Y
    rw [push_pair,push_fst]
    unfold Q drop2
    linarith only [hh]
  · rw [profit,potential_end Prod.fst Prod.snd hl ha hs' 2,push_pair,push_fst]
    unfold logPair drop2
    rw [log_div (moment_pos ha 2).ne' (moment_pos (ha.convolve hb) 2).ne']
    linarith only [he]

theorem excessRate_pos (hB : 0 ≤ B) (hM : 0 < M) (hγ : 0 < γ) (hT : 0 < T)
    (l : ℕ) : 0 < excessRate B M γ T l := by
  unfold excessRate fee
  positivity

theorem Profile.noise (h : Profile a n r k A w e B M)
    (hp : Pricing a n l K r A w M α γ)
    (hα : 0 < α) (hγ : 0 < γ) (hT : 0 < T) (hM : 0 < M) (hB : 0 ≤ B)
    (hr : Rigid K (α/2) T) (hb : Law b) (hq : ∀ y, b y ≤ exp (-q)) :
    e n ≤ full m - q + α*(n+w n) +
      excessRate B M γ T l * (1 + drop2 a b + max (A n - logPair a) 0) := by
  let Q := gibbs 2 a b
  let X : Ring3 m × Ring3 m → Ring3 m := Prod.fst
  let Y : Ring3 m × Ring3 m → Ring3 m := Prod.snd
  obtain ⟨hl,hs,hi,hd,hf⟩ := gibbs_bounds h.law hb hq
  have hw := slide_bill (h.scores X Y hl hs)
    (h.bills X Y hl hs hp hα hγ hT hM hr) hp.pos hγ hα (by positivity) hM.le hB
  simp only [Function.comp_apply,h.finish] at hw
  let D := max (A n - logPair a) 0
  have hD : 0 ≤ D := le_max_right _ _
  have hL : 0 ≤ drop2 a b := gibbs_nonneg h.law hb (by norm_num : (1:ℝ)<2)
  have hmax : max (A n - profit X Y Q a m) 0 ≤ D + drop2 a b := by
    refine max_le ?_ (add_nonneg hD hL)
    unfold X Y Q
    linarith only [hf,show A n - logPair a ≤ D from le_max_left _ _]
  have hfee : 0 ≤ fee B M γ l := by unfold fee; positivity
  have h₁ := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ M*T*l)
  have h₂ := mul_le_mul_of_nonneg_right hmax (by positivity : (0:ℝ) ≤ γ⁻¹)
  change e n ≤ _ + excessRate B M γ T l * (1 + drop2 a b + D)
  unfold excessRate
  rw [div_eq_mul_inv] at hw
  unfold X Y Q at h₂
  linarith only [hw,hd,h₁,h₂,hD,hfee,inv_pos.mpr hγ,
    mul_nonneg hfee hL,mul_nonneg hfee hD,show 0 ≤ M*T*l by positivity,
    show 0 ≤ M*T*l*D by positivity]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Finset Real

structure Block where
  t : ℕ
  r : ℕ
  alphabet : Finset ℕ
  inhabited : alphabet.Nonempty
  distinguish : ∀ a ∈ alphabet, ∀ b ∈ alphabet, a ≡ b [MOD 2^t] → a = b

theorem Block.eq {p q : Block} (ht : p.t = q.t) (hr : p.r = q.r)
    (ha : p.alphabet = q.alphabet) : p = q := by
  cases p
  cases q
  congr

def digits (p q : Block) (z : ℕ × ℕ) : ℕ := 2^q.t * z.1 + 3^p.r*z.2

theorem digits_recover (p q : Block) {a b c d : ℕ}
    (hb : b ∈ q.alphabet) (hd : d ∈ q.alphabet)
    (he : digits p q (a,b) ≡ digits p q (c,d) [MOD 2^(p.t+q.t)]) :
    a ≡ c [MOD 2^p.t] ∧ b = d := by
  change 2^q.t*a + 3^p.r*b ≡ 2^q.t*c + 3^p.r*d [MOD 2^(p.t+q.t)] at he
  rw [add_comm p.t,pow_add] at he
  have hc := he.of_dvd (dvd_mul_right (2^q.t) (2^p.t))
  have hz (n : ℕ) : 2^q.t*n ≡ 0 [MOD 2^q.t] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  have hbd := ((hz a).trans (hz c).symm).add_iff_left.mp hc
  have hcomp : Nat.Coprime (2^q.t) (3^p.r) := Nat.Coprime.pow _ _ (by decide)
  have heq := q.distinguish b hb d hd (Nat.ModEq.cancel_left_of_coprime hcomp hbd)
  subst d
  exact ⟨Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_right_cancel' _ he),rfl⟩

theorem digits_inj (p q : Block) :
    Set.InjOn (digits p q) ↑(p.alphabet ×ˢ q.alphabet) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  obtain ⟨h₁,h₂⟩ := digits_recover p q hb hd (by rw [he])
  exact Prod.ext (p.distinguish _ ha _ hc h₁) h₂

def join (p q : Block) : Block where
  t := p.t + q.t
  r := p.r + q.r
  alphabet := (p.alphabet ×ˢ q.alphabet).image (digits p q)
  inhabited := (p.inhabited.product q.inhabited).image _
  distinguish := by
    intro x hx y hy he
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c,d⟩,hcd,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    obtain ⟨h₁,h₂⟩ := digits_recover p q hb hd he
    exact congrArg _ (Prod.ext (p.distinguish _ ha _ hc h₁) h₂)

def blank : Block where
  t := 0
  r := 0
  alphabet := {0}
  inhabited := singleton_nonempty _
  distinguish := by simp

@[simp] theorem join_t (p q : Block) : (join p q).t = p.t + q.t := rfl
@[simp] theorem join_r (p q : Block) : (join p q).r = p.r + q.r := rfl

theorem join_mem {p q : Block} {x : ℕ} :
    x ∈ (join p q).alphabet ↔
      ∃ a ∈ p.alphabet, ∃ b ∈ q.alphabet, 2^q.t*a + 3^p.r*b = x := by
  simp only [join,mem_image,Prod.exists,mem_product,digits]
  grind

@[simp] theorem join_card (p q : Block) :
    (join p q).alphabet.card = p.alphabet.card * q.alphabet.card := by
  rw [join,card_image_of_injOn (digits_inj p q),card_product]

@[simp] theorem blank_join (p : Block) : join blank p = p := by
  apply Block.eq (by simp [blank]) (by simp [blank])
  ext x
  simp [join_mem,blank]

@[simp] theorem join_blank (p : Block) : join p blank = p := by
  apply Block.eq (by simp [blank]) (by simp [blank])
  ext x
  simp [join_mem,blank]

theorem join_assoc (p q w : Block) : join (join p q) w = join p (join q w) := by
  apply Block.eq (by simp [add_assoc]) (by simp [add_assoc])
  ext x
  simp only [join_mem,join_t,join_r]
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
    exact ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,by rw [pow_add,pow_add]; ring⟩
  · rintro ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,by rw [pow_add,pow_add]; ring⟩

def pack : List Block → Block
  | [] => blank
  | p::s => join p (pack s)

@[simp] theorem pack_append (s u : List Block) :
    pack (s++u) = join (pack s) (pack u) := by
  induction s with
  | nil => simp [pack]
  | cons b s ih => simp [pack,ih,join_assoc]

@[simp] theorem pack_singleton (p : Block) : pack [p] = p := by simp [pack]

def size (p : Block) := (p.alphabet.card : ℝ)
theorem size_pos (p : Block) : 0 < size p := Nat.cast_pos.mpr (card_pos.mpr p.inhabited)

@[simp] theorem join_size (p q : Block) : size (join p q) = size p * size q := by
  simp [size]

theorem join_sum {α : Type*} [AddCommMonoid α] (p q : Block) (f : ℕ → α) :
    ∑ x ∈ (join p q).alphabet, f x =
    ∑ a ∈ p.alphabet, ∑ b ∈ q.alphabet, f (digits p q (a,b)) := by
  rw [join,sum_image (digits_inj p q),sum_product]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

variable {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {S : Finset ι} {p q : Block}

def freq (S : Finset ι) (f : ι → α) (x : α) : ℝ :=
  (∑ i ∈ S, if f i = x then 1 else 0) / (S.card:ℝ)

theorem freq_law (h : S.Nonempty) (f : ι → α) : Law (freq S f) where
  nonneg x := div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  total := by
    simp only [freq,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
    have hc : (S.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr h)).ne'
    simp [hc]

omit [Fintype α] in
theorem freq_card (S : Finset ι) (f : ι → α) (x : α) :
    freq S f x = ((S.filter fun i => f i = x).card : ℝ) / S.card := by
  rw [freq,sum_boole]

theorem freq_eval (S : Finset ι) (f : ι → α) (g : α → ℝ) :
    (∑ x, freq S f x * g x) = (∑ i ∈ S, g (f i)) / (S.card:ℝ) := by
  simp only [freq,div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  simp [mul_comm]

omit [Fintype β] in
theorem freq_push (S : Finset ι) (f : ι → α) (g : α → β) :
    push g (freq S f) = freq S (g ∘ f) := by
  funext y
  have he := freq_eval S f (fun x => if g x = y then 1 else 0)
  simpa only [push,freq,Function.comp_apply,mul_ite,mul_one,mul_zero] using he

def proj (p : Block) (m : ℕ) : Ring3 m → ℝ :=
  freq p.alphabet fun x => (x : Ring3 m)
def law (p : Block) := proj p p.r
def diag (p : Block) :=
  (p.alphabet ×ˢ p.alphabet).filter fun u => (u.1 : Ring3 p.r) = (u.2 : Ring3 p.r)
def pairs (p : Block) := ((diag p).card : ℝ)
def energy (p : Block) := logPair (law p)

theorem proj_law (p : Block) (m : ℕ) : Law (proj p m) := freq_law p.inhabited _
theorem valid (p : Block) : Law (law p) := proj_law p _
theorem diag_mem {z : ℕ × ℕ} :
    z ∈ diag p ↔ z.1 ∈ p.alphabet ∧ z.2 ∈ p.alphabet ∧ (z.1 : Ring3 p.r) = z.2 := by
  simp only [diag,mem_filter,mem_product,and_assoc]

theorem diag_ne (p : Block) : (diag p).Nonempty := by
  obtain ⟨x,hx⟩ := p.inhabited
  exact ⟨(x,x),diag_mem.mpr ⟨hx,hx,rfl⟩⟩

theorem pairs_pos (p : Block) : 0 < pairs p := Nat.cast_pos.mpr (card_pos.mpr (diag_ne p))

theorem law_eval (p : Block) (g : Ring3 p.r → ℝ) :
    (∑ x, law p x * g x) = (∑ i ∈ p.alphabet, g i) / size p := freq_eval _ _ _

theorem diag_sum (p : Block) (f : ℕ → ℕ → ℝ) :
    (∑ z ∈ diag p, f z.1 z.2) = ∑ i ∈ p.alphabet, ∑ j ∈ p.alphabet,
      if (i : Ring3 p.r) = j then f i j else 0 := by
  rw [diag,sum_filter,sum_product]

theorem pairs_eq (p : Block) :
    pairs p = ∑ i ∈ p.alphabet, ∑ j ∈ p.alphabet,
      if (i : Ring3 p.r) = j then (1:ℝ) else 0 := by
  unfold pairs
  simpa only [sum_const,nsmul_eq_mul,mul_one] using diag_sum p (fun _ _ => 1)

theorem moment_sq {G : Type*} [Fintype G] (a : G → ℝ) :
    moment 2 a = ∑ x, a x * a x := by simp only [moment,Real.rpow_two,pow_two]

theorem moment_pairs (p : Block) : moment 2 (law p) = pairs p / (size p)^2 := by
  rw [moment_sq,law_eval]
  have h (j : ℕ) : law p j = (∑ i ∈ p.alphabet,
      if (i : Ring3 p.r) = j then (1:ℝ) else 0) / size p := rfl
  simp_rw [h]
  rw [pairs_eq,sum_comm (s:=p.alphabet)]
  simp only [div_eq_mul_inv,← sum_mul,pow_two,mul_inv, mul_assoc]

theorem energy_eq (p : Block) :
    energy p = full p.r + log (pairs p) - 2*log (size p) := by
  have h := size_pos p
  rw [energy,logPair,moment_pairs,log_div (pairs_pos p).ne' (by positivity),log_pow]
  push_cast
  ring

@[simp] theorem energy_blank : energy blank = 0 := by
  rw [energy_eq,pairs_eq]
  simp only [size,blank,full_zero,sum_singleton]
  simp

theorem energy_le_full (p : Block) : energy p ≤ full p.r := by
  have hl : moment 2 (law p) ≤ 1 := by
    rw [moment_sq]
    refine le_trans (sum_le_sum (g:=law p) ?_) (valid p).total.le
    exact fun i _ => mul_le_of_le_one_right ((valid p).nonneg i) ((valid p).le_one i)
  exact add_le_of_nonpos_right (log_nonpos (moment_pos (valid p) 2).le hl)

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

def shiftInt (p q : Block) (a b : ℕ) : ℤ :=
  2^q.t * (((a:ℤ)-b) / 3^p.r)

def shift (p q : Block) (z : ℕ × ℕ) : Ring3 q.r := (shiftInt p q z.1 z.2 : ℤ)

def noise (p q : Block) := freq (diag p) (shift p q)

theorem noise_law (p q : Block) : Law (noise p q) := freq_law (diag_ne p) _

theorem noise_eval (p q : Block) (f : Ring3 q.r → ℝ) :
    (∑ x, noise p q x * f x) = (∑ z ∈ diag p, f (shift p q z)) / pairs p := freq_eval _ _ _

theorem natCast3 {m : ℕ} {a b : ℕ} :
    (a : Ring3 m) = b ↔ (3:ℤ)^m ∣ (a:ℤ)-b := by
  rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd]
  push_cast
  rfl

variable {p q : Block} {a b c d u v : ℕ}

theorem first_low {m t : ℕ} (he : (2^t*a+3^m*u) ≡ (2^t*b+3^m*v) [MOD 3^m]) :
    a ≡ b [MOD 3^m] := by
  have hz (w : ℕ) : 3^m*w ≡ 0 [MOD 3^m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  have hc : Nat.Coprime (3^m) (2^t) := Nat.Coprime.pow _ _ (by decide)
  exact Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel ((hz u).trans (hz v).symm) he)

theorem shift_ident (q : Block) (he : (a : Ring3 p.r) = b) :
    (3:ℤ)^p.r * shiftInt p q a b = 2^q.t * ((a:ℤ)-b) := by
  rw [shiftInt,mul_left_comm,Int.mul_ediv_cancel' (natCast3.mp he)]

theorem digits_low (p q : Block) (a b u v : ℕ)
    (he : (digits p q (a,u) : Ring3 (join p q).r) = digits p q (b,v)) :
    (a : Ring3 p.r) = b := by
  rw [ZMod.natCast_eq_natCast_iff] at he ⊢
  exact first_low (he.of_dvd (pow_dvd_pow 3 (Nat.le_add_right p.r q.r)))

theorem digits_shift (q : Block) (he : (a : Ring3 p.r) = b) (u v : ℕ) :
    (digits p q (a,u) : Ring3 (join p q).r) = digits p q (b,v) ↔
    (u : Ring3 q.r) + shift p q (a,b) = v := by
  have hf : (digits p q (a,u) : ℤ) - digits p q (b,v) =
      3^p.r * ((u:ℤ) + shiftInt p q a b - v) := by
    simp only [digits,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_sub,mul_add (3^p.r : ℤ) (u:ℤ),shift_ident q he]
    ring
  rw [natCast3,hf,join_r,pow_add,Int.mul_dvd_mul_iff_left (by positivity)]
  have hh : ((u:ℤ) + shiftInt p q a b - v : Ring3 q.r) =
      (u : Ring3 q.r) + shift p q (a,b) - v := by simp [shift]
  rw [← sub_eq_zero,← hh]
  simp only [Int.cast_natCast]
  have h₁ : (((u:ℤ)+shiftInt p q a b - v : ℤ) : Ring3 q.r) =
      (u:Ring3 q.r) + shiftInt p q a b - v := by push_cast; rfl
  rw [← h₁,ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

theorem digits_diagonal (p q : Block) (a b u v : ℕ) :
    (digits p q (a,u) : Ring3 (join p q).r) = digits p q (b,v) ↔
      (a : Ring3 p.r) = b ∧ (u : Ring3 q.r) + shift p q (a,b) = v := by
  constructor
  · intro h
    have ha := digits_low p q a b u v h
    exact ⟨ha,(digits_shift q ha u v).mp h⟩
  · rintro ⟨ha,h⟩
    exact (digits_shift q ha u v).mpr h

theorem shift_injective (ha : (a : Ring3 p.r) = b) (hc : (c : Ring3 p.r) = b)
    (he : shift p q (a,b) = shift p q (c,b)) :
    a ≡ c [MOD 3^(p.r+q.r)] := by
  have hf : (3:ℤ)^q.r ∣ shiftInt p q a b - shiftInt p q c b := by
    rw [shift,shift,eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub] at he
    push_cast at he
    exact he
  have hg := mul_dvd_mul_left ((3:ℤ)^p.r) hf
  rw [← pow_add,mul_sub,shift_ident q ha,shift_ident q hc,
    ← mul_sub,sub_sub_sub_cancel_right] at hg
  have hh : 2^q.t*c ≡ 2^q.t*a [MOD 3^(p.r+q.r)] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [← mul_sub]
    exact hg
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)) hh.symm

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

def translated (q : Block) (y : Ring3 q.r) : ℝ :=
  ∑ x, law q x * law q (x+y)

theorem translated_eq (q : Block) (y : Ring3 q.r) :
    translated q y * (size q)^2 =
      ∑ u ∈ q.alphabet, ∑ v ∈ q.alphabet, if (u:Ring3 q.r)+y = v then (1:ℝ) else 0 := by
  have he (u : ℕ) : law q ((u:Ring3 q.r)+y) =
      (∑ v ∈ q.alphabet, if (u:Ring3 q.r)+y = v then 1 else 0) / size q := by
    simp only [law,proj,freq,size,eq_comm]
  rw [translated,law_eval]
  simp_rw [he]
  simp only [div_eq_mul_inv,← sum_mul]
  have hp := size_pos q
  field_simp

theorem pairs_join_sum (p q : Block) :
    pairs (join p q) = ∑ z ∈ diag p, translated q (shift p q z) * (size q)^2 := by
  rw [pairs_eq,join_sum]
  have hm (x : ℕ) := join_sum p q (fun y => if (x : Ring3 (join p q).r) = y
    then (1:ℝ) else 0)
  simp_rw [hm]
  rw [show (∑ z ∈ diag p, translated q (shift p q z) * size q ^ 2) =
    ∑ a ∈ p.alphabet, ∑ b ∈ p.alphabet,
      if (a:Ring3 p.r)=b then translated q (shift p q (a,b)) * size q ^ 2 else 0
    from diag_sum p (fun a b => translated q (shift p q (a,b)) * size q ^ 2)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases he : (a:Ring3 p.r)=b
  · simp only [digits_diagonal,he,true_and,ite_true,translated_eq]
  · simp only [digits_diagonal,he,false_and,ite_false,sum_const_zero]

theorem dot_conv {m : ℕ} (a b : Ring3 m → ℝ) :
    (∑ x, a x * convolve a b x) =
      ∑ y, b y * ∑ x, a x * a (x+y) := by
  have he := shear_sum (independent a b) (fun z => a z.1)
  rw [sum_left _ a,Fintype.sum_prod_type, sum_comm] at he
  rw [show (∑ x, a x * convolve a b x) =
      ∑ x, left (shear (independent a b)) x * a x
      from sum_congr rfl (fun _ _ => mul_comm _ _),he]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [independent]
  ring

theorem pairs_join (p q : Block) :
    pairs (join p q) = (∑ x, law q x * convolve (law q) (noise p q) x) *
      pairs p * (size q)^2 := by
  rw [pairs_join_sum,dot_conv,← sum_mul]
  change _ = (∑ y, noise p q y * translated q y) * _ * _
  rw [noise_eval,div_mul_cancel₀ _ (pairs_pos p).ne']

theorem joint_moment (p q : Block) :
    moment 2 (law (join p q)) = moment 2 (law p) *
      ∑ x, law q x * convolve (law q) (noise p q) x := by
  rw [moment_pairs,moment_pairs,pairs_join,join_size]
  have hp := size_pos p
  have hq := size_pos q
  field_simp

theorem energy_gain (p q : Block) :
    drop2 (law q) (noise p q) ≤ 2 * (energy p + energy q - energy (join p q)) := by
  let a := law q
  let b := noise p q
  let c := convolve a b
  let D := ∑ x, a x * c x
  have hd : moment 2 (law (join p q)) = moment 2 (law p)*D := joint_moment p q
  have hpos := moment_pos (valid (join p q)) 2
  rw [hd] at hpos
  have hp := moment_pos (valid p) 2
  have hm : 0 < D := pos_of_mul_pos_right hpos hp.le
  have hs : D^2 ≤ moment 2 a * moment 2 c := by
    simp only [moment_sq,← pow_two]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have ha := moment_pos (valid q) 2
  have hc := moment_pos ((valid q).convolve (noise_law p q)) 2
  have hi := log_le_log (pow_pos hm 2) hs
  rw [log_pow,log_mul ha.ne' hc.ne'] at hi
  unfold energy logPair drop2
  rw [hd,log_div ha.ne' hc.ne',log_mul hp.ne' hm.ne',join_r,full_add]
  push_cast at hi
  linarith only [hi]

theorem energy_join_le (p q : Block) : energy (join p q) ≤ energy p + energy q := by
  have hh := gibbs_nonneg (valid q) (noise_law p q) (by norm_num : (1:ℝ)<2)
  have h := le_trans hh (energy_gain p q)
  linarith only [h]

end MathFind.Collision
end
end
