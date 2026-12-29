import Conjectures.Collatz.InverseUniformGrowth.G054
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
section
 
noncomputable section
namespace MathFind.Full

structure Step where
  t : ℕ
  r : ℕ
  c : ℤ
deriving DecidableEq

def regular (b : Step) : Prop := b.t ≤ 8 * b.r ∧ 2 * b.r ≤ b.t

structure Motion (d : ℕ) (x : ℝ) (b : Step) (y : ℝ) : Prop where
  wide : d ≤ b.t
  hits : b.r ≤ b.t
  carry : ¬(2 : ℤ)^d ∣ b.c
  small : |y| ≤ (2 : ℝ)^d
  link : (3 : ℝ)^b.r * y = 2^b.t * (x + (b.c : ℝ))

inductive Tape (d : ℕ) : ℝ → List Step → ℝ → Prop where
  | nil (x : ℝ) : Tape d x [] x
  | cons {x y z : ℝ} {b : Step} {s : List Step} :
      Motion d x b y → Tape d y s z → Tape d x (b::s) z

def elapsed : List Step → ℕ
  | [] => 0
  | b::s => b.t + elapsed s

def landed : List Step → ℕ
  | [] => 0
  | b::s => b.r + landed s


 
def approx : List Step → ℤ → ℤ
  | [], c => -c
  | b::s, c => 3^b.r * approx s c - 2^(b.t + elapsed s) * b.c

variable {d : ℕ} {x y z : ℝ} {s u : List Step} {b : Step}

@[simp] theorem elapsed_append (s u : List Step) :
    elapsed (s ++ u) = elapsed s + elapsed u := by
  induction s with
  | nil => simp [elapsed]
  | cons b s ih => simp [elapsed,ih,add_assoc]

@[simp] theorem landed_append (s u : List Step) :
    landed (s ++ u) = landed s + landed u := by
  induction s with
  | nil => simp [landed]
  | cons b s ih => simp [landed,ih,add_assoc]

theorem Tape.append (h : Tape d x s y) (g : Tape d y u z) : Tape d x (s ++ u) z := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem Tape.cut (h : Tape d x (s ++ u) z) : ∃ y, Tape d x s y ∧ Tape d y u z := by
  induction s generalizing x with
  | nil => exact ⟨x,.nil _,h⟩
  | cons b s ih =>
    cases h with
    | cons e g =>
      obtain ⟨w,h₁,h₂⟩ := ih g
      exact ⟨w,.cons e h₁,h₂⟩

theorem Tape.landed_le (h : Tape d x s y) : landed s ≤ elapsed s := by
  induction h with
  | nil => exact le_rfl
  | cons e _ ih => exact Nat.add_le_add e.hits ih

theorem prime23 : IsCoprime (2 : ℤ) 3 := ⟨-1,1,by norm_num⟩

theorem Tape.approx_nonzero (h : Tape d x s y) (c : ℤ) (hc : ¬ (2 : ℤ)^d ∣ c) :
    ¬(2 : ℤ)^d ∣ approx s c := by
  induction h with
  | nil => simpa [approx] using hc
  | @cons x y z b s e _ ih =>
    have hm : (2 : ℤ)^d ∣ 2^(b.t + elapsed s) * b.c :=
      dvd_mul_of_dvd_left (pow_dvd_pow _ (e.wide.trans (Nat.le_add_right ..))) _
    rw [approx,dvd_sub_left hm]
    exact fun g => ih ((prime23.pow).dvd_of_dvd_mul_left g)

theorem Tape.identity (h : Tape d x s y) (c : ℤ) :
    2^(elapsed s)*x - (approx s c : ℝ) = 3^(landed s)*(y+c) := by
  induction h with
  | nil => simp [approx,elapsed,landed]
  | @cons x y z b s e _ ih =>
    simp only [approx,elapsed,landed,pow_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat]
    rw [mul_assoc ((3:ℝ)^b.r), ← ih]
    linear_combination -(2:ℝ)^(elapsed s) * e.link

theorem three_pow_le (n : ℕ) : (3 : ℝ)^n ≤ 2^(2*n) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem regular_growth (h : regular b) :
    (3 : ℝ)^b.r * 2^(b.t / 8) ≤ 2^b.t := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by positivity) (by norm_num)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul, Nat.mul_comm b.r 4, pow_mul]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3^4)
    (by norm_num : (3:ℝ)^4 ≤ 2^7) b.r
  rw [← pow_mul (2:ℝ)] at he
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^((b.t/8)*4))).trans ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have := h.2
  omega

theorem Motion.contract (h : Motion d x b y) (hb : regular b) {L : ℕ}
    (ht : 8*(L+d) ≤ b.t) : (2 : ℝ)^L * |x+b.c| ≤ 1 := by
  have hs : (3 : ℝ)^b.r * 2^(L+d) ≤ 2^b.t := by
    refine le_trans ?_ (regular_growth hb)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^b.t)
  have he := congrArg abs h.link
  simp only [abs_mul,abs_of_pos (by positivity : 0 < (3 : ℝ)^b.r),
    abs_of_pos (by positivity : 0 < (2 : ℝ)^b.t)] at he
  rw [mul_left_comm,← he,mul_one,mul_left_comm]
  rw [pow_add] at hs
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.small
    (by positivity : 0 ≤ (2:ℝ)^L)) (by positivity : 0 ≤ (3:ℝ)^b.r)).trans hs

theorem Tape.accuracy (h : Tape d x s y) (e : Motion d y b z) (hb : regular b)
    {L : ℕ} (ht : 8*(L + 2*elapsed s + d) ≤ b.t) :
    2^L * |2^(elapsed s)*x - (approx s b.c : ℝ)| ≤ (1:ℝ) := by
  rw [h.identity,abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^(landed s)),← mul_assoc]
  refine le_trans ?_ (e.contract hb ht)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left ((three_pow_le _).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h.landed_le))) (by positivity)

 
theorem approx_extend (s u : List Step) (b : Step) (c : ℤ) :
    (3 : ℤ)^b.r ∣ approx (s ++ b::u) c - 2^(elapsed (b::u)) * approx s b.c := by
  induction s with
  | nil =>
    simp only [List.nil_append,approx,elapsed]
    rw [mul_neg, sub_neg_eq_add, sub_add_cancel]
    exact dvd_mul_right _ _
  | cons a s ih =>
    have he : approx ((a::s) ++ b::u) c - 2^(elapsed (b::u)) * approx (a::s) b.c =
        3^a.r * (approx (s ++ b::u) c - 2^(elapsed (b::u)) * approx s b.c) := by
      simp only [List.cons_append,approx,elapsed_append,pow_add]
      ring
    rw [he]
    exact dvd_mul_of_dvd_right ih _

end MathFind.Full
end
end

section
 
noncomputable section
namespace MathFind.Full

def Sees (d : ℕ) (x : ℝ) (s : List Step) (b : Step) : Prop :=
  regular b ∧ ∃ y z, Tape d x s y ∧ Motion d y b z

structure NearSight (d L : ℕ) (x : ℝ) (s : List Step) (b : Step) : Prop where
  sees : Sees d x s b
  width : elapsed s + d + 2 ≤ L
  strong : 8 * (2 + 2*elapsed s + d) ≤ b.t

structure FarSight (d W : ℕ) (x : ℝ) (s : List Step) (b : Step) : Prop where
  sees : Sees d x s b
  width : elapsed s ≤ W
  strong : 8 * (8*W + 2*elapsed s + d) ≤ b.t

def Ordered (s : List Step) (b : Step) (u : List Step) (a : Step) : Prop :=
  (s = u ∧ b = a) ∨ ∃ v, u = s ++ b :: v

structure Clue (L W : ℕ) (x : ℝ) (n : ℕ) (A : ℤ) : Prop where
  span : n ≤ W
  size : (1:ℝ) ≤ 2^L * |x|
  error : 2^(8*W) * |2^n*x - (A : ℝ)| ≤ (1:ℝ)
  order : ¬(3:ℤ)^L ∣ A

variable {d L W : ℕ} {x y z : ℝ} {s u : List Step} {a b : Step}

theorem NearSight.approx (h : NearSight d L x s b) :
    1 ≤ |(Full.approx s b.c : ℝ)| ∧
    4 * |2^(elapsed s)*x - (Full.approx s b.c : ℝ)| ≤ (1:ℝ) := by
  obtain ⟨hb,_,_,hs,he⟩ := h.sees
  have hn : Full.approx s b.c ≠ 0 :=
    fun h₀ => hs.approx_nonzero _ he.carry (h₀.symm ▸ dvd_zero _)
  refine ⟨by exact_mod_cast Int.one_le_abs hn,?_⟩
  simpa only [show (2:ℝ)^2 = 4 by norm_num] using hs.accuracy he hb h.strong

theorem NearSight.size (h : NearSight d L x s b) : 1 ≤ 2^L * |x| := by
  have he := abs_sub_abs_le_abs_sub (Full.approx s b.c : ℝ) (2^(elapsed s)*x)
  rw [abs_sub_comm,abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(elapsed s))] at he
  have hi : elapsed s + 1 ≤ L := by have := h.width; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (abs_nonneg x))
  rw [pow_succ]
  linarith only [h.approx.1,h.approx.2,he]

theorem NearSight.not_dvd (h : NearSight d L x s b) (hx : |x| ≤ (2:ℝ)^d) :
    ¬ (3 : ℤ)^(elapsed s + d + 2) ∣ Full.approx s b.c := by
  have he := abs_sub_abs_le_abs_sub (Full.approx s b.c : ℝ) (2^(elapsed s)*x)
  rw [abs_sub_comm,abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(elapsed s))] at he
  have hq := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^(elapsed s))
  rw [← pow_add] at hq
  have hu : |(Full.approx s b.c : ℝ)| < (3:ℝ)^(elapsed s + d + 2) := by
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) ≤ 3) (elapsed s + d + 2))
    rw [pow_add]
    linarith only [hq,he,h.approx.2,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)
      (n := elapsed s + d)]
  intro hdiv
  have hv : |Full.approx s b.c| < (3:ℤ)^(elapsed s + d + 2) := by exact_mod_cast hu
  have hi := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
    exact_mod_cast (show (Int.natAbs (Full.approx s b.c) : ℤ) <
      (Int.natAbs ((3:ℤ)^(elapsed s + d + 2)) : ℤ) from by
        rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos
          (by positivity : (0:ℤ) < 3^(elapsed s+d+2))]; exact hv))
  have := h.approx.1
  norm_num [hi] at this

theorem NearSight.far_order (h : NearSight d L x s b) (hx : |x| ≤ (2:ℝ)^d)
    (ho : Ordered s b u a) : ¬ (3:ℤ)^L ∣ Full.approx u a.c := by
  intro hd
  have hm := dvd_trans (pow_dvd_pow (3:ℤ) h.width) hd
  apply h.not_dvd hx
  rcases ho with ⟨rfl,rfl⟩ | ⟨v,rfl⟩
  · exact hm
  · have ht : elapsed s + d + 2 ≤ b.r := by
      have := h.strong
      have := h.sees.1.1
      omega
    have hg := dvd_trans (pow_dvd_pow (3:ℤ) ht) (approx_extend s v b a.c)
    exact (prime23.symm.pow).dvd_of_dvd_mul_left ((dvd_sub_right hm).mp hg)

theorem make_clue (h : NearSight d L x s b) (g : FarSight d W x u a)
    (hx : |x| ≤ (2:ℝ)^d) (ho : Ordered s b u a) :
    Clue L W x (elapsed u) (approx u a.c) := by
  obtain ⟨ha,_,_,hu,he⟩ := g.sees
  exact ⟨g.width,h.size,hu.accuracy he ha g.strong,h.far_order hx ho⟩

theorem Motion.carry_unique (h : Motion d x a y) (g : Motion d x b z)
    (ha : regular a) (hb : regular b) (ta : 8*(2+d) ≤ a.t) (tb : 8*(2+d) ≤ b.t) :
    a.c = b.c := by
  have h₁ := h.contract ha ta
  have h₂ := g.contract hb tb
  have hh : |((a.c-b.c : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [show (a.c : ℝ) - b.c = (x + a.c) - (x + b.c) by ring]
    have ht := abs_sub_le (x + (a.c : ℝ)) 0 (x + b.c)
    rw [sub_zero,zero_sub,abs_neg] at ht
    linarith only [ht,h₁,h₂]
  by_contra hne
  have ho : (1:ℝ) ≤ |((a.c-b.c : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  exact hh.not_ge ho

end MathFind.Full
end
end

section
 
noncomputable section
namespace MathFind.Full

variable {d L W n m r s t u : ℕ} {x y z : ℝ} {a b : Step} {A B : ℤ}

theorem Motion.reduced (h : Motion d x a y) (g : Motion d x b z) (hc : a.c = b.c)
    (ht : a.t / W = b.t / W) (hr : a.r / W = b.r / W) :
    (2:ℝ)^(b.t % W) * 3^(a.r % W) * y = 2^(a.t % W) * 3^(b.r % W) * z := by
  have he : (2:ℝ)^b.t * (3^a.r * y) = 2^a.t * (3^b.r * z) := by
    rw [h.link,g.link,hc,mul_left_comm]
  have hw (k : ℝ) (i : ℕ) : k^i = k^(i % W) * k^(W*(i/W)) := by
    rw [← pow_add,Nat.mod_add_div]
  rw [hw _ b.t,hw _ a.r,hw _ a.t,hw _ b.r,ht,hr] at he
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^(W*(b.t/W)) * 3^(W*(b.r/W)) ≠ 0)
  convert he using 1 <;> ring

theorem Clue.scaled (h : Clue L W y n A) (hw : 0 < W)
    (ht : t ≤ 2*W) (hr : r ≤ W) :
    4 * |((2^t * 3^r * A : ℤ):ℝ) - 2^t * 3^r * (2^n * y)| ≤ 1 := by
  push_cast
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^t * 3^r),
    abs_sub_comm,← mul_assoc]
  refine le_trans ?_ h.error
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h3 := three_pow_le r
  have h4 : (4:ℝ) = 2^2 := by norm_num
  rw [h4]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
    (by positivity : (0:ℝ) ≤ 2^t)) (by norm_num : (0:ℝ) ≤ 2^2)) ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem Clue.integer_eq (h : Clue L W y n A) (g : Clue L W z m B) (hw : 0 < W)
    (ht : t ≤ W) (hu : u ≤ W) (hr : r ≤ W) (hs : s ≤ W)
    (he : (2:ℝ)^u * 3^r * y = 2^t * 3^s * z) :
    (2:ℤ)^(m+u) * 3^r * A = 2^(n+t) * 3^s * B := by
  have h₁ := h.scaled hw (show m+u ≤ 2*W by have := g.span; omega) hr
  have h₂ := g.scaled hw (show n+t ≤ 2*W by have := h.span; omega) hs
  have hc : (2:ℝ)^(m+u) * 3^r * (2^n*y) = 2^(n+t) * 3^s * (2^m*z) := by
    rw [pow_add,pow_add]
    linear_combination (2:ℝ)^m * 2^n * he
  rw [hc] at h₁
  by_contra hne
  have hn := Int.one_le_abs (sub_ne_zero.mpr hne)
  have hf : (1:ℝ) ≤ |((2^(m+u) * 3^r * A : ℤ) : ℝ) - ((2^(n+t) * 3^s * B : ℤ) : ℝ)| :=
    by exact_mod_cast hn
  have hb := abs_sub_le ((2^(m+u) * 3^r * A : ℤ) : ℝ)
    (2^(n+t) * 3^s * (2^m*z)) ((2^(n+t) * 3^s * B : ℤ) : ℝ)
  rw [abs_sub_comm] at h₂
  linarith only [h₁,h₂,hb,hf]

theorem exponent_le (h : ¬ (3 : ℤ)^L ∣ A) (hm : r ≡ s [MOD L])
    (he : (2:ℤ)^u * 3^r * A = 2^t * 3^s * B) : s ≤ r := by
  by_contra! hn
  have hL := Nat.le_of_dvd (Nat.sub_pos_of_lt hn) ((Nat.modEq_iff_dvd' hn.le).mp hm)
  have hd : (3:ℤ)^(r+L) ∣ 2^u * 3^r * A := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by omega : r+L ≤ s)) _) _
  rw [pow_add, mul_comm ((2:ℤ)^u), mul_assoc] at hd
  exact h ((prime23.symm.pow).dvd_of_dvd_mul_left
    (Int.dvd_of_mul_dvd_mul_left (by positivity) hd))

theorem Clue.count_eq (h : Clue L W y n A) (g : Clue L W z m B) (hw : 0 < W)
    (ht : t ≤ W) (hu : u ≤ W) (hr : r ≤ W) (hs : s ≤ W)
    (hm : r ≡ s [MOD L]) (he : (2:ℝ)^u * 3^r * y = 2^t * 3^s * z) :
    r = s := by
  have hem := h.integer_eq g hw ht hu hr hs he
  exact le_antisymm (exponent_le g.order hm.symm hem.symm) (exponent_le h.order hm hem)

theorem time_le (h : (1:ℝ) ≤ 2^L * |y|) (g : |z| ≤ (2:ℝ)^d)
    (hm : u ≡ t [MOD L+d+1]) (he : (2:ℝ)^u * y = 2^t * z) : u ≤ t := by
  apply hm.le_of_lt_add
  by_contra! hn
  have hc := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^u),
    abs_of_pos (by positivity : (0:ℝ)<2^t)] at hc
  have h₁ := mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ 2^t)
  rw [← hc,← pow_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) (abs_nonneg y)
  have h₃ := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(t+d))
  rw [show t + (L+d+1) = (t+d) + L + 1 by omega, pow_succ,pow_add (2:ℝ) (t+d)] at h₂
  linarith only [h₁,h₂,h₃,show (0:ℝ) < 2^(t+d) by positivity]

end MathFind.Full
end
end

section
 
noncomputable section
namespace MathFind.Full

structure Tag where
  timeLo : ℕ
  timeHi : ℕ
  countHi : ℕ
  countLo : ℕ
deriving DecidableEq

def encode (d L W : ℕ) (b : Step) : Tag :=
  ⟨b.t % (L+d+1), b.t / W, b.r / W, (b.r % W) % L⟩

def Lights (d L W : ℕ) (x : ℝ) : Prop :=
  ∃ s b u a, NearSight d L x s b ∧ FarSight d W x u a ∧ Ordered s b u a

variable {d L W M : ℕ} {x y z : ℝ} {a b : Step}

theorem Lights.has_clue (h : Lights d L W x) (hx : |x| ≤ (2:ℝ)^d) :
    ∃ n A, Clue L W x n A := by
  obtain ⟨s,b,u,a,hs,hu,ho⟩ := h
  exact ⟨_,_,make_clue hs hu hx ho⟩

theorem reverse_decode (h : Motion d x a y) (g : Motion d x b z)
    (ha : regular a) (hb : regular b) (ta : 8*(2+d) ≤ a.t) (tb : 8*(2+d) ≤ b.t)
    (hw : 0 < W) (hy : Lights d L W y) (hz : Lights d L W z)
    (he : encode d L W a = encode d L W b) :
    a.t = b.t ∧ a.r = b.r ∧ a.c = b.c ∧ y = z := by
  have hc := h.carry_unique g ha hb ta tb
  simp only [encode,Tag.mk.injEq] at he
  obtain ⟨ht,htw,hrw,hr⟩ := he
  have ht' : a.t ≡ b.t [MOD L+d+1] := ht
  have hr' : a.r % W ≡ b.r % W [MOD L] := hr
  obtain ⟨n,A,hA⟩ := hy.has_clue h.small
  obtain ⟨m,B,hB⟩ := hz.has_clue g.small
  have hrr := hA.count_eq hB hw (Nat.mod_lt _ hw).le (Nat.mod_lt _ hw).le
    (Nat.mod_lt _ hw).le (Nat.mod_lt _ hw).le hr' (h.reduced g hc htw hrw)
  have heq : a.r = b.r := by
    calc
      a.r = a.r % W + W*(a.r/W) := (Nat.mod_add_div ..).symm
      _ = b.r := by rw [hrr,hrw,Nat.mod_add_div]
  have hh : (2:ℝ)^b.t * y = 2^a.t * z := by
    apply mul_left_cancel₀ (by positivity : (3:ℝ)^a.r ≠ 0)
    rw [mul_left_comm, h.link, mul_left_comm ((3:ℝ)^a.r), heq, g.link, hc, mul_left_comm]
  have htt : a.t = b.t :=
    le_antisymm (time_le hB.size h.small ht' hh.symm) (time_le hA.size g.small ht'.symm hh)
  rw [htt] at hh
  exact ⟨htt,heq,hc,mul_left_cancel₀ (by positivity) hh⟩

 
def tags (d L M : ℕ) : Finset Tag :=
  ((Finset.range (L+d+1) ×ˢ Finset.range M) ×ˢ (Finset.range M ×ˢ Finset.range L)).image
    fun p => ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩

theorem tags_card (d L M : ℕ) : (tags d L M).card ≤ (L+d+1)*M*(M*L) := by
  refine Finset.card_image_le.trans ?_
  simp

theorem encode_mem (h : Motion d x b y) (hl : 0 < L) (hm : 0 < W) (ht : b.t < M*W) :
    encode d L W b ∈ tags d L M := by
  have ht' : b.t / W < M := (Nat.div_lt_iff_lt_mul hm).mpr ht
  have hr' : b.r / W < M := (Nat.div_le_div_right h.hits).trans_lt ht'
  exact Finset.mem_image.mpr ⟨((_,_),(_,_)),
    Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos (L+d))),
        Finset.mem_range.mpr ht'⟩,
       Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr',
        Finset.mem_range.mpr (Nat.mod_lt _ hl)⟩⟩,rfl⟩

end MathFind.Full
end
end
