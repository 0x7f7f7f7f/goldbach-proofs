import Conjectures.OddPerfect.ZelinskyZ08.Tree
import Conjectures.OddPerfect.ZelinskyZ08.Guess

namespace Conjectures.OddPerfect.ZelinskyZ12First313

/-! Last-pair pruning for the totient gap three.
The tuple is represented by its initial product P and twice its totient T.
We reuse the tree bounds of Zed08 and the coefficient-hint idea of
Conjectures.OddPerfect.ZelinskyZ11.Bounds. No hint is trusted. -/

namespace Z12Pair

open Zed08

/-- If u,v are the last two primes and l ≤ u < v, use
D (u-l)(v-l) ≥ 0 to bound their half-sum. -/
theorem half_sum_bounds {P T u v l : ℕ} (hpt : P < T) (hu : 1 < u)
    (huo : Odd u) (hvo : Odd v) (huv : u < v) (hl : l ≤ u)
    (hT : T < (T-P)*l)
    (he : P*u*v = T*(u-1)*(v-1)+3) :
    ∃ s : ℕ, l ≤ s ∧ (2*T)*s ≡ T+3 [MOD T-P] ∧
      2*((T-P)*l-T)*s + T + 3 ≤ (T-P)*l*l := by
  have hv : 1 < v := hu.trans huv
  obtain ⟨k, hk⟩ := huo
  obtain ⟨j, hj⟩ := hvo
  let s := k+j+1
  have hs : 2*s = u+v := by unfold s; omega
  have hsum : (2*T)*s = (T-P)*(u*v)+(T+3) := by
    zify [hpt.le,hu.le,hv.le] at he hs ⊢
    linear_combination he + T * hs
  refine ⟨s,by omega,?_,?_⟩
  · change (2*T)*s % (T-P) = (T+3) % (T-P)
    rw [hsum, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  · have hpos := mul_nonneg (Nat.zero_le (T-P)) (Nat.zero_le ((u-l)*(v-l)))
    zify [hT.le, hpt.le, hl, hl.trans huv.le] at hs hsum hpos ⊢
    linear_combination hpos + ((T:ℤ)-P)*l * hs - hsum

/-- A modular witness r may be produced by any method. Only its residue
and the upper bound on the half-sum are used. -/
def clearsWith (D T l r : ℕ) : Bool :=
  let s := l + r % (D / Nat.gcd D (2*T))
  T < D*l && (2*T)*s % D == (T+3) % D && D*l*l < 2*(D*l-T)*s+T+3

theorem clearsWith_sound {P T u v l r : ℕ} (hc : clearsWith (T-P) T l r = true)
    (hpt : P < T) (hu : 1 < u) (huo : Odd u) (hvo : Odd v)
    (huv : u < v) (hl : l ≤ u) (he : P*u*v = T*(u-1)*(v-1)+3) : False := by
  simp only [clearsWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hlt,hs₀⟩,hbad⟩ := hc
  obtain ⟨s,hls,hs,hhi⟩ := half_sum_bounds hpt hu huo hvo huv hl hlt he
  let M := (T-P) / Nat.gcd (T-P) (2*T)
  have h : (2*T)*(l+r % M) ≡ (2*T)*s [MOD T-P] :=
    Nat.ModEq.trans hs₀ hs.symm
  have hcancel := Nat.ModEq.cancel_left_div_gcd (Nat.sub_pos_of_lt hpt) h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hls
  rw [ht] at hcancel
  have ht' : r % M ≤ t := by
    have hmod : (r % M) % M = t % M := Nat.ModEq.add_left_cancel' _ hcancel
    rw [Nat.mod_mod] at hmod
    exact hmod.le.trans (Nat.mod_le _ _)
  have hle : l + r % M ≤ s := by omega
  exact hbad.not_ge ((Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ hle) _) _).trans hhi)

/-- An inverse hint with a fixed fuel budget. Failure to find a correct
residue can only make a check fail. -/
def hint (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, a, b, x, y =>
    if b = 0 then (if k % 2 = 0 then x else n-x) else
      hint n k b (a % b) y (x + a/b*y)

def clears (P T m : ℕ) : Bool :=
  3 % Nat.gcd P T != 0 ||
  let D := T-P
  let l := max (m+2) (T/D+1)
  let g := Nat.gcd D (2*T)
  let M := D/g
  let r := (T+3)/g * hint D 64 D (2*T % D) 0 1 + M - (l % M)
  clearsWith D T l r

theorem clears_sound {P T m u v : ℕ} (hc : clears P T m = true)
    (hpt : P < T) (hu : 1 < u) (huo : Odd u) (hvo : Odd v)
    (huv : u < v) (hm : m+2 ≤ u) (hT : T < (T-P)*u)
    (he : P*u*v = T*(u-1)*(v-1)+3) : False := by
  have hd : Nat.gcd P T ∣ 3 := by
    have hdT := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right P T) (u-1)) (v-1)
    apply (Nat.dvd_add_right hdT).mp
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
  simp only [clears, Nat.mod_eq_zero_of_dvd hd, bne_self_eq_false, Bool.false_or] at hc
  exact clearsWith_sound hc hpt hu huo hvo huv
    (max_le hm (Nat.div_lt_of_lt_mul hT)) he

/-- Boolean checking on a half-open interval, by binary subdivision. -/
def allBetween (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (b ≤ a)
  | k+1, a, b =>
    if b ≤ a then true else
    if b = a+1 then f a else
      let mid := (a+b)/2
      allBetween f k a mid && allBetween f k mid b

theorem allBetween_sound {f : ℕ → Bool} {a b k i : ℕ} (hc : allBetween f k a b = true)
    (ha : a ≤ i) (hb : i < b) : f i = true := by
  induction k generalizing a b with
  | zero => simp [allBetween] at hc; omega
  | succ k ih =>
    rw [allBetween, ite_eq_right (by omega)] at hc
    split at hc
    · rwa [show i=a by omega]
    · rw [Bool.and_eq_true] at hc
      rcases lt_or_ge i ((a+b)/2) with hi|hi
      · exact ih hc.1 ha hi
      · exact ih hc.2 hi hb

def stepCheck (P T m n : ℕ) (f : ℕ → Bool) : Bool :=
  let lo := max (m+1) (T/(T-P)+1)
  let hi := (n*T-1)/(T-P)
  allBetween (fun k =>
    let x := 2*k+1
    !(gcdSmall 8 x) || 3 % Nat.gcd P (x-1) != 0 || f x) 20 (lo/2) ((hi+1)/2)

def Tail (P T m n : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· < ·) ∧ (∀ p ∈ l, p.Prime ∧ Odd p ∧ m < p) ∧
    l.length=n ∧ P*l.prod=T*mProd l+3

theorem step_bounds {P T m n x : ℕ} {l : List ℕ} (hp : Odd P) (ht : Even T)
    (hpt : P < T) (hT : 2 ≤ T) (hm : 256 ≤ m) (hs : Tail P T m (n+2) (x::l)) :
    T < (T-P)*x ∧ (T-P)*x < (n+2)*T ∧ P*x < T*(x-1) ∧
    3 % Nat.gcd P (x-1) = 0 ∧ Tail (P*x) (T*(x-1)) x (n+1) l := by
  obtain ⟨hord,hsx,hlen,he⟩ := hs
  obtain ⟨hx,ho,hxm⟩ := hsx x List.mem_cons_self
  obtain ⟨hmin,hl⟩ := List.pairwise_cons.mp hord
  have hne : l ≠ [] := by intro hz; simp [hz] at hlen
  have hlo := lowerNext hp ht hT ho (by omega) hmin hne (by omega)
  have hhi := upperNext hpt (x := x) (qs := x::l)
    (by intro q hq; rcases List.mem_cons.mp hq with rfl|hq
        · exact le_rfl
        · exact (hmin _ hq).le) hx.pos (by omega)
  rw [hlen] at hhi
  rw [List.prod_cons,mProd_cons,← mul_assoc,← mul_assoc] at he
  refine ⟨hlo,hhi,?_,?_,hl,?_,by simpa using hlen,he⟩
  · rw [Nat.sub_mul] at hlo
    rw [Nat.mul_sub_one]
    omega
  · apply Nat.mod_eq_zero_of_dvd
    have hd := dvd_mul_of_dvd_right (Nat.gcd_dvd_right P (x-1)) T
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (mProd l))).mp
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) x) _
  · intro q hq
    obtain ⟨hq',ho',_⟩ := hsx q (List.mem_cons_of_mem _ hq)
    exact ⟨hq',ho',hmin q hq⟩

theorem stepCheck_sound {P T m n x : ℕ} {f : ℕ → Bool} {l : List ℕ}
    (hc : stepCheck P T m (n+2) f = true)
    (hp : Odd P) (ht : Even T) (hpt : P < T) (hT : 2 ≤ T)
    (hm : 256 ≤ m) (hs : Tail P T m (n+2) (x::l)) :
    f x = true ∧ Odd (P*x) ∧ Even (T*(x-1)) ∧ P*x < T*(x-1) ∧
    2 ≤ T*(x-1) ∧ 256 ≤ x ∧ Tail (P*x) (T*(x-1)) x (n+1) l := by
  obtain ⟨hl,hu,hpx,hg,hs'⟩ := step_bounds hp ht hpt hT hm hs
  obtain ⟨hx,ho,hxm⟩ := hs.2.1 x List.mem_cons_self
  refine ⟨?_,hp.mul ho,ht.mul_right _,hpx,
    hT.trans (Nat.le_mul_of_pos_right _ (by omega)),by omega,hs'⟩
  have hlo : T/(T-P) < x := Nat.div_lt_of_lt_mul hl
  have hhi : x ≤ ((n+2)*T-1)/(T-P) := by
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpt)).mpr
    rw [mul_comm]
    omega
  obtain ⟨k,hk⟩ := ho
  have hpc := gcdSmall_of_prime (k := 8) hx (by norm_num; omega)
  unfold stepCheck at hc
  dsimp only at hc
  have hsweep := allBetween_sound (i := k) hc (by omega) (by omega)
  rw [← hk] at hsweep
  simpa only [hpc,hg,bne_self_eq_false,Bool.not_true,Bool.false_or] using hsweep

def band (P T m : ℕ) : Bool :=
  stepCheck P T m 4 fun x =>
    stepCheck (P*x) (T*(x-1)) x 3 fun y =>
      clears (P*x*y) (T*(x-1)*(y-1)) y

theorem band_sound {P T m : ℕ} {l : List ℕ} (hc : band P T m = true)
    (hp : Odd P) (ht : Even T) (hpt : P < T) (hT : 2 ≤ T)
    (hm : 256 ≤ m) (hs : Tail P T m 4 l) : False := by
  obtain ⟨x,y,u,v,rfl⟩ : ∃ x y u v, l = [x,y,u,v] := by
    match l with
    | [x,y,u,v] => exact ⟨x,y,u,v,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [Tail] at hs
  obtain ⟨hc₁,hp₁,ht₁,hpt₁,hT₁,hm₁,hs₁⟩ :=
    stepCheck_sound (n:=2) hc hp ht hpt hT hm hs
  obtain ⟨hc₂,hp₂,ht₂,hpt₂,hT₂,hm₂,hs₂⟩ :=
    stepCheck_sound (n:=1) hc₁ hp₁ ht₁ hpt₁ hT₁ hm₁ hs₁
  obtain ⟨hlo,_,_,_,_⟩ := step_bounds (n:=0) hp₂ ht₂ hpt₂ hT₂ hm₂ hs₂
  obtain ⟨hu,huo,hyu⟩ := hs₂.2.1 u List.mem_cons_self
  obtain ⟨_,hvo,_⟩ := hs₂.2.1 v (by simp)
  have huv := (List.pairwise_cons.mp hs₂.1).1 v List.mem_cons_self
  have hyo := (hs₁.2.1 y List.mem_cons_self).2.1
  have he := hs₂.2.2.2
  simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
  rw [← mul_assoc,← mul_assoc] at he
  apply clears_sound hc₂ hpt₂ hu.one_lt huo hvo huv _ hlo he
  rw [Nat.odd_iff] at hyo huo
  omega

/-- This case only needs the bound at (17,313). -/
def supported : List (ℕ × ℕ) := [(17,313)]

def cutoff (c d : ℕ) : ℕ :=
  let p := 15*c*d
  let t := 16*(c-1)*(d-1)
  max (3*t/(t-p)) ((4*t-1)/(t-p)-600)

def cert (c d : ℕ) : Bool :=
  let p := 15*c*d
  let t := 16*(c-1)*(d-1)
  let m := cutoff c d
  decide (Odd p ∧ Even t ∧ p < t ∧ 2 ≤ t ∧ 256 ≤ m) && band p t m

set_option maxHeartbeats 3500000 in
private theorem checked313 : cert 17 313 = true := by decide +kernel

theorem checked {c d : ℕ} (h : (c,d) ∈ supported) : cert c d = true := by
  simp only [supported, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact checked313

theorem fifth_le {c d x y u v : ℕ} (hcd : (c,d) ∈ supported)
    (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : 3*5*c*d*x*y*u*v =
      2*(3-1)*(5-1)*(c-1)*(d-1)*(x-1)*(y-1)*(u-1)*(v-1)+3) :
    x ≤ cutoff c d := by
  have hc := checked hcd
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hp₀,ht,hpt,ht₂,hm⟩,hc⟩ := hc
  by_contra! hx
  apply band_sound (l:=[x,y,u,v]) hc hp₀ ht hpt ht₂ hm
  refine ⟨?_,?_,rfl,?_⟩
  · simp [List.pairwise_cons]
    omega
  · intro p h
    have hpr := hp p h
    have hm' : cutoff c d < p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),hm'⟩
  · simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl,
      ← mul_assoc]
    exact he

end Z12Pair

end Conjectures.OddPerfect.ZelinskyZ12First313
