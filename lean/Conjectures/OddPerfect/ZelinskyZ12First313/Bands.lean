import Conjectures.OddPerfect.ZelinskyZ12First313.TailCheck
import Conjectures.OddPerfect.ZelinskyZ12First313.Divisor

namespace Conjectures.OddPerfect.ZelinskyZ12First313

/-! Joint sixth-prime checker. The low band checks divisor certificates
against the unscaled pair equation. The high band uses the existing
direct and half-sum test. The fifth and sixth prime ranges can be split
independently without trusting the code that chooses the splits. -/

namespace Z12Bands
open Z12Pair Zed08

def point (P T : ℕ) (cut : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (x y : ℕ) : Bool :=
  !(gcdSmall 9 y) || 3 % Nat.gcd (P*x) (y-1) != 0 ||
    if y ≤ cut x then Z12Divisor.skip (P*x*y) (T*(x-1)*(y-1)) 3 y (w x y)
    else stronger (P*x*y) (T*(x-1)*(y-1)) y

/-- Both ranges are open on the left and closed on the right.
A zero sixth-prime upper endpoint imposes no additional bound. -/
def check (P T : ℕ) (cut : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (a b c d : ℕ) : Bool :=
  stepCheck P T a 4 fun x =>
    b < x ||
    let p := P*x
    let t := T*(x-1)
    let l := max (max (x+1) (t/(t-p)+1)) (c+1)
    let h := (3*t-1)/(t-p)
    let r := if d = 0 then h else min h d
    allBetween (fun k => point P T cut w x (2*k+1)) 24 (l/2) ((r+1)/2)

def Clear (P T a b c d : ℕ) : Prop :=
  ∀ x y u v : ℕ, a < x → x ≤ b → c < y → (d = 0 ∨ y ≤ d) →
    Tail P T 256 4 [x,y,u,v] → False

theorem Clear.join_x {P T a b c d m : ℕ}
    (hl : Clear P T a m c d) (hr : Clear P T m b c d) : Clear P T a b c d := by
  intro x y u v hxa hxb hyc hyd hs
  rcases le_or_gt x m with h|h
  · exact hl x y u v hxa h hyc hyd hs
  · exact hr x y u v h hxb hyc hyd hs

theorem Clear.join_y {P T a b c d m : ℕ}
    (hl : Clear P T a b c m) (hr : Clear P T a b m d) : Clear P T a b c d := by
  intro x y u v hxa hxb hyc hyd hs
  rcases le_or_gt y m with h|h
  · exact hl x y u v hxa hxb hyc (.inr h) hs
  · exact hr x y u v hxa hxb h hyd hs

theorem sound {P T a b c d : ℕ} {cut : ℕ → ℕ} {w : ℕ → ℕ → ℕ}
    (hp : Odd P) (ht : Even T) (hpt : P < T) (hT : 2 ≤ T)
    (ha : 512 ≤ a) (hc : check P T cut w a b c d = true) :
    Clear P T a b c d := by
  intro x y u v hxa hxb hyc hyd hs
  have hs' : Tail P T a 4 [x,y,u,v] := by
    refine ⟨hs.1,?_,hs.2.2⟩
    intro p h
    obtain ⟨hpr,ho,_⟩ := hs.2.1 p h
    refine ⟨hpr,ho,?_⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact hxa
    · exact hxa.trans ((List.pairwise_cons.mp hs.1).1 p h)
  unfold check at hc
  obtain ⟨hc₁,hp₁,ht₁,hpt₁,hT₁,hm₁,hs₁⟩ :=
    stepCheck_sound (n:=2) hc hp ht hpt hT (by omega) hs'
  obtain ⟨hl,hr,hpt₂,hg,hs₂⟩ := step_bounds (n:=1) hp₁ ht₁ hpt₁ hT₁ hm₁ hs₁
  obtain ⟨hy,hyo,hxy⟩ := hs₁.2.1 y List.mem_cons_self
  have hlo : T*(x-1)/(T*(x-1)-P*x) < y := Nat.div_lt_of_lt_mul hl
  have hhi : y ≤ (3*(T*(x-1))-1)/(T*(x-1)-P*x) := by
    rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpt₁),mul_comm y]
    omega
  have hp₂ := hp₁.mul hyo
  have ht₂ := ht₁.mul_right (y-1)
  have hT₂ := hT₁.trans (Nat.le_mul_of_pos_right (T*(x-1)) (show 0 < y-1 by omega))
  obtain ⟨huL,huH,_,_,_⟩ := step_bounds (n:=0) hp₂ ht₂ hpt₂ hT₂ (by omega) hs₂
  obtain ⟨hu,huo,hyu⟩ := hs₂.2.1 u List.mem_cons_self
  obtain ⟨hv,hvo,_⟩ := hs₂.2.1 v (by simp)
  have huv := (List.pairwise_cons.mp hs₂.1).1 v List.mem_cons_self
  have he := hs₂.2.2.2
  simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
  rw [← mul_assoc,← mul_assoc] at he
  obtain ⟨i,hi⟩ := hyo
  rw [Bool.or_eq_true,decide_eq_true_eq] at hc₁
  have hc₁' := hc₁.resolve_left (not_lt.mpr hxb)
  have hy' := allBetween_sound (i := i) hc₁' (by omega) (by split <;> omega)
  rw [← hi] at hy'
  have hpc := gcdSmall_of_prime (k := 9) hy (by norm_num; omega)
  simp only [point,hpc,hg,bne_self_eq_false,Bool.not_true,Bool.false_or] at hy'
  split at hy'
  · exact Z12Divisor.skip_sound hy' hpt₂ hu hv huv hyu huL he
  · apply stronger_sound hy' hpt₂ hu.one_lt huo hvo huv _ huL huH he
    rw [Nat.odd_iff] at huo
    omega

/-- Transfer to the ordered-prime equation, without assuming any
classification of the remaining fifth-prime choices. -/
theorem Clear.elim {P T a b x y u v : ℕ}
    (hc : Clear P T a b 0 0) (hxa : a < x) (hxb : x ≤ b) (hx : 256 < x)
    (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hp : ∀ p ∈ [x,y,u,v], Nat.Prime p)
    (he : P*x*y*u*v = T*(x-1)*(y-1)*(u-1)*(v-1)+3) : False := by
  apply hc x y u v hxa hxb (by omega) (.inl rfl)
  refine ⟨?_,?_,rfl,?_⟩
  · simp [List.pairwise_cons]
    omega
  · intro q hq
    have h := hp q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    exact ⟨h,h.odd_of_ne_two (by omega),by omega⟩
  · simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl,
      ← mul_assoc]
    exact he

end Z12Bands

end Conjectures.OddPerfect.ZelinskyZ12First313
