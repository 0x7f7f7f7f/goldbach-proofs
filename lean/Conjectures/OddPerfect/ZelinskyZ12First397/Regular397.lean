import Conjectures.OddPerfect.ZelinskyZ12First397.High397A
import Conjectures.OddPerfect.ZelinskyZ12First397.High397B
import Conjectures.OddPerfect.ZelinskyZ12First397.High397C
import Conjectures.OddPerfect.ZelinskyZ12First397.Win397B
import Conjectures.OddPerfect.ZelinskyZ12First397.Low397A

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/-! Remaining ordinary fifth-prime branches of the 3,5,17,397 support. -/
namespace Z12Reg397

open Z12Pair Zed08

/-- Replacing a lower bound is justified by the actual first entry of the
strictly increasing tail. -/
private theorem changeLower {P T m m' k x : ℕ} {l : List ℕ}
    (ht : Tail P T m k (x::l)) (h : m' < x) : Tail P T m' k (x::l) := by
  refine ⟨ht.1,?_,ht.2.2⟩
  intro q hq
  obtain ⟨hp,ho,_⟩ := ht.2.1 q hq
  refine ⟨hp,ho,?_⟩
  rcases List.mem_cons.mp hq with he|he
  · exact he.symm ▸ h
  · exact h.trans ((List.pairwise_cons.mp ht.1).1 q he)

private theorem readBand {a b x y u v : ℕ} {f : ℕ → Bool}
    (hc : stepCheck 101235 101376 a 4 (fun i => b < i || f i) = true)
    (ha : 256 ≤ a) (h₁ : a < x) (h₂ : x ≤ b)
    (ht : Tail 101235 101376 397 4 [x,y,u,v]) : f x = true := by
  have h := (stepCheck_sound (n := 2) hc (by decide) (by decide) (by decide)
    (by decide) ha (changeLower ht h₁)).1
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

private theorem readlow {x y u v : ℕ} (h₁ : 719 < x) (h₂ : x ≤ 1399)
    (ht : Tail 101235 101376 397 4 [x,y,u,v]) : low x = true := by
  by_cases h : 1109 < x
  · exact readBand (f := low) (a := 1109) (b := 1399) low1399 (by decide) (by omega) (by omega) ht
  by_cases h : 1087 < x
  · exact readBand (f := low) (a := 1087) (b := 1109) low1109 (by decide) (by omega) (by omega) ht
  by_cases h : 1039 < x
  · exact readBand (f := low) (a := 1039) (b := 1087) low1087 (by decide) (by omega) (by omega) ht
  by_cases h : 1009 < x
  · exact readBand (f := low) (a := 1009) (b := 1039) low1039 (by decide) (by omega) (by omega) ht
  by_cases h : 859 < x
  · exact readBand (f := low) (a := 859) (b := 1009) low1009 (by decide) (by omega) (by omega) ht
  by_cases h : 757 < x
  · exact readBand (f := low) (a := 757) (b := 859) low859 (by decide) (by omega) (by omega) ht
  by_cases h : 739 < x
  · exact readBand (f := low) (a := 739) (b := 757) low757 (by decide) (by omega) (by omega) ht
  by_cases h : 733 < x
  · exact readBand (f := low) (a := 733) (b := 739) low739 (by decide) (by omega) (by omega) ht
  by_cases h : 727 < x
  · exact readBand (f := low) (a := 727) (b := 733) low733 (by decide) (by omega) (by omega) ht
  exact readBand (f := low) (a := 719) (b := 727) low727 (by decide) (by omega) (by omega) ht

private theorem readhigh {x y u v : ℕ} (h₁ : 727 < x) (h₂ : x ≤ 1399)
    (ht : Tail 101235 101376 397 4 [x,y,u,v]) : high x = true := by
  by_cases h : 1109 < x
  · exact readBand (f := high) (a := 1109) (b := 1399) high1399 (by decide) (by omega) (by omega) ht
  by_cases h : 967 < x
  · exact readBand (f := high) (a := 967) (b := 1109) high1109 (by decide) (by omega) (by omega) ht
  by_cases h : 859 < x
  · exact readBand (f := high) (a := 859) (b := 967) high967 (by decide) (by omega) (by omega) ht
  by_cases h : 823 < x
  · exact readBand (f := high) (a := 823) (b := 859) high859 (by decide) (by omega) (by omega) ht
  by_cases h : 787 < x
  · exact readBand (f := high) (a := 787) (b := 823) high823 (by decide) (by omega) (by omega) ht
  by_cases h : 769 < x
  · exact readBand (f := high) (a := 769) (b := 787) high787 (by decide) (by omega) (by omega) ht
  by_cases h : 757 < x
  · exact readBand (f := high) (a := 757) (b := 769) high769 (by decide) (by omega) (by omega) ht
  by_cases h : 743 < x
  · exact readBand (f := high) (a := 743) (b := 757) high757 (by decide) (by omega) (by omega) ht
  by_cases h : 739 < x
  · exact readBand (f := high) (a := 739) (b := 743) high743 (by decide) (by omega) (by omega) ht
  by_cases h : 733 < x
  · exact readBand (f := high) (a := 733) (b := 739) high739 (by decide) (by omega) (by omega) ht
  exact readBand (f := high) (a := 727) (b := 733) high733 (by decide) (by omega) (by omega) ht

private theorem readEnd {a b y : ℕ} (hc : endBand a b = true)
    (h₁ : a < y) (h₂ : y ≤ b) (ho : Odd y)
    (hp : gcdSmall 9 y = true) (hg : 3 % Nat.gcd (101235*727) (y-1) = 0) :
    stronger (101235*727*y) (101376*(727-1)*(y-1)) y = true := by
  obtain ⟨k,hk⟩ := ho
  have h := allBetween_sound (i := k) hc (by omega) (by omega)
  rw [← hk] at h
  simpa only [hp,hg,Bool.not_true,bne_self_eq_false,Bool.false_or] using h

private theorem read727 {y : ℕ} (h₁ : 71429 < y) (h₂ : y ≤ 195222)
    (ho : Odd y) (hp : gcdSmall 9 y = true) (hg : 3 % Nat.gcd (101235*727) (y-1) = 0) :
    stronger (101235*727*y) (101376*(727-1)*(y-1)) y = true := by
  by_cases h : y ≤ 73907
  · exact readEnd endBandAt73907 (by omega) (by omega) ho hp hg
  by_cases h : y ≤ 77933
  · exact readEnd endBandAt77933 (by omega) (by omega) ho hp hg
  by_cases h : y ≤ 85147
  · exact readEnd endBandAt85147 (by omega) (by omega) ho hp hg
  by_cases h : y ≤ 98459
  · exact readEnd endBandAt98459 (by omega) (by omega) ho hp hg
  by_cases h : y ≤ 122533
  · exact readEnd endBandAt122533 (by omega) (by omega) ho hp hg
  exact readEnd endBandAt195222 (by omega) (by omega) ho hp hg

private theorem readCut {x : ℕ} (hx : 719 < x) (hx' : x ≤ 1399) : 256 ≤ cut x := by
  have h : allBetween (fun t => decide (256 ≤ cut t)) 16 720 1400 = true := by decide +kernel
  exact of_decide_eq_true (allBetween_sound (i := x) h (by omega) (by omega))

private theorem readLowY {x y : ℕ}
    (hc : low x = true) (hx : x < y) (hy : y ≤ cut x)
    (hlo : 101376*(x-1) < (101376*(x-1)-101235*x)*y)
    (ho : Odd y) (hp : gcdSmall 9 y = true) (hg : 3 % Nat.gcd (101235*x) (y-1) = 0) :
    Z12Divisor.skip (33745*x*y) (33792*(x-1)*(y-1)) 1 y (witness x y) = true := by
  have hmin : 101376*(x-1)/(101376*(x-1)-101235*x) < y := Nat.div_lt_of_lt_mul hlo
  obtain ⟨k,hk⟩ := ho
  unfold low at hc
  dsimp only at hc
  have h := allBetween_sound (i := k) hc (by omega) (by omega)
  rw [← hk] at h
  simpa only [hp,hg,Bool.not_true,bne_self_eq_false,Bool.false_or] using h

private theorem noLow {x y u v : ℕ}
    (hc : Z12Divisor.skip (33745*x*y) (33792*(x-1)*(y-1)) 1 y (witness x y) = true)
    (hpt : 101235*x*y < 101376*(x-1)*(y-1))
    (hu : u.Prime) (hv : v.Prime) (hyu : y < u) (huv : u < v)
    (hlo : 101376*(x-1)*(y-1) < (101376*(x-1)*(y-1)-101235*x*y)*u)
    (he : 101235*x*y*u*v = 101376*(x-1)*(y-1)*(u-1)*(v-1)+3) : False := by
  have hp₃ : 101235*x*y = 3*(33745*x*y) := by ring
  have ht₃ : 101376*(x-1)*(y-1) = 3*(33792*(x-1)*(y-1)) := by ring
  rw [hp₃,ht₃] at hpt
  rw [hp₃,ht₃,← Nat.mul_sub,mul_assoc 3] at hlo
  apply Z12Divisor.skip_sound hc (by omega) hu hv huv hyu (by omega)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  calc
    _ = 101235*x*y*u*v := by ring
    _ = 101376*(x-1)*(y-1)*(u-1)*(v-1)+3 := he
    _ = _ := by ring

/-- For the 17,397 initial support, the entire interval from 720 to 1399 is
incompatible with the gap-three equation on an ordered prime tail. -/
theorem excludeTail {x y u v : ℕ} (hx : 719 < x) (hx' : x ≤ 1399)
    (ht : Tail 101235 101376 397 4 [x,y,u,v]) : False := by
  obtain ⟨_,_,hpt₁,_,ht₁⟩ := step_bounds (n := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) ht
  obtain ⟨hpₓ,hox,_⟩ := ht.2.1 x List.mem_cons_self
  have hp₁ : Odd (101235*x) := (show Odd 101235 by decide).mul hox
  have he₁ : Even (101376*(x-1)) := (show Even 101376 by decide).mul_right _
  have hT₁ : 2 ≤ 101376*(x-1) := by omega
  obtain ⟨hlo,hhi,hpt₂,hg,ht₂⟩ := step_bounds (n := 1) hp₁ he₁ hpt₁ hT₁
    (by omega) ht₁
  obtain ⟨hpy,hoy,hxy⟩ := ht₁.2.1 y List.mem_cons_self
  have hsmall := gcdSmall_of_prime (k := 9) hpy (by norm_num; omega)
  obtain ⟨hulo,huhi,_,_,_⟩ := step_bounds (n := 0) (hp₁.mul hoy)
    (he₁.mul_right _) hpt₂ (hT₁.trans (Nat.le_mul_of_pos_right _ (by omega)))
    (by omega) ht₂
  obtain ⟨hpu,hou,hyu⟩ := ht₂.2.1 u List.mem_cons_self
  obtain ⟨hpv,hov,_⟩ := ht₂.2.1 v (by simp)
  have huv := (List.pairwise_cons.mp ht₂.1).1 v List.mem_cons_self
  have he := ht₂.2.2.2
  simp only [List.prod_cons,List.prod_nil,mProd_cons,mul_one,show mProd [] = 1 by rfl] at he
  rw [← mul_assoc,← mul_assoc] at he
  rcases le_or_gt y (cut x) with hy|hy
  · have hc := readLowY (readlow hx hx' ht) hxy hy hlo hoy hsmall hg
    exact noLow hc hpt₂ hpu hpv hyu huv hulo he
  have hstrong : stronger (101235*x*y) (101376*(x-1)*(y-1)) y = true := by
    by_cases hx₀ : 727 < x
    · have h := (stepCheck_sound (n := 1) (readhigh hx₀ hx' ht)
        hp₁ he₁ hpt₁ hT₁ (readCut hx hx') (changeLower ht₁ hy)).1
      simpa only [hsmall,Bool.not_true,Bool.and_false,Bool.false_or] using h
    · have hx₇ : x = 727 := by
        have hcheck : ∀ i ∈ Finset.Icc 720 727, Nat.Prime i → i = 727 := by decide +kernel
        exact hcheck x (Finset.mem_Icc.mpr (by omega)) hpₓ
      subst x
      have hcut : cut 727 = 71429 := by decide +kernel
      rw [hcut] at hy
      norm_num at hhi
      exact read727 hy (by omega) hoy hsmall hg
  apply stronger_sound hstrong hpt₂ hpu.one_lt hou hov huv _ hulo huhi he
  rw [Nat.odd_iff] at hou hoy
  omega

end Z12Reg397

end Conjectures.OddPerfect.ZelinskyZ12First397
