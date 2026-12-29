import Mathlib
import Conjectures.ArxivProblems.EvenBandBlockingSetTripleThresholdCapTradeoffBound
open Finset Nat
def RC (s: ℕ): ℕ:=min (Nat.sqrt (5*s^2/21)+5) (min (max 61 (Nat.sqrt (10*s^2/87)+5)) (min (max 71 (Nat.sqrt (10*s^2/99)+5)) (min (max 132 (Nat.sqrt (10*s^2/111)+5)) (min (max 248 (Nat.sqrt (10*s^2/123)+5)) (min (max 470 (Nat.sqrt (10*s^2/135)+5)) (min (max 893 (Nat.sqrt (10*s^2/147)+5)) (min (max 1707 (Nat.sqrt (10*s^2/159)+5)) (min (max 3273 (Nat.sqrt (10*s^2/171)+5)) (min (max 6298 (Nat.sqrt (10*s^2/183)+5)) (min (max 12149 (Nat.sqrt (10*s^2/195)+5)) (min (max 23495 (Nat.sqrt (10*s^2/207)+5)) (min (max 45532 (Nat.sqrt (10*s^2/219)+5)) (max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))))
def RC5 (s: ℕ): ℕ:=min (Nat.sqrt (4*s^2/21)+5) (min (max 61 (Nat.sqrt (8*s^2/87)+5)) (min (max 71 (Nat.sqrt (8*s^2/99)+5)) (min (max 132 (Nat.sqrt (8*s^2/111)+5)) (min (max 248 (Nat.sqrt (8*s^2/123)+5)) (min (max 470 (Nat.sqrt (8*s^2/135)+5)) (min (max 893 (Nat.sqrt (8*s^2/147)+5)) (min (max 1707 (Nat.sqrt (8*s^2/159)+5)) (min (max 3273 (Nat.sqrt (8*s^2/171)+5)) (min (max 6298 (Nat.sqrt (8*s^2/183)+5)) (min (max 12149 (Nat.sqrt (8*s^2/195)+5)) (min (max 23495 (Nat.sqrt (8*s^2/207)+5)) (min (max 45532 (Nat.sqrt (8*s^2/219)+5)) (max 181337 (Nat.sqrt (8*s^2/243)+5))))))))))))))
def SM (a s: ℕ): ℕ:=min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (min (max ((2*(a*s)+1)/65) 12149) (min (max ((2*(a*s)+1)/69) 23495) (min (max ((2*(a*s)+1)/73) 45532) (max ((2*(a*s)+1)/81) 181337)))))))))))))
def RT (s d: ℕ): ℕ:=min (min (10*s^2/(6*d)+4) (Nat.sqrt (10*s^2/42)+5)) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))))
def RT5 (s d: ℕ): ℕ:=min (min (10*s^2/(6*d)+4) (min (Nat.sqrt (10*s^2/42)+5) (min (2*(10*s^2)/(15*d)+7) (Nat.sqrt (2*(10*s^2)/105)+5)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))))
def TD (s d: ℕ): ℕ:=if 5∣d then RT s d else RT5 s d
def RP (B w w5 s: ℕ): ℕ:=(w-min w ((8*B+11)/(75*s)+1))*min (SM 5 s) (RC5 s)+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (SM 7 s) (RC5 s)+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (SM 10 s) (RC5 s)+min w ((8*B+11)/(150*s)+1)*(RC5 s)+w5*(RC s-RC5 s)
theorem RPEq: ∀ B w w5 s: ℕ,RP B w w5 s=(let c:=min (Nat.sqrt (4*s^2/21)+5) (min (max 61 (Nat.sqrt (8*s^2/87)+5)) (min (max 71 (Nat.sqrt (8*s^2/99)+5)) (min (max 132 (Nat.sqrt (8*s^2/111)+5)) (min (max 248 (Nat.sqrt (8*s^2/123)+5)) (min (max 470 (Nat.sqrt (8*s^2/135)+5)) (min (max 893 (Nat.sqrt (8*s^2/147)+5)) (min (max 1707 (Nat.sqrt (8*s^2/159)+5)) (min (max 3273 (Nat.sqrt (8*s^2/171)+5)) (min (max 6298 (Nat.sqrt (8*s^2/183)+5)) (min (max 12149 (Nat.sqrt (8*s^2/195)+5)) (min (max 23495 (Nat.sqrt (8*s^2/207)+5)) (min (max 45532 (Nat.sqrt (8*s^2/219)+5)) (max 181337 (Nat.sqrt (8*s^2/243)+5))))))))))))));let e:=min (Nat.sqrt (5*s^2/21)+5) (min (max 61 (Nat.sqrt (10*s^2/87)+5)) (min (max 71 (Nat.sqrt (10*s^2/99)+5)) (min (max 132 (Nat.sqrt (10*s^2/111)+5)) (min (max 248 (Nat.sqrt (10*s^2/123)+5)) (min (max 470 (Nat.sqrt (10*s^2/135)+5)) (min (max 893 (Nat.sqrt (10*s^2/147)+5)) (min (max 1707 (Nat.sqrt (10*s^2/159)+5)) (min (max 3273 (Nat.sqrt (10*s^2/171)+5)) (min (max 6298 (Nat.sqrt (10*s^2/183)+5)) (min (max 12149 (Nat.sqrt (10*s^2/195)+5)) (min (max 23495 (Nat.sqrt (10*s^2/207)+5)) (min (max 45532 (Nat.sqrt (10*s^2/219)+5)) (max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))));(w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (min (max ((2*(5*s)+1)/65) 12149) (min (max ((2*(5*s)+1)/69) 23495) (min (max ((2*(5*s)+1)/73) 45532) (max ((2*(5*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (min (max ((2*(7*s)+1)/65) 12149) (min (max ((2*(7*s)+1)/69) 23495) (min (max ((2*(7*s)+1)/73) 45532) (max ((2*(7*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (min (max ((2*(10*s)+1)/65) 12149) (min (max ((2*(10*s)+1)/69) 23495) (min (max ((2*(10*s)+1)/73) 45532) (max ((2*(10*s)+1)/81) 181337)))))))))))))) c+min w ((8*B+11)/(150*s)+1)*c+w5*(e-c)):=fun B w w5 s=>rfl

theorem RSpace: ∀ (L: Finset ℕ) (f: ℕ → ℕ) (Y d: ℕ),
    (∀ ℓ ∈ L,ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) →
    (∀ ℓ ∈ L,f ℓ = d → 2*d ∣ ℓ-1) → Odd d → ¬ 3 ∣ d →
    ((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ Y/(6*d)+4 := by
  intro L f Y d hmod hdvd hodd h3
  have hdpos: 0 < d := by
    rcases hodd with ⟨k,hk⟩; omega
  set S := (L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d) with hS
  set A := (Finset.range 12).filter (fun a=>(2*d*a+1) % 24 = 1 ∨ (2*d*a+1) % 24 = 11 ∨ (2*d*a+1) % 24 = 17 ∨ (2*d*a+1) % 24 = 19) with hA
  have hAcard: A.card ≤ 4 := by
    have h := Finset.card_le_card_of_injOn (fun a=>(2*d*a+1) % 24)
      (s := A) (t := ({1,11,17,19} : Finset ℕ)) (by
        intro a ha
        have ha2 := (Finset.mem_filter.mp ha).2
        show (2*d*a+1) % 24 ∈ ({1,11,17,19} : Finset ℕ)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ha2) (by
        intro a ha a' ha' heq
        have ha12: a < 12 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha'12: a' < 12 := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
        have hd2: d % 2 = 1 := by
          rcases hodd with ⟨k,hk⟩; omega
        have hd3m: d % 3 ≠ 0 := by
          intro h
          exact h3 (Nat.dvd_of_mod_eq_zero h)
        have hd12: d % 12 = 1 ∨ d % 12 = 5 ∨ d % 12 = 7 ∨ d % 12 = 11 := by omega
        have hcop: Nat.Coprime d 12 := by
          rcases hd12 with h|h|h|h <;>
            rw [show d = d % 12 + 12*(d/12) by omega, h,
              Nat.coprime_add_mul_left_left] <;> decide
        have heq2: (2*d*a+1) % 24 = (2*d*a'+1) % 24 := heq
        have hda: d*a = d*a' ∨ ∃ k: ℕ,d*a' = d*a + 12*k ∨ d*a = d*a' + 12*k := by
          rcases le_total a a' with hle|hle
          · have hle2: 2*d*a ≤ 2*d*a' := by
              have e1: 2*d*a = 2*(d*a) := by ring
              have e2: 2*d*a' = 2*(d*a') := by ring
              have := Nat.mul_le_mul_left d hle
              omega
            have heq3: (2*d*a) % 24 = (2*d*a') % 24 :=
              (by intro X Y h; omega : ∀ X Y: ℕ,(X+1) % 24 = (Y+1) % 24 → X % 24 = Y % 24) _ _ heq2
            obtain ⟨k,hk⟩: ∃ k: ℕ,2*d*a' = 2*d*a + 24*k :=
              (by intro X Y h1 h2; exact ⟨(Y-X)/24,by omega⟩ : ∀ X Y: ℕ,X ≤ Y → X % 24 = Y % 24 → ∃ k: ℕ,Y = X + 24*k) _ _ hle2 heq3
            have e1: 2*d*a = 2*(d*a) := by ring
            have e2: 2*d*a' = 2*(d*a') := by ring
            exact Or.inr ⟨k,Or.inl (by omega)⟩
          · have hle2: 2*d*a' ≤ 2*d*a := by
              have e1: 2*d*a = 2*(d*a) := by ring
              have e2: 2*d*a' = 2*(d*a') := by ring
              have := Nat.mul_le_mul_left d hle
              omega
            have heq3: (2*d*a) % 24 = (2*d*a') % 24 :=
              (by intro X Y h; omega : ∀ X Y: ℕ,(X+1) % 24 = (Y+1) % 24 → X % 24 = Y % 24) _ _ heq2
            obtain ⟨k,hk⟩: ∃ k: ℕ,2*d*a = 2*d*a' + 24*k :=
              (by intro X Y h1 h2; exact ⟨(Y-X)/24,by omega⟩ : ∀ X Y: ℕ,X ≤ Y → X % 24 = Y % 24 → ∃ k: ℕ,Y = X + 24*k) _ _ hle2 heq3.symm
            have e1: 2*d*a = 2*(d*a) := by ring
            have e2: 2*d*a' = 2*(d*a') := by ring
            exact Or.inr ⟨k,Or.inr (by omega)⟩
        have hz: (d:ZMod 12)*(a:ZMod 12) = (d:ZMod 12)*(a':ZMod 12) := by
          rcases hda with h|⟨k,h|h⟩
          · rw [← Nat.cast_mul, ← Nat.cast_mul, h]
          · have e: ((d*a':ℕ):ZMod 12) = ((d*a:ℕ):ZMod 12) := by
              rw [h]
              push_cast
              rw [show (12:ZMod 12) = 0 from ZMod.natCast_self 12]
              simp
            rw [Nat.cast_mul, Nat.cast_mul] at e
            exact e.symm
          · have e: ((d*a:ℕ):ZMod 12) = ((d*a':ℕ):ZMod 12) := by
              rw [h]
              push_cast
              rw [show (12:ZMod 12) = 0 from ZMod.natCast_self 12]
              simp
            rwa [Nat.cast_mul, Nat.cast_mul] at e
        have hdunit: IsUnit (d:ZMod 12) := (ZMod.isUnit_iff_coprime d 12).mpr hcop
        have haa: (a:ZMod 12) = (a':ZMod 12) := hdunit.mul_left_cancel hz
        have hmod12: a ≡ a' [MOD 12] := (ZMod.natCast_eq_natCast_iff a a' 12).mp haa
        exact Nat.ModEq.eq_of_lt_of_lt hmod12 ha12 ha'12)
    refine le_trans h (by norm_num)
  have hmap: ∀ ℓ ∈ S,(((ℓ-1)/(2*d))/12,((ℓ-1)/(2*d)) % 12) ∈ Finset.range (Y/(2*d)/12+1) ×ˢ A := by
    intro ℓ hℓ
    have hℓL: ℓ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1
    have hℓY: ℓ ≤ Y := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2
    have hℓf: f ℓ = d := (Finset.mem_filter.mp hℓ).2
    obtain ⟨k,hk⟩ := hdvd ℓ hℓL hℓf
    have hℓpos: 0 < ℓ := by
      have hm := hmod ℓ hℓL
      omega
    have hℓeq: ℓ = 2*d*k+1 := by omega
    have hkdiv: (ℓ-1)/(2*d) = k := by
      rw [hk]
      exact Nat.mul_div_cancel_left k (by omega)
    have hkY: k ≤ Y/(2*d) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*d)]
      have e: k*(2*d) = 2*d*k := by ring
      omega
    rw [Finset.mem_product]
    constructor
    · rw [Finset.mem_range, hkdiv]
      have hdiv12: k/12 ≤ Y/(2*d)/12 := Nat.div_le_div_right hkY
      omega
    · rw [hA, Finset.mem_filter, hkdiv]
      constructor
      · exact Finset.mem_range.mpr (Nat.mod_lt k (by norm_num))
      · have e: ℓ = (2*d*(k % 12)+1) + 24*(d*(k/12)) := by
          have hk2: k = 12*(k/12) + k % 12 := by omega
          nth_rewrite 1 [hℓeq, hk2]
          ring
        have hmodeq: (2*d*(k % 12)+1) % 24 = ℓ % 24 := by
          rw [e]
          exact (Nat.add_mul_mod_self_left (2*d*(k % 12)+1) 24 (d*(k/12))).symm
        rw [hmodeq]
        exact hmod ℓ hℓL
  have hinj: Set.InjOn (fun ℓ=>(((ℓ-1)/(2*d))/12,((ℓ-1)/(2*d)) % 12)) S := by
    intro ℓ hℓ ℓ' hℓ' heq
    have hℓL: ℓ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1
    have hℓf: f ℓ = d := (Finset.mem_filter.mp hℓ).2
    have hℓ'L: ℓ' ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ').1).1
    have hℓ'f: f ℓ' = d := (Finset.mem_filter.mp hℓ').2
    obtain ⟨k,hk⟩ := hdvd ℓ hℓL hℓf
    obtain ⟨k',hk'⟩ := hdvd ℓ' hℓ'L hℓ'f
    have hℓpos: 0 < ℓ := by have hm := hmod ℓ hℓL; omega
    have hℓ'pos: 0 < ℓ' := by have hm := hmod ℓ' hℓ'L; omega
    have hkdiv: (ℓ-1)/(2*d) = k := by
      rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    have hk'div: (ℓ'-1)/(2*d) = k' := by
      rw [hk']; exact Nat.mul_div_cancel_left k' (by omega)
    simp only [hkdiv, hk'div, Prod.mk.injEq] at heq
    obtain ⟨heq1,heq2⟩ := heq
    have hkk: k = k' := by omega
    subst hkk
    omega
  have hcard := Finset.card_le_card_of_injOn (fun ℓ=>(((ℓ-1)/(2*d))/12,((ℓ-1)/(2*d)) % 12)) hmap hinj
  rw [Finset.card_product, Finset.card_range] at hcard
  have hK: Y/(2*d)/12 = Y/(24*d) := by
    rw [Nat.div_div_eq_div_mul]
    congr 1
    ring
  have hle: 4*(Y/(24*d)) ≤ Y/(6*d) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 6*d)]
    calc 4*(Y/(24*d))*(6*d) = (Y/(24*d))*(24*d) := by ring
      _ ≤ Y := Nat.div_mul_le_self Y (24*d)
  calc S.card ≤ (Y/(2*d)/12+1)*A.card := hcard
    _ ≤ (Y/(24*d)+1)*4 := by
        rw [hK]
        exact Nat.mul_le_mul_left (Y/(24*d)+1) hAcard
    _ = 4*(Y/(24*d))+4 := by ring
    _ ≤ Y/(6*d)+4 := by omega

theorem RSlope: ∀ (Y d u: ℕ),u ≤ Y/(6*d)+4 → 7*u ≤ d+6 → u ≤ Nat.sqrt (Y/42)+5 := by
  intro Y d u hsp hsl
  by_cases hu: u ≤ 5
  · omega
  obtain ⟨n,hn⟩: ∃ n,u = 5+n := ⟨u-5,by omega⟩
  subst hn
  have hdpos: 0 < d := by omega
  have h1: (n+1)*(6*d) ≤ Y := by
    have h2: n+1 ≤ Y/(6*d) := by omega
    have h3 := Nat.div_mul_le_self Y (6*d)
    have h4: (n+1)*(6*d) ≤ (Y/(6*d))*(6*d) := Nat.mul_le_mul_right (6*d) h2
    omega
  have h5: (n+1)*(42*n+174) ≤ Y := by
    have h6: 42*n+174 ≤ 6*d := by omega
    exact le_trans (Nat.mul_le_mul_left (n+1) h6) h1
  have h7: 42*(n*n) ≤ Y := by nlinarith [h5]
  have h8: n*n ≤ Y/42 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 42)]
    nlinarith [h7]
  have h9: n ≤ Nat.sqrt (Y/42) := by
    rw [Nat.le_sqrt]
    exact h8
  omega

theorem RRung: ∀ (s d u q c: ℕ),1 ≤ q → u ≤ 10*s^2/(6*d)+4 →
    u ≤ max ((2*d+1)/q) c → u ≤ max c (Nat.sqrt (10*s^2/(3*q))+5) := by
  intro s d u q c hq hsp hr
  by_cases hc: u ≤ c
  · exact le_max_of_le_left hc
  have hqd: u ≤ (2*d+1)/q := by
    rcases le_max_iff.mp hr with h|h
    · exact h
    · omega
  by_cases hu: u ≤ 5
  · exact le_max_of_le_right (by omega)
  obtain ⟨n,hn⟩: ∃ n,u = 5+n := ⟨u-5,by omega⟩
  subst hn
  have hdpos: 0 < d := by
    by_contra h
    interval_cases d
    simp at hsp
    omega
  have h1: (n+1)*(6*d) ≤ 10*s^2 := by
    have h2: n+1 ≤ 10*s^2/(6*d) := by omega
    have h3 := Nat.div_mul_le_self (10*s^2) (6*d)
    have h4: (n+1)*(6*d) ≤ (10*s^2/(6*d))*(6*d) := Nat.mul_le_mul_right (6*d) h2
    omega
  have hqd2: (5+n)*q ≤ 2*d+1 := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hqd
    omega
  have h5: (n+1)*(3*q*n+15*q-3) ≤ 10*s^2 := by
    have h6: 3*q*n+15*q-3 ≤ 6*d := by
      have e1: (5+n)*q = 5*q+n*q := by ring
      have e2: 3*q*n = 3*(n*q) := by ring
      omega
    exact le_trans (Nat.mul_le_mul_left (n+1) h6) h1
  have h7: 3*q*(n*n) ≤ 10*s^2 := by
    have hqn: n ≤ q*n := Nat.le_mul_of_pos_left n (by omega)
    have hX: 3 ≤ 3*q*n+15*q := by omega
    have h5b: (n+1)*(3*q*n+15*q) ≤ 10*s^2+3*(n+1) := by
      have e: (n+1)*(3*q*n+15*q) = (n+1)*(3*q*n+15*q-3)+3*(n+1) := by
        rw [show 3*(n+1) = (n+1)*3 from by ring, ← Nat.mul_add]
        congr 1
        omega
      omega
    nlinarith [h5b,hqn,hq]
  have h8: n*n ≤ 10*s^2/(3*q) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 3*q)]
    nlinarith [h7]
  have h9: n ≤ Nat.sqrt (10*s^2/(3*q)) := by
    rw [Nat.le_sqrt]
    exact h8
  exact le_max_of_le_right (by omega)


theorem M5Count: ∀ (S: Finset ℕ) (K: ℕ) (A B: Finset ℕ),
    (∀ k ∈ S,1 ≤ k ∧ k ≤ K ∧ k % 60 ∈ A) → A.card ≤ 16 →
    (∀ a ∈ A,a % 12 ∈ B) → B.card ≤ 4 → S.card ≤ 4*K/15+7 := by
  intro S K A B hS hA hAB hB
  set q := K/60 with hq
  set r := K % 60 with hr
  have hK: K = 60*q+r := by omega
  have hr60: r < 60 := by omega
  have hsplit: S.card = (S.filter (fun k=>k ≤ 60*q)).card
      + (S.filter (fun k=>¬ k ≤ 60*q)).card :=
    (Finset.card_filter_add_card_filter_not (fun k=>k ≤ 60*q)).symm
  have h1: (S.filter (fun k=>k ≤ 60*q)).card ≤ 16*q := by
    have h := Finset.card_le_card_of_injOn (fun k=>((k-1)/60,k % 60))
      (s := S.filter (fun k=>k ≤ 60*q)) (t := Finset.range q ×ˢ A) (by
        intro k hk
        have hkS := (Finset.mem_filter.mp hk).1
        have hkq := (Finset.mem_filter.mp hk).2
        obtain ⟨hk1,hkK,hkA⟩ := hS k hkS
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega),hkA⟩) (by
        intro k hk k' hk' heq
        have hkS := (Finset.mem_filter.mp hk).1
        have hk'S := (Finset.mem_filter.mp hk').1
        obtain ⟨hk1,hkK,hkA⟩ := hS k hkS
        obtain ⟨hk'1,hk'K,hk'A⟩ := hS k' hk'S
        simp only [Prod.mk.injEq] at heq
        omega)
    rw [Finset.card_product,Finset.card_range] at h
    calc (S.filter (fun k=>k ≤ 60*q)).card ≤ q*A.card := h
      _ ≤ q*16 := Nat.mul_le_mul_left q hA
      _ = 16*q := by ring
  have h2: (S.filter (fun k=>¬ k ≤ 60*q)).card ≤ 4*r/15+7 := by
    have hA2: (A.filter (fun a=>1 ≤ a ∧ a ≤ r)).card ≤ 4*r/15+7 := by
      have hle1: (A.filter (fun a=>1 ≤ a ∧ a ≤ r)).card ≤ (r/12+1)*4 := by
        have h := Finset.card_le_card_of_injOn (fun a=>(a/12,a % 12))
          (s := A.filter (fun a=>1 ≤ a ∧ a ≤ r))
          (t := Finset.range (r/12+1) ×ˢ B) (by
            intro a ha
            have haA := (Finset.mem_filter.mp ha).1
            obtain ⟨ha1,har⟩ := (Finset.mem_filter.mp ha).2
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right har)),hAB a haA⟩) (by
            intro a ha a' ha' heq
            simp only [Prod.mk.injEq] at heq
            omega)
        rw [Finset.card_product,Finset.card_range] at h
        calc (A.filter (fun a=>1 ≤ a ∧ a ≤ r)).card ≤ (r/12+1)*B.card := h
          _ ≤ (r/12+1)*4 := Nat.mul_le_mul_left (r/12+1) hB
      have hle2: (A.filter (fun a=>1 ≤ a ∧ a ≤ r)).card ≤ 16 :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hA
      by_cases hr45: r ≤ 45 <;> omega
    have h := Finset.card_le_card_of_injOn (fun k=>k % 60)
      (s := S.filter (fun k=>¬ k ≤ 60*q))
      (t := A.filter (fun a=>1 ≤ a ∧ a ≤ r)) (by
        intro k hk
        have hkS := (Finset.mem_filter.mp hk).1
        have hkq := (Finset.mem_filter.mp hk).2
        obtain ⟨hk1,hkK,hkA⟩ := hS k hkS
        have hmod: k % 60 = k-60*q := by
          have e: k = (k-60*q)+60*q := by omega
          nth_rewrite 1 [e]
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        exact Finset.mem_filter.mpr ⟨hkA,by change 1 ≤ k % 60; rw [hmod]; omega,by change k % 60 ≤ r; rw [hmod]; omega⟩) (by
        intro k hk k' hk' heq
        have hkS := (Finset.mem_filter.mp hk).1
        have hk'S := (Finset.mem_filter.mp hk').1
        have hkq := (Finset.mem_filter.mp hk).2
        have hk'q := (Finset.mem_filter.mp hk').2
        obtain ⟨hk1,hkK,hkA⟩ := hS k hkS
        obtain ⟨hk'1,hk'K,hk'A⟩ := hS k' hk'S
        have hmod: k % 60 = k-60*q := by
          have e: k = (k-60*q)+60*q := by omega
          nth_rewrite 1 [e]
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        have hmod': k' % 60 = k'-60*q := by
          have e: k' = (k'-60*q)+60*q := by omega
          nth_rewrite 1 [e]
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        change k % 60 = k' % 60 at heq
        rw [hmod,hmod'] at heq
        omega)
    exact le_trans h hA2
  have hdiv: 4*K/15 = 16*q+4*r/15 := by omega
  omega

theorem M5Space: ∀ (L: Finset ℕ) (f: ℕ → ℕ) (Y d: ℕ),
    (∀ ℓ ∈ L,43 ≤ ℓ) →
    (∀ ℓ ∈ L,ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) →
    (∀ ℓ ∈ L,ℓ % 5 ≠ 0) →
    (∀ ℓ ∈ L,f ℓ = d → 2*d ∣ ℓ-1) → Odd d → ¬ 3 ∣ d → ¬ 5 ∣ d →
    ((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card
      ≤ 2*Y/(15*d)+7 := by
  intro L f Y d h43 hmod hmod5 hdvd hodd h3 h5
  have hdpos: 0 < d := by
    rcases hodd with ⟨k,hk⟩; omega
  set S := (L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d) with hS
  set A := (Finset.range 60).filter (fun a=>
    ((2*d*a+1) % 24 = 1 ∨ (2*d*a+1) % 24 = 11 ∨ (2*d*a+1) % 24 = 17
      ∨ (2*d*a+1) % 24 = 19) ∧ (2*d*a+1) % 5 ≠ 0) with hA
  set B := (Finset.range 12).filter (fun a=>
    (2*d*a+1) % 24 = 1 ∨ (2*d*a+1) % 24 = 11 ∨ (2*d*a+1) % 24 = 17
      ∨ (2*d*a+1) % 24 = 19) with hB
  set C := (Finset.range 5).filter (fun a=>(2*d*a+1) % 5 ≠ 0) with hC
  have hBcard: B.card ≤ 4 := by
    have h := Finset.card_le_card_of_injOn (fun a=>(2*d*a+1) % 24)
      (s := B) (t := ({1,11,17,19} : Finset ℕ)) (by
        intro a ha
        have ha2 := (Finset.mem_filter.mp ha).2
        show (2*d*a+1) % 24 ∈ ({1,11,17,19} : Finset ℕ)
        simp only [Finset.mem_insert,Finset.mem_singleton]
        exact ha2) (by
        intro a ha a' ha' heq
        have ha12: a < 12 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha'12: a' < 12 := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
        have hd2: d % 2 = 1 := by
          rcases hodd with ⟨k,hk⟩; omega
        have hd3m: d % 3 ≠ 0 := by
          intro h
          exact h3 (Nat.dvd_of_mod_eq_zero h)
        have hd12: d % 12 = 1 ∨ d % 12 = 5 ∨ d % 12 = 7 ∨ d % 12 = 11 := by omega
        have hcop: Nat.Coprime d 12 := by
          rcases hd12 with h|h|h|h <;>
            rw [show d = d % 12 + 12*(d/12) by omega,h,
              Nat.coprime_add_mul_left_left] <;> decide
        have heq2: (2*d*a+1) % 24 = (2*d*a'+1) % 24 := heq
        have hda: d*a = d*a' ∨ ∃ k: ℕ,d*a' = d*a + 12*k ∨ d*a = d*a' + 12*k := by
          rcases le_total a a' with hle|hle
          · have hle2: 2*d*a ≤ 2*d*a' := by
              have e1: 2*d*a = 2*(d*a) := by ring
              have e2: 2*d*a' = 2*(d*a') := by ring
              have := Nat.mul_le_mul_left d hle
              omega
            have heq3: (2*d*a) % 24 = (2*d*a') % 24 :=
              (by intro X Y h; omega : ∀ X Y: ℕ,(X+1) % 24 = (Y+1) % 24 → X % 24 = Y % 24) _ _ heq2
            obtain ⟨k,hk⟩: ∃ k: ℕ,2*d*a' = 2*d*a + 24*k :=
              (by intro X Y h1 h2; exact ⟨(Y-X)/24,by omega⟩ : ∀ X Y: ℕ,X ≤ Y → X % 24 = Y % 24 → ∃ k: ℕ,Y = X + 24*k) _ _ hle2 heq3
            have e1: 2*d*a = 2*(d*a) := by ring
            have e2: 2*d*a' = 2*(d*a') := by ring
            exact Or.inr ⟨k,Or.inl (by omega)⟩
          · have hle2: 2*d*a' ≤ 2*d*a := by
              have e1: 2*d*a = 2*(d*a) := by ring
              have e2: 2*d*a' = 2*(d*a') := by ring
              have := Nat.mul_le_mul_left d hle
              omega
            have heq3: (2*d*a) % 24 = (2*d*a') % 24 :=
              (by intro X Y h; omega : ∀ X Y: ℕ,(X+1) % 24 = (Y+1) % 24 → X % 24 = Y % 24) _ _ heq2
            obtain ⟨k,hk⟩: ∃ k: ℕ,2*d*a = 2*d*a' + 24*k :=
              (by intro X Y h1 h2; exact ⟨(Y-X)/24,by omega⟩ : ∀ X Y: ℕ,X ≤ Y → X % 24 = Y % 24 → ∃ k: ℕ,Y = X + 24*k) _ _ hle2 heq3.symm
            have e1: 2*d*a = 2*(d*a) := by ring
            have e2: 2*d*a' = 2*(d*a') := by ring
            exact Or.inr ⟨k,Or.inr (by omega)⟩
        have hz: (d:ZMod 12)*(a:ZMod 12) = (d:ZMod 12)*(a':ZMod 12) := by
          rcases hda with h|⟨k,h|h⟩
          · rw [← Nat.cast_mul,← Nat.cast_mul,h]
          · have e: ((d*a':ℕ):ZMod 12) = ((d*a:ℕ):ZMod 12) := by
              rw [h]
              push_cast
              rw [show (12:ZMod 12) = 0 from ZMod.natCast_self 12]
              simp
            rw [Nat.cast_mul,Nat.cast_mul] at e
            exact e.symm
          · have e: ((d*a:ℕ):ZMod 12) = ((d*a':ℕ):ZMod 12) := by
              rw [h]
              push_cast
              rw [show (12:ZMod 12) = 0 from ZMod.natCast_self 12]
              simp
            rwa [Nat.cast_mul,Nat.cast_mul] at e
        have hdunit: IsUnit (d:ZMod 12) := (ZMod.isUnit_iff_coprime d 12).mpr hcop
        have haa: (a:ZMod 12) = (a':ZMod 12) := hdunit.mul_left_cancel hz
        have hmod12: a ≡ a' [MOD 12] := (ZMod.natCast_eq_natCast_iff a a' 12).mp haa
        exact Nat.ModEq.eq_of_lt_of_lt hmod12 ha12 ha'12)
    refine le_trans h (by norm_num)
  have hCcard: C.card ≤ 4 := by
    have h := Finset.card_le_card_of_injOn (fun a=>(2*d*a+1) % 5)
      (s := C) (t := ({1,2,3,4} : Finset ℕ)) (by
        intro a ha
        have ha2 := (Finset.mem_filter.mp ha).2
        show (2*d*a+1) % 5 ∈ ({1,2,3,4} : Finset ℕ)
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega) (by
        intro a ha a' ha' heq
        have ha5: a < 5 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha'5: a' < 5 := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
        have hcop: Nat.Coprime d 5 :=
          Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5)
        have hz: ((2*d*a+1:ℕ):ZMod 5) = ((2*d*a'+1:ℕ):ZMod 5) :=
          (ZMod.natCast_eq_natCast_iff _ _ 5).mpr heq
        push_cast at hz
        have hunit: IsUnit ((2:ZMod 5)*(d:ZMod 5)) :=
          IsUnit.mul (by decide) ((ZMod.isUnit_iff_coprime d 5).mpr hcop)
        have hz2: (2:ZMod 5)*(d:ZMod 5)*(a:ZMod 5)
            = (2:ZMod 5)*(d:ZMod 5)*(a':ZMod 5) := by
          have e1: (2:ZMod 5)*(d:ZMod 5)*(a:ZMod 5)+1
              = (2:ZMod 5)*(d:ZMod 5)*(a':ZMod 5)+1 := by
            convert hz using 1 <;> ring
          exact add_right_cancel e1
        have haa: (a:ZMod 5) = (a':ZMod 5) := hunit.mul_left_cancel hz2
        have hmod5: a ≡ a' [MOD 5] := (ZMod.natCast_eq_natCast_iff a a' 5).mp haa
        exact Nat.ModEq.eq_of_lt_of_lt hmod5 ha5 ha'5)
    refine le_trans h (by norm_num)
  have hAB: ∀ a ∈ A,a % 12 ∈ B := by
    intro a ha
    have ha60: a < 60 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have ha24 := (Finset.mem_filter.mp ha).2.1
    have ha5 := (Finset.mem_filter.mp ha).2.2
    rw [hB,Finset.mem_filter]
    constructor
    · exact Finset.mem_range.mpr (Nat.mod_lt a (by norm_num))
    · have e: 2*d*a+1 = (2*d*(a % 12)+1) + 24*(d*(a/12)) := by
        have ha2: a = 12*(a/12) + a % 12 := by omega
        nth_rewrite 1 [ha2]
        ring
      have hmodeq: (2*d*(a % 12)+1) % 24 = (2*d*a+1) % 24 := by
        rw [e]
        exact (Nat.add_mul_mod_self_left (2*d*(a % 12)+1) 24 (d*(a/12))).symm
      rw [hmodeq]
      exact ha24
  have hAcard: A.card ≤ 16 := by
    have h := Finset.card_le_card_of_injOn (fun a=>(a % 12,a % 5))
      (s := A) (t := B ×ˢ C) (by
        intro a ha
        have ha60: a < 60 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha24 := (Finset.mem_filter.mp ha).2.1
        have ha5 := (Finset.mem_filter.mp ha).2.2
        refine Finset.mem_product.mpr ⟨hAB a ha,?_⟩
        rw [hC,Finset.mem_filter]
        constructor
        · exact Finset.mem_range.mpr (Nat.mod_lt a (by norm_num))
        · have e: 2*d*a+1 = (2*d*(a % 5)+1) + 5*(2*d*(a/5)) := by
            have ha2: a = 5*(a/5) + a % 5 := by omega
            nth_rewrite 1 [ha2]
            ring
          have hmodeq: (2*d*(a % 5)+1) % 5 = (2*d*a+1) % 5 := by
            rw [e]
            exact (Nat.add_mul_mod_self_left (2*d*(a % 5)+1) 5 (2*d*(a/5))).symm
          rw [hmodeq]
          exact ha5) (by
        intro a ha a' ha' heq
        have ha60: a < 60 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha'60: a' < 60 := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
        simp only [Prod.mk.injEq] at heq
        omega)
    rw [Finset.card_product] at h
    calc A.card ≤ B.card*C.card := h
      _ ≤ 4*4 := Nat.mul_le_mul hBcard hCcard
  set T := S.image (fun ℓ=>(ℓ-1)/(2*d)) with hT
  have hTcard: T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro ℓ hℓ ℓ' hℓ' heq
    have hℓL: ℓ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1
    have hℓf: f ℓ = d := (Finset.mem_filter.mp hℓ).2
    have hℓ'L: ℓ' ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ').1).1
    have hℓ'f: f ℓ' = d := (Finset.mem_filter.mp hℓ').2
    obtain ⟨k,hk⟩ := hdvd ℓ hℓL hℓf
    obtain ⟨k',hk'⟩ := hdvd ℓ' hℓ'L hℓ'f
    have hℓ43 := h43 ℓ hℓL
    have hℓ'43 := h43 ℓ' hℓ'L
    have hkdiv: (ℓ-1)/(2*d) = k := by
      rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    have hk'div: (ℓ'-1)/(2*d) = k' := by
      rw [hk']; exact Nat.mul_div_cancel_left k' (by omega)
    change (ℓ-1)/(2*d) = (ℓ'-1)/(2*d) at heq
    rw [hkdiv,hk'div] at heq
    have hℓeq: ℓ = 2*d*k+1 := by omega
    have hℓ'eq: ℓ' = 2*d*k'+1 := by omega
    rw [heq] at hℓeq
    omega
  have hTprop: ∀ k ∈ T,1 ≤ k ∧ k ≤ Y/(2*d) ∧ k % 60 ∈ A := by
    intro k hk
    obtain ⟨ℓ,hℓ,hkℓ⟩ := Finset.mem_image.mp hk
    have hℓL: ℓ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1
    have hℓY: ℓ ≤ Y := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2
    have hℓf: f ℓ = d := (Finset.mem_filter.mp hℓ).2
    obtain ⟨k0,hk0⟩ := hdvd ℓ hℓL hℓf
    have hℓ43 := h43 ℓ hℓL
    have hkdiv: (ℓ-1)/(2*d) = k0 := by
      rw [hk0]; exact Nat.mul_div_cancel_left k0 (by omega)
    have hkk: k = k0 := by
      change (ℓ-1)/(2*d) = k at hkℓ
      rw [← hkℓ,hkdiv]
    rw [hkk]
    have hℓeq: ℓ = 2*d*k0+1 := by omega
    have hk0pos: 1 ≤ k0 := by
      by_contra h
      interval_cases k0
      simp at hℓeq
      omega
    refine ⟨hk0pos,?_,?_⟩
    · rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*d)]
      have e: k0*(2*d) = 2*d*k0 := by ring
      omega
    · rw [hA,Finset.mem_filter]
      constructor
      · exact Finset.mem_range.mpr (Nat.mod_lt k0 (by norm_num))
      · have e: ℓ = (2*d*(k0 % 60)+1) + 24*(5*d*(k0/60)) := by
          have hk2: k0 = 60*(k0/60) + k0 % 60 := by omega
          nth_rewrite 1 [hℓeq,hk2]
          ring
        have hmodeq24: (2*d*(k0 % 60)+1) % 24 = ℓ % 24 := by
          rw [e]
          exact (Nat.add_mul_mod_self_left (2*d*(k0 % 60)+1) 24 (5*d*(k0/60))).symm
        have e5: ℓ = (2*d*(k0 % 60)+1) + 5*(24*d*(k0/60)) := by
          have hk2: k0 = 60*(k0/60) + k0 % 60 := by omega
          nth_rewrite 1 [hℓeq,hk2]
          ring
        have hmodeq5: (2*d*(k0 % 60)+1) % 5 = ℓ % 5 := by
          rw [e5]
          exact (Nat.add_mul_mod_self_left (2*d*(k0 % 60)+1) 5 (24*d*(k0/60))).symm
        exact ⟨by rw [hmodeq24]; exact hmod ℓ hℓL,
          by rw [hmodeq5]; exact hmod5 ℓ hℓL⟩
  have hcount := M5Count T (Y/(2*d)) A B hTprop hAcard hAB hBcard
  have hle: 4*(Y/(2*d))/15 ≤ 2*Y/(15*d) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 15*d)]
    have h1: (Y/(2*d))*(2*d) ≤ Y := Nat.div_mul_le_self Y (2*d)
    have h2: (4*(Y/(2*d))/15)*15 ≤ 4*(Y/(2*d)) :=
      Nat.div_mul_le_self (4*(Y/(2*d))) 15
    have e1: (4*(Y/(2*d))/15)*(15*d) = ((4*(Y/(2*d))/15)*15)*d := by ring
    have e2: (4*(Y/(2*d)))*d = 2*((Y/(2*d))*(2*d)) := by ring
    calc (4*(Y/(2*d))/15)*(15*d) = ((4*(Y/(2*d))/15)*15)*d := e1
      _ ≤ (4*(Y/(2*d)))*d := Nat.mul_le_mul_right d h2
      _ = 2*((Y/(2*d))*(2*d)) := e2
      _ ≤ 2*Y := Nat.mul_le_mul_left 2 h1
  omega

theorem M5Slope: ∀ (Y d u: ℕ),u ≤ Y/(6*d)+4 → u ≤ 2*Y/(15*d)+7 →
    7*u ≤ d+6 → u ≤ Nat.sqrt (2*Y/105)+5 := by
  intro Y d u hsp hsp5 hsl
  by_cases hu: u ≤ 5
  · omega
  obtain ⟨n,hn⟩: ∃ n,u = 5+n := ⟨u-5,by omega⟩
  subst hn
  have hdpos: 0 < d := by omega
  have h1: (n+1)*(6*d) ≤ Y := by
    have h2: n+1 ≤ Y/(6*d) := by omega
    have h3 := Nat.div_mul_le_self Y (6*d)
    have h4: (n+1)*(6*d) ≤ (Y/(6*d))*(6*d) := Nat.mul_le_mul_right (6*d) h2
    omega
  have hY1: (n+1)*(42*n+174) ≤ Y := by
    have h6: 42*n+174 ≤ 6*d := by omega
    exact le_trans (Nat.mul_le_mul_left (n+1) h6) h1
  have hkey: 105*(n*n) ≤ 2*Y := by
    by_cases hn4: 4 ≤ n
    · obtain ⟨m,rfl⟩: ∃ m,n = 4+m := ⟨n-4,by omega⟩
      have h2: (4+m-2)*(15*d) ≤ 2*Y := by
        have h3: 4+m-2 ≤ 2*Y/(15*d) := by omega
        have h4 := Nat.div_mul_le_self (2*Y) (15*d)
        have h5: (4+m-2)*(15*d) ≤ (2*Y/(15*d))*(15*d) :=
          Nat.mul_le_mul_right (15*d) h3
        omega
      have h6: (4+m-2)*(105*(4+m)+435) ≤ 2*Y := by
        have h7: 105*(4+m)+435 ≤ 15*d := by omega
        exact le_trans (Nat.mul_le_mul_left (4+m-2) h7) h2
      have e: 4+m-2 = m+2 := by omega
      rw [e] at h6
      nlinarith [h6]
    · have hn1: 1 ≤ n := by omega
      have hn3: n ≤ 3 := by omega
      interval_cases n <;> nlinarith [hY1]
  have h8: n*n ≤ 2*Y/105 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 105)]
    nlinarith [hkey]
  have h9: n ≤ Nat.sqrt (2*Y/105) := by
    rw [Nat.le_sqrt]
    exact h8
  omega

theorem M5Rung: ∀ (s d u q c: ℕ),1 ≤ q → 8 ≤ c →
    u ≤ 10*s^2/(6*d)+4 → u ≤ 2*(10*s^2)/(15*d)+7 →
    u ≤ max ((2*d+1)/q) c → u ≤ max c (Nat.sqrt (8*s^2/(3*q))+5) := by
  intro s d u q c hq hc hsp hsp5 hr
  by_cases hcu: u ≤ c
  · exact le_max_of_le_left hcu
  have hqd: u ≤ (2*d+1)/q := by
    rcases le_max_iff.mp hr with h|h
    · exact h
    · omega
  obtain ⟨n,hn⟩: ∃ n,u = 5+n := ⟨u-5,by omega⟩
  subst hn
  have hn4: 4 ≤ n := by omega
  obtain ⟨m,rfl⟩: ∃ m,n = 4+m := ⟨n-4,by omega⟩
  have hdpos: 0 < d := by
    by_contra h
    interval_cases d
    simp at hsp5
    omega
  have h2: (4+m-2)*(15*d) ≤ 2*10*s^2 := by
    have h3: 4+m-2 ≤ 2*(10*s^2)/(15*d) := by omega
    have h4 := Nat.div_mul_le_self (2*(10*s^2)) (15*d)
    have h5: (4+m-2)*(15*d) ≤ (2*(10*s^2)/(15*d))*(15*d) :=
      Nat.mul_le_mul_right (15*d) h3
    omega
  have hqd2: (5+(4+m))*q ≤ 2*d+1 := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hqd
    omega
  have hkey: 3*q*((4+m)*(4+m)) ≤ 8*s^2 := by
    have h6: (4+m-2)*(15*(q*((4+m)+5)-1)) ≤ 40*s^2 := by
      have h7: 15*(q*((4+m)+5)-1) ≤ 30*d := by
        have e: q*((4+m)+5) = (5+(4+m))*q := by ring
        omega
      have h8: (4+m-2)*(15*(q*((4+m)+5)-1)) ≤ (4+m-2)*(30*d) :=
        Nat.mul_le_mul_left (4+m-2) h7
      have e: (4+m-2)*(30*d) = 2*((4+m-2)*(15*d)) := by ring
      omega
    have hX: 1 ≤ q*((4+m)+5) := Nat.mul_pos hq (by omega)
    have hexp: (4+m-2)*(15*(q*((4+m)+5)-1))+15*(4+m-2)
        = 15*q*(4+m-2)*((4+m)+5) := by
      have e1: 15*(q*((4+m)+5)-1)+15 = 15*(q*((4+m)+5)) := by
        rw [Nat.mul_sub,Nat.mul_one]
        have h15: 15 ≤ 15*(q*((4+m)+5)) := Nat.mul_le_mul_left 15 hX
        omega
      calc (4+m-2)*(15*(q*((4+m)+5)-1))+15*(4+m-2)
          = (4+m-2)*(15*(q*((4+m)+5)-1)+15) := by ring
        _ = (4+m-2)*(15*(q*((4+m)+5))) := by rw [e1]
        _ = 15*q*(4+m-2)*((4+m)+5) := by ring
    have e: 4+m-2 = m+2 := by omega
    rw [e] at hexp
    nlinarith [h6,hexp,hq,Nat.mul_le_mul_right (3*m+2) hq]
  have h8: (4+m)*(4+m) ≤ 8*s^2/(3*q) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 3*q)]
    nlinarith [hkey]
  have h9: 4+m ≤ Nat.sqrt (8*s^2/(3*q)) := by
    rw [Nat.le_sqrt]
    exact h8
  exact le_max_of_le_right (by omega)

theorem RTC: ∀ s d u: ℕ,u ≤ 10*s^2/(6*d)+4 → u ≤ (d+6)/7 → u ≤ max ((2*d+1)/29) 61 → u ≤ max ((2*d+1)/33) 71 → u ≤ max ((2*d+1)/37) 132 → u ≤ max ((2*d+1)/41) 248 → u ≤ max ((2*d+1)/45) 470 → u ≤ max ((2*d+1)/49) 893 → u ≤ max ((2*d+1)/53) 1707 → u ≤ max ((2*d+1)/57) 3273 → u ≤ max ((2*d+1)/61) 6298 → u ≤ max ((2*d+1)/65) 12149 → u ≤ max ((2*d+1)/69) 23495 → u ≤ max ((2*d+1)/73) 45532 → u ≤ max ((2*d+1)/81) 181337 → u ≤ RC s:= by
  intro s d u hsp hsl h29 h33 h37 h41 h45 h49 h53 h57 h61 h65 h69 h73 h81
  show u ≤ (min (Nat.sqrt (5*s^2/21)+5) (min (max 61 (Nat.sqrt (10*s^2/87)+5)) (min (max 71 (Nat.sqrt (10*s^2/99)+5)) (min (max 132 (Nat.sqrt (10*s^2/111)+5)) (min (max 248 (Nat.sqrt (10*s^2/123)+5)) (min (max 470 (Nat.sqrt (10*s^2/135)+5)) (min (max 893 (Nat.sqrt (10*s^2/147)+5)) (min (max 1707 (Nat.sqrt (10*s^2/159)+5)) (min (max 3273 (Nat.sqrt (10*s^2/171)+5)) (min (max 6298 (Nat.sqrt (10*s^2/183)+5)) (min (max 12149 (Nat.sqrt (10*s^2/195)+5)) (min (max 23495 (Nat.sqrt (10*s^2/207)+5)) (min (max 45532 (Nat.sqrt (10*s^2/219)+5)) (max 181337 (Nat.sqrt (10*s^2/243)+5)))))))))))))))
  have hslope: u ≤ Nat.sqrt (5*s^2/21)+5 := by
    have h := RSlope (10*s^2) d u hsp (by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 7)).mp hsl
      omega)
    have e: 10*s^2/42 = 5*s^2/21 := by
      have hx: ∀ x: ℕ,(10*x)/42 = (5*x)/21 := by intro x; omega
      exact hx (s^2)
    rwa [e] at h
  exact le_min hslope (le_min (RRung s d u 29 61 (by norm_num) hsp h29) (le_min (RRung s d u 33 71 (by norm_num) hsp h33) (le_min (RRung s d u 37 132 (by norm_num) hsp h37) (le_min (RRung s d u 41 248 (by norm_num) hsp h41) (le_min (RRung s d u 45 470 (by norm_num) hsp h45) (le_min (RRung s d u 49 893 (by norm_num) hsp h49) (le_min (RRung s d u 53 1707 (by norm_num) hsp h53) (le_min (RRung s d u 57 3273 (by norm_num) hsp h57) (le_min (RRung s d u 61 6298 (by norm_num) hsp h61) (le_min (RRung s d u 65 12149 (by norm_num) hsp h65) (le_min (RRung s d u 69 23495 (by norm_num) hsp h69) (le_min (RRung s d u 73 45532 (by norm_num) hsp h73) ((RRung s d u 81 181337 (by norm_num) hsp h81))))))))))))))

theorem RTC5: ∀ s d u: ℕ,u ≤ 10*s^2/(6*d)+4 → u ≤ 2*(10*s^2)/(15*d)+7 → u ≤ (d+6)/7 → u ≤ max ((2*d+1)/29) 61 → u ≤ max ((2*d+1)/33) 71 → u ≤ max ((2*d+1)/37) 132 → u ≤ max ((2*d+1)/41) 248 → u ≤ max ((2*d+1)/45) 470 → u ≤ max ((2*d+1)/49) 893 → u ≤ max ((2*d+1)/53) 1707 → u ≤ max ((2*d+1)/57) 3273 → u ≤ max ((2*d+1)/61) 6298 → u ≤ max ((2*d+1)/65) 12149 → u ≤ max ((2*d+1)/69) 23495 → u ≤ max ((2*d+1)/73) 45532 → u ≤ max ((2*d+1)/81) 181337 → u ≤ RC5 s:= by
  intro s d u hsp hsp5 hsl h29 h33 h37 h41 h45 h49 h53 h57 h61 h65 h69 h73 h81
  show u ≤ (min (Nat.sqrt (4*s^2/21)+5) (min (max 61 (Nat.sqrt (8*s^2/87)+5)) (min (max 71 (Nat.sqrt (8*s^2/99)+5)) (min (max 132 (Nat.sqrt (8*s^2/111)+5)) (min (max 248 (Nat.sqrt (8*s^2/123)+5)) (min (max 470 (Nat.sqrt (8*s^2/135)+5)) (min (max 893 (Nat.sqrt (8*s^2/147)+5)) (min (max 1707 (Nat.sqrt (8*s^2/159)+5)) (min (max 3273 (Nat.sqrt (8*s^2/171)+5)) (min (max 6298 (Nat.sqrt (8*s^2/183)+5)) (min (max 12149 (Nat.sqrt (8*s^2/195)+5)) (min (max 23495 (Nat.sqrt (8*s^2/207)+5)) (min (max 45532 (Nat.sqrt (8*s^2/219)+5)) (max 181337 (Nat.sqrt (8*s^2/243)+5)))))))))))))))
  have hslope: u ≤ Nat.sqrt (4*s^2/21)+5 := by
    have h := M5Slope (10*s^2) d u hsp hsp5 (by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 7)).mp hsl
      omega)
    have e: 2*(10*s^2)/105 = 4*s^2/21 := by
      have hx: ∀ x: ℕ,(2*(10*x))/105 = (4*x)/21 := by intro x; omega
      exact hx (s^2)
    rwa [e] at h
  exact le_min hslope (le_min (M5Rung s d u 29 61 (by norm_num) (by norm_num) hsp hsp5 h29) (le_min (M5Rung s d u 33 71 (by norm_num) (by norm_num) hsp hsp5 h33) (le_min (M5Rung s d u 37 132 (by norm_num) (by norm_num) hsp hsp5 h37) (le_min (M5Rung s d u 41 248 (by norm_num) (by norm_num) hsp hsp5 h41) (le_min (M5Rung s d u 45 470 (by norm_num) (by norm_num) hsp hsp5 h45) (le_min (M5Rung s d u 49 893 (by norm_num) (by norm_num) hsp hsp5 h49) (le_min (M5Rung s d u 53 1707 (by norm_num) (by norm_num) hsp hsp5 h53) (le_min (M5Rung s d u 57 3273 (by norm_num) (by norm_num) hsp hsp5 h57) (le_min (M5Rung s d u 61 6298 (by norm_num) (by norm_num) hsp hsp5 h61) (le_min (M5Rung s d u 65 12149 (by norm_num) (by norm_num) hsp hsp5 h65) (le_min (M5Rung s d u 69 23495 (by norm_num) (by norm_num) hsp hsp5 h69) (le_min (M5Rung s d u 73 45532 (by norm_num) (by norm_num) hsp hsp5 h73) ((M5Rung s d u 81 181337 (by norm_num) (by norm_num) hsp hsp5 h81))))))))))))))

theorem RCap13: ∀ d m: ℕ,7*m ≤ d+6 → 15*m ≤ 2*d+17 → 8*m ≤ d+13 → (483 ≤ d → 29*m ≤ 2*d+1) → (1031 ≤ d → 33*m ≤ 2*d+1) → (2184 ≤ d → 37*m ≤ 2*d+1) → (4599 ≤ d → 41*m ≤ 2*d+1) → (9636 ≤ d → 45*m ≤ 2*d+1) → (20109 ≤ d → 49*m ≤ 2*d+1) → (41828 ≤ d → 53*m ≤ 2*d+1) → (86755 ≤ d → 57*m ≤ 2*d+1) → (179495 ≤ d → 61*m ≤ 2*d+1) → (370574 ≤ d → 65*m ≤ 2*d+1) → (763613 ≤ d → 69*m ≤ 2*d+1) → (1570869 ≤ d → 73*m ≤ 2*d+1) → (6618827 ≤ d → 81*m ≤ 2*d+1) → m ≤ min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))):= by
  intro d m h7 h15 h8 h29 h33 h37 h41 h45 h49 h53 h57 h61 h65 h69 h73 h81
  have hc61: d < 483 → m ≤ 61 := by intro h; omega
  have hc71: d < 1031 → m ≤ 71 := by
    intro h
    by_cases h2: d < 483
    · have := hc61 h2; omega
    · have := h29 (by omega); omega
  have hc132: d < 2184 → m ≤ 132 := by
    intro h
    by_cases h2: d < 1031
    · have := hc71 h2; omega
    · have := h33 (by omega); omega
  have hc248: d < 4599 → m ≤ 248 := by
    intro h
    by_cases h2: d < 2184
    · have := hc132 h2; omega
    · have := h37 (by omega); omega
  have hc470: d < 9636 → m ≤ 470 := by
    intro h
    by_cases h2: d < 4599
    · have := hc248 h2; omega
    · have := h41 (by omega); omega
  have hc893: d < 20109 → m ≤ 893 := by
    intro h
    by_cases h2: d < 9636
    · have := hc470 h2; omega
    · have := h45 (by omega); omega
  have hc1707: d < 41828 → m ≤ 1707 := by
    intro h
    by_cases h2: d < 20109
    · have := hc893 h2; omega
    · have := h49 (by omega); omega
  have hc3273: d < 86755 → m ≤ 3273 := by
    intro h
    by_cases h2: d < 41828
    · have := hc1707 h2; omega
    · have := h53 (by omega); omega
  have hc6298: d < 179495 → m ≤ 6298 := by
    intro h
    by_cases h2: d < 86755
    · have := hc3273 h2; omega
    · have := h57 (by omega); omega
  have hc12149: d < 370574 → m ≤ 12149 := by
    intro h
    by_cases h2: d < 179495
    · have := hc6298 h2; omega
    · have := h61 (by omega); omega
  have hc23495: d < 763613 → m ≤ 23495 := by
    intro h
    by_cases h2: d < 370574
    · have := hc12149 h2; omega
    · have := h65 (by omega); omega
  have hc45532: d < 1570869 → m ≤ 45532 := by
    intro h
    by_cases h2: d < 763613
    · have := hc23495 h2; omega
    · have := h69 (by omega); omega
  have hc181337: d < 6618827 → m ≤ 181337 := by
    intro h
    by_cases h2: d < 1570869
    · have := hc45532 h2; omega
    · have := h73 (by omega); omega
  have hr29: m ≤ max ((2*d+1)/29) 61 := by
    by_cases h2: d < 483
    · have := hc61 h2; omega
    · have := h29 (by omega); omega
  have hr33: m ≤ max ((2*d+1)/33) 71 := by
    by_cases h2: d < 1031
    · have := hc71 h2; omega
    · have := h33 (by omega); omega
  have hr37: m ≤ max ((2*d+1)/37) 132 := by
    by_cases h2: d < 2184
    · have := hc132 h2; omega
    · have := h37 (by omega); omega
  have hr41: m ≤ max ((2*d+1)/41) 248 := by
    by_cases h2: d < 4599
    · have := hc248 h2; omega
    · have := h41 (by omega); omega
  have hr45: m ≤ max ((2*d+1)/45) 470 := by
    by_cases h2: d < 9636
    · have := hc470 h2; omega
    · have := h45 (by omega); omega
  have hr49: m ≤ max ((2*d+1)/49) 893 := by
    by_cases h2: d < 20109
    · have := hc893 h2; omega
    · have := h49 (by omega); omega
  have hr53: m ≤ max ((2*d+1)/53) 1707 := by
    by_cases h2: d < 41828
    · have := hc1707 h2; omega
    · have := h53 (by omega); omega
  have hr57: m ≤ max ((2*d+1)/57) 3273 := by
    by_cases h2: d < 86755
    · have := hc3273 h2; omega
    · have := h57 (by omega); omega
  have hr61: m ≤ max ((2*d+1)/61) 6298 := by
    by_cases h2: d < 179495
    · have := hc6298 h2; omega
    · have := h61 (by omega); omega
  have hr65: m ≤ max ((2*d+1)/65) 12149 := by
    by_cases h2: d < 370574
    · have := hc12149 h2; omega
    · have := h65 (by omega); omega
  have hr69: m ≤ max ((2*d+1)/69) 23495 := by
    by_cases h2: d < 763613
    · have := hc23495 h2; omega
    · have := h69 (by omega); omega
  have hr73: m ≤ max ((2*d+1)/73) 45532 := by
    by_cases h2: d < 1570869
    · have := hc45532 h2; omega
    · have := h73 (by omega); omega
  have hr81: m ≤ max ((2*d+1)/81) 181337 := by
    by_cases h2: d < 6618827
    · have := hc181337 h2; omega
    · have := h81 (by omega); omega
  have hs7: m ≤ (d+6)/7 := by omega
  have hs15: m ≤ (2*d+17)/15 := by omega
  have hs8: m ≤ (d+13)/8 := by omega
  exact le_min hs7 (le_min hs15 (le_min hs8 (le_min hr29 (le_min hr33 (le_min hr37 (le_min hr41 (le_min hr45 (le_min hr49 (le_min hr53 (le_min hr57 (le_min hr61 (le_min hr65 (le_min hr69 (le_min hr73 (hr81)))))))))))))))

theorem RCSgen: ∀ (B: ℕ) (D: Finset ℕ) (w s: ℕ) (g: ℕ → ℕ) (C: ℕ),
    (∀ d: ℕ,g d ≤ C) → (∀ a d: ℕ,d ≤ a*s → g d ≤ min (SM a s) C) →
    D.card≤w→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1→
    (D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1→
    (D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1→0 < s→
    ∑ d ∈ D,g d≤
    (w-min w ((8*B+11)/(75*s)+1))*min (SM 5 s) C
    +(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (SM 7 s) C
    +(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (SM 10 s) C
    +min w ((8*B+11)/(150*s)+1)*C := by
  intro B D w s g C hgc hgs hwD hl5 hl7 hl10 hs
  have hsm: ∀ a b: ℕ,a≤b→SM a s≤SM b s:= by
    intro a b hab
    have hmul: a*s≤b*s:= Nat.mul_le_mul_right s hab
    show (min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (min (max ((2*(a*s)+1)/65) 12149) (min (max ((2*(a*s)+1)/69) 23495) (min (max ((2*(a*s)+1)/73) 45532) (max ((2*(a*s)+1)/81) 181337)))))))))))))) ≤ (min ((b*s+6)/7) (min (max ((2*(b*s)+1)/29) 61) (min (max ((2*(b*s)+1)/33) 71) (min (max ((2*(b*s)+1)/37) 132) (min (max ((2*(b*s)+1)/41) 248) (min (max ((2*(b*s)+1)/45) 470) (min (max ((2*(b*s)+1)/49) 893) (min (max ((2*(b*s)+1)/53) 1707) (min (max ((2*(b*s)+1)/57) 3273) (min (max ((2*(b*s)+1)/61) 6298) (min (max ((2*(b*s)+1)/65) 12149) (min (max ((2*(b*s)+1)/69) 23495) (min (max ((2*(b*s)+1)/73) 45532) (max ((2*(b*s)+1)/81) 181337))))))))))))))
    exact min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) ((by omega))))))))))))))
  have hs1: ∑ d ∈ D,g d=(∑ d ∈ D.filter (fun d=>d ≤ 5*s),g d)+(∑ d ∈ D.filter (fun d=>¬ d ≤ 5*s),g d):= (Finset.sum_filter_add_sum_filter_not D (fun d=>d ≤ 5*s) (fun d=>g d)).symm
  have hs2: ∑ d ∈ D.filter (fun d=>¬ d ≤ 5*s),g d=(∑ d ∈ (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s),g d)+(∑ d ∈ (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s),g d):= (Finset.sum_filter_add_sum_filter_not (D.filter (fun d=>¬ d ≤ 5*s)) (fun d=>d ≤ 7*s) (fun d=>g d)).symm
  have hs3: ∑ d ∈ (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s),g d=(∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s),g d)+(∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s),g d):= (Finset.sum_filter_add_sum_filter_not ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)) (fun d=>d ≤ 10*s) (fun d=>g d)).symm
  have hce: (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)=D.filter (fun d=>¬ d ≤ 7*s):= by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro d _
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by omega,h⟩
  have hde: ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)=D.filter (fun d=>¬ d ≤ 10*s):= by
    rw [hce,Finset.filter_filter]
    apply Finset.filter_congr
    intro d _
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by omega,h⟩
  have hA: ∑ d ∈ D.filter (fun d=>d ≤ 5*s),g d≤(D.filter (fun d=>d ≤ 5*s)).card*(min (SM 5 s) (C)):= by
    have h:=Finset.sum_le_card_nsmul (D.filter (fun d=>d ≤ 5*s)) (fun d=>g d) (min (SM 5 s) (C)) (fun d hd=>hgs 5 d (Finset.mem_filter.mp hd).2)
    rwa [smul_eq_mul] at h
  have hM1: ∑ d ∈ (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s),g d≤((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s)).card*(min (SM 7 s) (C)):= by
    have h:=Finset.sum_le_card_nsmul ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s)) (fun d=>g d) (min (SM 7 s) (C)) (fun d hd=>hgs 7 d (Finset.mem_filter.mp hd).2)
    rwa [smul_eq_mul] at h
  have hM2: ∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s),g d≤(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s)).card*(min (SM 10 s) (C)):= by
    have h:=Finset.sum_le_card_nsmul (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s)) (fun d=>g d) (min (SM 10 s) (C)) (fun d hd=>hgs 10 d (Finset.mem_filter.mp hd).2)
    rwa [smul_eq_mul] at h
  have hC: ∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s),g d≤(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card*(C):= by
    have h:=Finset.sum_le_card_nsmul (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)) (fun d=>g d) (C) (fun d _=>hgc d)
    rwa [smul_eq_mul] at h
  have hc1: (D.filter (fun d=>d ≤ 5*s)).card+(D.filter (fun d=>¬ d ≤ 5*s)).card=D.card:= Finset.card_filter_add_card_filter_not (fun d=>d ≤ 5*s)
  have hc2: ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s)).card+((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card=(D.filter (fun d=>¬ d ≤ 5*s)).card:= Finset.card_filter_add_card_filter_not (fun d=>d ≤ 7*s)
  have hc3: (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s)).card+(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card=((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card:= Finset.card_filter_add_card_filter_not (fun d=>d ≤ 10*s)
  have hcc: ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card=(D.filter (fun d=>¬ d ≤ 7*s)).card:= by rw [hce]
  have hdc2: (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card=(D.filter (fun d=>¬ d ≤ 10*s)).card:= by rw [hde]
  have hb1: (8*B+11)/(105*s)+1≤(8*B+11)/(75*s)+1:= by
    have hdiv: (8*B+11)/(105*s)≤(8*B+11)/(75*s):= by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc (8*B+11)/(105*s)*(75*s)≤(8*B+11)/(105*s)*(105*s):= Nat.mul_le_mul_left _ (by omega)
        _ ≤8*B+11:= Nat.div_mul_le_self (8*B+11) (105*s)
    omega
  have hb2: (8*B+11)/(150*s)+1≤(8*B+11)/(105*s)+1:= by
    have hdiv: (8*B+11)/(150*s)≤(8*B+11)/(105*s):= by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc (8*B+11)/(150*s)*(105*s)≤(8*B+11)/(150*s)*(150*s):= Nat.mul_le_mul_left _ (by omega)
        _ ≤8*B+11:= Nat.div_mul_le_self (8*B+11) (150*s)
    omega
  have har: ∀ dc lg1 lg2 lg3 L1 L2 L3 x y z u: ℕ,dc≤w→lg1≤dc→lg2≤lg1→lg3≤lg2→lg1≤L1→lg2≤L2→lg3≤L3→L2≤L1→L3≤L2→L1≤w→x≤y→y≤z→z≤u→(dc-lg1)*x+(lg1-lg2)*y+(lg2-lg3)*z+lg3*u≤(w-L1)*x+(L1-L2)*y+(L2-L3)*z+L3*u:= by
    intro dc lg1 lg2 lg3 L1 L2 L3 x y z u hdc hlg1dc hlg2lg1 hlg3lg2 hlg1L1 hlg2L2 hlg3L3 hL2L1 hL3L2 hL1w hxy hyz hzu
    have key: ∀ dc lg1 lg2 lg3 x y z u: ℕ,lg3≤lg2→lg2≤lg1→lg1≤dc→x≤y→y≤z→z≤u→(dc-lg1)*x+(lg1-lg2)*y+(lg2-lg3)*z+lg3*u=dc*x+lg1*(y-x)+lg2*(z-y)+lg3*(u-z):= by
      intro dc lg1 lg2 lg3 x y z u h3 h2 h1 hx hy hz
      obtain ⟨p,rfl⟩: ∃ p: ℕ,y=x+p:= ⟨y-x,by omega⟩
      obtain ⟨q,rfl⟩: ∃ q: ℕ,z=(x+p)+q:= ⟨z-(x+p),by omega⟩
      obtain ⟨r,rfl⟩: ∃ r: ℕ,u=((x+p)+q)+r:= ⟨u-((x+p)+q),by omega⟩
      obtain ⟨a,rfl⟩: ∃ a: ℕ,dc=lg1+a:= ⟨dc-lg1,by omega⟩
      obtain ⟨b,rfl⟩: ∃ b: ℕ,lg1=lg2+b:= ⟨lg1-lg2,by omega⟩
      obtain ⟨c,rfl⟩: ∃ c: ℕ,lg2=lg3+c:= ⟨lg2-lg3,by omega⟩
      have e1: lg3+c+b+a-(lg3+c+b)=a:= by omega
      have e2: lg3+c+b-(lg3+c)=b:= by omega
      have e3: lg3+c-lg3=c:= by omega
      rw [e1,e2,e3]
      simp only [Nat.add_sub_cancel_left]
      ring
    rw [key dc lg1 lg2 lg3 x y z u hlg3lg2 hlg2lg1 hlg1dc hxy hyz hzu,key w L1 L2 L3 x y z u hL3L2 hL2L1 hL1w hxy hyz hzu]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right x hdc) (Nat.mul_le_mul_right (y-x) hlg1L1)) (Nat.mul_le_mul_right (z-y) hlg2L2)) (Nat.mul_le_mul_right (u-z) hlg3L3)
  calc ∑ d ∈ D,g d
    _ =(((∑ d ∈ D.filter (fun d=>d ≤ 5*s),g d)+(∑ d ∈ (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s),g d))+(∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s),g d))+(∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s),g d):= by rw [hs1,hs2,hs3]; omega
    _ ≤(((D.filter (fun d=>d ≤ 5*s)).card*(min (SM 5 s) (C))+((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s)).card*(min (SM 7 s) (C)))+(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s)).card*(min (SM 10 s) (C)))+(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card*(C):= Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hM1) hM2) hC
    _ =(((D.card-(D.filter (fun d=>¬ d ≤ 5*s)).card)*(min (SM 5 s) (C))+((D.filter (fun d=>¬ d ≤ 5*s)).card-((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card)*(min (SM 7 s) (C)))+(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card-(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card)*(min (SM 10 s) (C)))+(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card*(C):= by have e1: (D.filter (fun d=>d ≤ 5*s)).card=D.card-(D.filter (fun d=>¬ d ≤ 5*s)).card:= (by omega); have e2: ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s)).card=(D.filter (fun d=>¬ d ≤ 5*s)).card-((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card:= (by omega); have e3: (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s)).card=((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card-(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card:= (by omega); rw [e1,e2,e3]
    _ ≤(w-min w ((8*B+11)/(75*s)+1))*min (SM 5 s) C+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (SM 7 s) C+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (SM 10 s) C+min w ((8*B+11)/(150*s)+1)*C:= har D.card (D.filter (fun d=>¬ d ≤ 5*s)).card ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card (min w ((8*B+11)/(75*s)+1)) (min w ((8*B+11)/(105*s)+1)) (min w ((8*B+11)/(150*s)+1)) (min (SM 5 s) (C)) (min (SM 7 s) (C)) (min (SM 10 s) (C)) (C) hwD (by omega) (by omega) (by omega) (le_min (by omega) hl5) (le_min (by omega) (by omega)) (le_min (by omega) (by omega)) (min_le_min le_rfl hb1) (min_le_min le_rfl hb2) (min_le_left _ _) (min_le_min (hsm 5 7 (by norm_num)) le_rfl) (min_le_min (hsm 7 10 (by norm_num)) le_rfl) (min_le_right _ _)


theorem TDleRC: ∀ s d: ℕ,TD s d ≤ RC s := by
  intro s d
  by_cases h5: 5∣d
  · rw [TD,if_pos h5]
    show RT s d ≤ RC s
    show (min (min (10*s^2/(6*d)+4) (Nat.sqrt (10*s^2/42)+5)) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))))) ≤ RC s
    exact RTC s d _ (EBL _ _ _ (min_le_left _ _)) (EBR _ _ _ (min_le_left _ _)) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_right _ _))))))))))))))))
  · rw [TD,if_neg h5]
    show RT5 s d ≤ RC s
    show (min (min (10*s^2/(6*d)+4) (min (Nat.sqrt (10*s^2/42)+5) (min (2*(10*s^2)/(15*d)+7) (Nat.sqrt (2*(10*s^2)/105)+5)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))))) ≤ RC s
    exact RTC s d _ (EBL _ _ _ (min_le_left _ _)) (EBR _ _ _ (min_le_left _ _)) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_right _ _))))))))))))))))

theorem TDleRC5: ∀ s d: ℕ,¬ 5∣d → TD s d ≤ RC5 s := by
  intro s d h5
  rw [TD,if_neg h5]
  show RT5 s d ≤ RC5 s
  show (min (min (10*s^2/(6*d)+4) (min (Nat.sqrt (10*s^2/42)+5) (min (2*(10*s^2)/(15*d)+7) (Nat.sqrt (2*(10*s^2)/105)+5)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))))) ≤ RC5 s
  exact RTC5 s d _ (EBL _ _ _ (min_le_left _ _))
    (EBL _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))
    (EBR _ _ _ (min_le_left _ _)) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_right _ _))))))))))))))))

theorem TDleSM: ∀ a s d: ℕ,d ≤ a*s → TD s d ≤ SM a s := by
  intro a s d hd
  have hcap: TD s d ≤ min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))) := by
    by_cases h5: 5∣d
    · rw [TD,if_pos h5]
      show RT s d ≤ min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))
      exact min_le_right _ _
    · rw [TD,if_neg h5]
      show RT5 s d ≤ min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))
      exact min_le_right _ _
  refine le_trans hcap ?_
  show (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))) ≤ (min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (min (max ((2*(a*s)+1)/65) 12149) (min (max ((2*(a*s)+1)/69) 23495) (min (max ((2*(a*s)+1)/73) 45532) (max ((2*(a*s)+1)/81) 181337))))))))))))))
  exact le_min (le_trans (min_le_left _ _) (Nat.div_le_div_right (by omega))) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) ((le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_right _ _))))))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)))))))))))))))

theorem RCS5: ∀ (B: ℕ) (L D: Finset ℕ) (w w5 s: ℕ),
    (L.filter (fun ℓ=>ℓ≤10*s^2)).card ≤ ∑ d ∈ D,TD s d →
    (D.filter (fun d=>5∣d)).card ≤ w5 →
    D.card≤w→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1→
    (D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1→
    (D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1→0 < s→
    (L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RP B w w5 s := by
  intro B L D w w5 s hg hw5 hwD hl5 hl7 hl10 hs
  have hterm: ∀ d: ℕ,TD s d ≤ min (TD s d) (RC5 s)
      + (if 5∣d then RC s-RC5 s else 0) := by
    intro d
    by_cases h5: 5∣d
    · rw [if_pos h5]
      have h1 := TDleRC s d
      omega
    · rw [if_neg h5]
      have h1 := TDleRC5 s d h5
      omega
  have hsum: ∑ d ∈ D,TD s d ≤ (∑ d ∈ D,min (TD s d) (RC5 s))
      + w5*(RC s-RC5 s) := by
    calc ∑ d ∈ D,TD s d
        ≤ ∑ d ∈ D,(min (TD s d) (RC5 s) + (if 5∣d then RC s-RC5 s else 0)) :=
          Finset.sum_le_sum (fun d _=>hterm d)
      _ = (∑ d ∈ D,min (TD s d) (RC5 s))
          + ∑ d ∈ D,(if 5∣d then RC s-RC5 s else 0) := Finset.sum_add_distrib
      _ = (∑ d ∈ D,min (TD s d) (RC5 s))
          + (D.filter (fun d=>5∣d)).card*(RC s-RC5 s) := by
          congr 1
          rw [← Finset.sum_filter]
          simp [Finset.sum_const,smul_eq_mul]
      _ ≤ (∑ d ∈ D,min (TD s d) (RC5 s)) + w5*(RC s-RC5 s) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right (RC s-RC5 s) hw5) _
  have hgen := RCSgen B D w s (fun d=>min (TD s d) (RC5 s)) (RC5 s)
    (fun d=>min_le_right _ _)
    (fun a d hd=>le_min (le_trans (min_le_left _ _) (TDleSM a s d hd))
      (min_le_right _ _))
    hwD hl5 hl7 hl10 hs
  show (L.filter (fun ℓ=>ℓ≤10*s^2)).card ≤ RP B w w5 s
  unfold RP
  omega

theorem RTL: ∀ (B: ℕ) (L D: Finset ℕ) (w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ),(∏ ℓ ∈ L,ℓ)≤3^B→(∀ ℓ ∈ L,43 ≤ ℓ) → s1 ≤ s2 → s2 ≤ s3 → s3 ≤ s4 → s4 ≤ s5 → s5 ≤ s6 → s6 ≤ s7 → s7 ≤ s8 → k0 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → k4 ≤ k5 → k5 ≤ k6 → k6 ≤ k7 → k7 ≤ k8→3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→(∀ s: ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RP B w w5 s)→(∑ ℓ ∈ L,if ℓ≤10*s1^2 then k0 else if ℓ≤10*s2^2 then k1 else if ℓ≤10*s3^2 then k2 else if ℓ≤10*s4^2 then k3 else if ℓ≤10*s5^2 then k4 else if ℓ≤10*s6^2 then k5 else if ℓ≤10*s7^2 then k6 else if ℓ≤10*s8^2 then k7 else k8) ≤ m*B ∧ k8*L.card ≤ m*B+(k1-k0)*RP B w w5 s1+(k2-k1)*RP B w w5 s2+(k3-k2)*RP B w w5 s3+(k4-k3)*RP B w w5 s4+(k5-k4)*RP B w w5 s5+(k6-k5)*RP B w w5 s6+(k7-k6)*RP B w w5 s7+(k8-k7)*RP B w w5 s8:= by
  intro B L D w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 hprod h43 hs12 hs23 hs34 hs45 hs56 hs67 hs78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hcard
  set C1:= RP B w w5 s1 with hC1
  set C2:= RP B w w5 s2 with hC2
  set C3:= RP B w w5 s3 with hC3
  set C4:= RP B w w5 s4 with hC4
  set C5:= RP B w w5 s5 with hC5
  set C6:= RP B w w5 s6 with hC6
  set C7:= RP B w w5 s7 with hC7
  set C8:= RP B w w5 s8 with hC8
  exact EBRationalEight L B m (10*s1^2) (10*s2^2) (10*s3^2) (10*s4^2) (10*s5^2) (10*s6^2) (10*s7^2) (10*s8^2) k0 k1 k2 k3 k4 k5 k6 k7 k8 C1 C2 C3 C4 C5 C6 C7 C8 hprod h43 (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs12 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs23 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs34 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs45 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs56 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs67 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs78 2)) hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 (hcard s1) (hcard s2) (hcard s3) (hcard s4) (hcard s5) (hcard s6) (hcard s7) (hcard s8)
theorem RSP: ∀ (B: ℕ) (L D: Finset ℕ),(∀ Y': ℕ,(L.filter (fun ℓ=>ℓ ≤ Y')).card ≤ ∑ d ∈ D,min (min (Y'/(6*d)+4) (if 5∣d then Nat.sqrt (Y'/42)+5 else min (Nat.sqrt (Y'/42)+5) (min (2*Y'/(15*d)+7) (Nat.sqrt (2*Y'/105)+5)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))))→(∀ w: ℕ,663*((8*B+11)/5)<50*(w+2)^4∨17343*((8*B+11)/5)<10*(w+2)^5∨10600*((8*B+11)/5)^2<(w+2)^9∨1170320*((8*B+11)/5)^4<(w+2)^17∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 → D.card ≤ w)→
    (∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1)→(∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1)→(∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1)→
    (∏ ℓ ∈ L,ℓ)≤3^B→(∀ ℓ ∈ L,43 ≤ ℓ)→(∀ w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ, ∀ F: ℕ→ ℕ, (∀ s: ℕ, F s= (let c:=min (Nat.sqrt (4*s^2/21)+5) (min (max 61 (Nat.sqrt (8*s^2/87)+5)) (min (max 71 (Nat.sqrt (8*s^2/99)+5)) (min (max 132 (Nat.sqrt (8*s^2/111)+5)) (min (max 248 (Nat.sqrt (8*s^2/123)+5)) (min (max 470 (Nat.sqrt (8*s^2/135)+5)) (min (max 893 (Nat.sqrt (8*s^2/147)+5)) (min (max 1707 (Nat.sqrt (8*s^2/159)+5)) (min (max 3273 (Nat.sqrt (8*s^2/171)+5)) (min (max 6298 (Nat.sqrt (8*s^2/183)+5)) (min (max 12149 (Nat.sqrt (8*s^2/195)+5)) (min (max 23495 (Nat.sqrt (8*s^2/207)+5)) (min (max 45532 (Nat.sqrt (8*s^2/219)+5)) (max 181337 (Nat.sqrt (8*s^2/243)+5))))))))))))));let e:=min (Nat.sqrt (5*s^2/21)+5) (min (max 61 (Nat.sqrt (10*s^2/87)+5)) (min (max 71 (Nat.sqrt (10*s^2/99)+5)) (min (max 132 (Nat.sqrt (10*s^2/111)+5)) (min (max 248 (Nat.sqrt (10*s^2/123)+5)) (min (max 470 (Nat.sqrt (10*s^2/135)+5)) (min (max 893 (Nat.sqrt (10*s^2/147)+5)) (min (max 1707 (Nat.sqrt (10*s^2/159)+5)) (min (max 3273 (Nat.sqrt (10*s^2/171)+5)) (min (max 6298 (Nat.sqrt (10*s^2/183)+5)) (min (max 12149 (Nat.sqrt (10*s^2/195)+5)) (min (max 23495 (Nat.sqrt (10*s^2/207)+5)) (min (max 45532 (Nat.sqrt (10*s^2/219)+5)) (max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))));(w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (min (max ((2*(5*s)+1)/65) 12149) (min (max ((2*(5*s)+1)/69) 23495) (min (max ((2*(5*s)+1)/73) 45532) (max ((2*(5*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (min (max ((2*(7*s)+1)/65) 12149) (min (max ((2*(7*s)+1)/69) 23495) (min (max ((2*(7*s)+1)/73) 45532) (max ((2*(7*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (min (max ((2*(10*s)+1)/65) 12149) (min (max ((2*(10*s)+1)/69) 23495) (min (max ((2*(10*s)+1)/73) 45532) (max ((2*(10*s)+1)/81) 181337)))))))))))))) c+min w ((8*B+11)/(150*s)+1)*c+w5*(e-c)))→ 663 * ((8 * B + 11) / 5) < 50 * (w + 2) ^ 4 ∨ 17343 * ((8 * B + 11) / 5) < 10 * (w + 2) ^ 5 ∨ 10600 * ((8 * B + 11) / 5) ^ 2 < (w + 2) ^ 9 ∨ 1170320 * ((8 * B + 11) / 5) ^ 4 < (w + 2) ^ 17 ∨ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8 < (w + 2) ^ 39→ (D.filter (fun d => 5 ∣ d)).card≤ w5→ s1≤ s2→ s2≤ s3→ s3≤ s4→ s4≤ s5→ s5≤ s6→ s6≤ s7→ s7≤ s8→ k0≤ k1→ k1≤ k2→ k2≤ k3→ k3≤ k4→ k4≤ k5→ k5≤ k6→ k6≤ k7→ k7≤ k8→ 3 ^ k0≤ 43 ^ m→ 3 ^ k1≤ (10 * s1 ^ 2 + 1) ^ m→ 3 ^ k2≤ (10 * s2 ^ 2 + 1) ^ m→ 3 ^ k3≤ (10 * s3 ^ 2 + 1) ^ m→ 3 ^ k4≤ (10 * s4 ^ 2 + 1) ^ m→ 3 ^ k5≤ (10 * s5 ^ 2 + 1) ^ m→ 3 ^ k6≤ (10 * s6 ^ 2 + 1) ^ m→ 3 ^ k7≤ (10 * s7 ^ 2 + 1) ^ m→ 3 ^ k8≤ (10 * s8 ^ 2 + 1) ^ m→ (∑ ℓ∈ L, if ℓ≤ 10 * s1 ^ 2 then k0 else if ℓ≤ 10 * s2 ^ 2 then k1 else if ℓ≤ 10 * s3 ^ 2 then k2 else if ℓ≤ 10 * s4 ^ 2 then k3 else if ℓ≤ 10 * s5 ^ 2 then k4 else if ℓ≤ 10 * s6 ^ 2 then k5 else if ℓ≤ 10 * s7 ^ 2 then k6 else if ℓ≤ 10 * s8 ^ 2 then k7 else k8)≤ m * B∧ k8 * L.card≤ m * B + (k1 - k0) * F s1 + (k2 - k1) * F s2 + (k3 - k2) * F s3 + (k4 - k3) * F s4 + (k5 - k4) * F s5 + (k6 - k5) * F s6 + (k7 - k6) * F s7 + (k8 - k7) * F s8) := by
  intro B L D hsumm hzq52 hl5 hl7 hl10 hprod h43
    w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF hw hw5
    hs12 hs23 hs34 hs45 hs56 hs67 hs78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
  have hcard: ∀ s: ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RP B w w5 s := by
    intro s
    by_cases hs: 0 < s
    · apply RCS5 B L D w w5 s _ hw5 (hzq52 w hw) (hl5 s hs) (hl7 s hs) (hl10 s hs) hs
      refine le_trans (hsumm (10*s^2)) (Finset.sum_le_sum (fun d _=>?_))
      by_cases h5: 5∣d
      · rw [TD,if_pos h5]
        rw [if_pos h5]
        show RT s d ≤ RT s d
        exact le_rfl
      · rw [TD,if_neg h5]
        rw [if_neg h5]
        show RT5 s d ≤ RT5 s d
        exact le_rfl
    · have hs0: s=0 := by omega
      subst hs0
      have hempty: (L.filter (fun ℓ=>ℓ≤10*0^2)).card=0 := by
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_of_forall_notMem
        intro ℓ hℓ
        have h1 := (Finset.mem_filter.mp hℓ).1
        have h2 := (Finset.mem_filter.mp hℓ).2
        have h3 := h43 ℓ h1
        omega
      rw [hempty]
      exact Nat.zero_le _
  have h := RTL B L D w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8
    hprod h43 hs12 hs23 hs34 hs45 hs56 hs67 hs78
    hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hcard
  have hEF: ∀ s: ℕ,F s = RP B w w5 s := fun s=>(hF s).trans (RPEq B w w5 s).symm
  rw [← hEF s1,← hEF s2,← hEF s3,← hEF s4,← hEF s5,← hEF s6,← hEF s7,← hEF s8] at h
  exact h


theorem RTermSum: ∀ (L: Finset ℕ) (Y': ℕ) (D': Finset ℕ) (f': ℕ → ℕ),
    (∀ ℓ ∈ L,43 ≤ ℓ) →
    (∀ ℓ ∈ L,ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) →
    (∀ ℓ ∈ L,ℓ % 5 ≠ 0) →
    (∀ d ∈ D',7 ≤ d ∧ ¬ 3 ∣ d ∧ Odd d) →
    (∀ ℓ ∈ L,f' ℓ ∈ D' ∧ ℓ∣2^(f' ℓ)+1∧2*f' ℓ ∣ ℓ-1) →
      (∀ d ∈ D',7*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤d+6) →
      (∀ d ∈ D',15*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+17) →
      (∀ d ∈ D',8*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤d+13) →
      (∀ d ∈ D',483≤d→29*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',1031≤d→33*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',2184≤d→37*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',4599≤d→41*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',9636≤d→45*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',20109≤d→49*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',41828≤d→53*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',86755≤d→57*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',179495≤d→61*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',370574≤d→65*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',763613≤d→69*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',1570869≤d→73*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',6618827≤d→81*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (L.filter (fun ℓ=>ℓ ≤ Y')).card ≤ ∑ d ∈ D',
        min (min (Y'/(6*d)+4) (if 5∣d then Nat.sqrt (Y'/42)+5 else min (Nat.sqrt (Y'/42)+5) (min (2*Y'/(15*d)+7) (Nat.sqrt (2*Y'/105)+5)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))) := by
  intro L Y' D' f' h43 hmod hmod5 hDp' hfD' g7 g15 g8 g29 g33 g37 g41 g45 g49 g53 g57 g61 g65 g69 g73 g81
  have hpart: (∑ d ∈ D',((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card)
      = (L.filter (fun ℓ=>ℓ ≤ Y')).card :=
    (Finset.card_eq_sum_card_fiberwise (fun ℓ hℓ=>
      (hfD' ℓ (Finset.mem_filter.mp hℓ).1).1)).symm
  rw [← hpart]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hd7,hd3,hdodd⟩ := hDp' d hd
  have hsp := RSpace L f' Y' d hmod
    (fun ℓ hℓ hfeq=>by
      have h := (hfD' ℓ hℓ).2.2
      rw [hfeq] at h
      exact h) hdodd hd3
  have hsqrt := RSlope Y' d _ hsp (g7 d hd)
  have hcap := RCap13 d _ (g7 d hd) (g15 d hd) (g8 d hd) (fun h=>g29 d hd h) (fun h=>g33 d hd h) (fun h=>g37 d hd h) (fun h=>g41 d hd h) (fun h=>g45 d hd h) (fun h=>g49 d hd h) (fun h=>g53 d hd h) (fun h=>g57 d hd h) (fun h=>g61 d hd h) (fun h=>g65 d hd h) (fun h=>g69 d hd h) (fun h=>g73 d hd h) (fun h=>g81 d hd h)
  by_cases h5: 5∣d
  · rw [if_pos h5]
    exact le_min (le_min hsp hsqrt) hcap
  · rw [if_neg h5]
    have hsp5 := M5Space L f' Y' d h43 hmod hmod5
      (fun ℓ hℓ hfeq=>by
        have h := (hfD' ℓ hℓ).2.2
        rw [hfeq] at h
        exact h) hdodd hd3 h5
    have hsqrt5 := M5Slope Y' d _ hsp hsp5 (g7 d hd)
    exact le_min (le_min hsp (le_min hsqrt (le_min hsp5 hsqrt5))) hcap


theorem WBgen: ∀ X w d: ℕ,(d+1)^4*50≤663*X→(d+1)^5*10≤17343*X→
    (d+1)^9≤10600*X^2→(d+1)^17≤1170320*X^4→
    (d+1)^39≤110172446671147734642461*X^8→
    663*X<50*(w+2)^4∨17343*X<10*(w+2)^5∨10600*X^2<(w+2)^9
    ∨1170320*X^4<(w+2)^17∨110172446671147734642461*X^8<(w+2)^39→d≤w := by
  intro X w d h4 h5 h9 h17 h39 hw
  by_contra hcon
  push_neg at hcon
  rcases hw with hw|hw|hw|hw|hw
  · have hpow: (w+2)^4≤(d+1)^4 := Nat.pow_le_pow_left (by omega) 4
    omega
  · have hpow: (w+2)^5≤(d+1)^5 := Nat.pow_le_pow_left (by omega) 5
    omega
  · have hpow: (w+2)^9≤(d+1)^9 := Nat.pow_le_pow_left (by omega) 9
    omega
  · have hpow: (w+2)^17≤(d+1)^17 := Nat.pow_le_pow_left (by omega) 17
    omega
  · have hpow: (w+2)^39≤(d+1)^39 := Nat.pow_le_pow_left (by omega) 39
    omega

theorem Tau5: ∀ t B: ℕ,0 < t→5*(6*t-1)≤8*B+11→∀ D: Finset ℕ,
    D=(6*t-1).divisors.filter (fun d=>7≤d∧¬3∣d∧Odd d)→
    (let n5:=(D.filter (fun d=>5∣d)).card; (n5+1)^4*50≤ 663*((8*B+11)/25)∧ (n5+1)^5*10≤ 17343*((8*B+11)/25)∧ (n5+1)^9≤ 10600*((8*B+11)/25)^2∧ (n5+1)^17≤ 1170320*((8*B+11)/25)^4∧ (n5+1)^39≤ 110172446671147734642461*((8*B+11)/25)^8) := by
  intro t B ht hB D hD
  have hDp: ∀ d ∈ D,7 ≤ d ∧ d∣6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d := by
    intro d hd
    rw [hD] at hd
    have hd2 := Finset.mem_filter.mp hd
    have hdvd: d∣6*t-1 := by
      have hne: 6*t-1 ≠ 0 := by omega
      exact (Nat.mem_divisors.mp hd2.1).1
    exact ⟨hd2.2.1,hdvd,hd2.2.2.1,hd2.2.2.2⟩
  have hX: 1 ≤ (8*B+11)/25 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 25)]
    omega
  show ((D.filter (fun d=>5∣d)).card+1)^4*50≤ 663*((8*B+11)/25)
    ∧ ((D.filter (fun d=>5∣d)).card+1)^5*10≤ 17343*((8*B+11)/25)
    ∧ ((D.filter (fun d=>5∣d)).card+1)^9≤ 10600*((8*B+11)/25)^2
    ∧ ((D.filter (fun d=>5∣d)).card+1)^17≤ 1170320*((8*B+11)/25)^4
    ∧ ((D.filter (fun d=>5∣d)).card+1)^39≤ 110172446671147734642461*((8*B+11)/25)^8
  by_cases h5N: 5∣6*t-1
  · obtain ⟨N',hN'⟩ := h5N
    have hN'pos: 0 < N' := by omega
    have hN'X: N' ≤ (8*B+11)/25 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 25)]
      omega
    have hcard: (D.filter (fun d=>5∣d)).card+1 ≤ N'.divisors.card := by
      have hsub: insert 1 ((D.filter (fun d=>5∣d)).image (fun d=>d/5))
          ⊆ N'.divisors := by
        intro e he
        rw [Finset.mem_insert] at he
        rcases he with rfl|he
        · exact Nat.one_mem_divisors.mpr (by omega)
        · obtain ⟨d,hd,hde⟩ := Finset.mem_image.mp he
          have hdD := (Finset.mem_filter.mp hd).1
          have hd5 := (Finset.mem_filter.mp hd).2
          obtain ⟨hd7,hdvd,hd3,hdodd⟩ := hDp d hdD
          obtain ⟨e0,he0⟩ := hd5
          have hee: e = e0 := by
            rw [← hde,he0]
            exact Nat.mul_div_cancel_left e0 (by norm_num)
          rw [hee,Nat.mem_divisors]
          refine ⟨?_,by omega⟩
          have h55: 5*e0∣5*N' := by rw [← he0,← hN']; exact hdvd
          exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5)).mp h55
      have hcardimg: ((D.filter (fun d=>5∣d)).image (fun d=>d/5)).card
          = (D.filter (fun d=>5∣d)).card := by
        apply Finset.card_image_of_injOn
        intro d hd d' hd' heq
        have hd5 := (Finset.mem_filter.mp hd).2
        have hd'5 := (Finset.mem_filter.mp hd').2
        obtain ⟨e,he⟩ := hd5
        obtain ⟨e',he'⟩ := hd'5
        have h1: d = 5*(d/5) := by
          rw [he,Nat.mul_div_cancel_left e (by norm_num)]
        have h2: d' = 5*(d'/5) := by
          rw [he',Nat.mul_div_cancel_left e' (by norm_num)]
        change d/5 = d'/5 at heq
        omega
      have h1notin: 1 ∉ (D.filter (fun d=>5∣d)).image (fun d=>d/5) := by
        intro h1
        obtain ⟨d,hd,hde⟩ := Finset.mem_image.mp h1
        have hdD := (Finset.mem_filter.mp hd).1
        have hd5 := (Finset.mem_filter.mp hd).2
        obtain ⟨hd7,hdvd,hd3,hdodd⟩ := hDp d hdD
        obtain ⟨e,he⟩ := hd5
        have he1: e = 1 := by
          have h3: d/5 = e := by
            rw [he]
            exact Nat.mul_div_cancel_left e (by norm_num)
          omega
        omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h1notin,hcardimg] at hle
      omega
    have h2N: ¬ 2∣N' := by
      intro h
      obtain ⟨k,hk⟩ := h
      omega
    have h3N: ¬ 3∣N' := by
      intro h
      obtain ⟨k,hk⟩ := h
      omega
    have ht4 := EBT4 N' hN'pos h2N h3N
    have ht5 := EBT5 N' hN'pos h2N h3N
    have ht9 := EBT9h N' hN'pos h2N h3N
    have ht17 := EBT17 N' hN'pos h2N h3N
    have ht39 := EBT39 N' hN'pos h2N h3N
    refine ⟨?_,?_,?_,?_,?_⟩
    · calc ((D.filter (fun d=>5∣d)).card+1)^4*50
          ≤ N'.divisors.card^4*50 :=
            Nat.mul_le_mul_right 50 (Nat.pow_le_pow_left hcard 4)
        _ ≤ 663*N' := ht4
        _ ≤ 663*((8*B+11)/25) := Nat.mul_le_mul_left 663 hN'X
    · calc ((D.filter (fun d=>5∣d)).card+1)^5*10
          ≤ N'.divisors.card^5*10 :=
            Nat.mul_le_mul_right 10 (Nat.pow_le_pow_left hcard 5)
        _ ≤ 17343*N' := ht5
        _ ≤ 17343*((8*B+11)/25) := Nat.mul_le_mul_left 17343 hN'X
    · calc ((D.filter (fun d=>5∣d)).card+1)^9
          ≤ N'.divisors.card^9 := Nat.pow_le_pow_left hcard 9
        _ ≤ 10600*N'^2 := ht9
        _ ≤ 10600*((8*B+11)/25)^2 :=
            Nat.mul_le_mul_left 10600 (Nat.pow_le_pow_left hN'X 2)
    · calc ((D.filter (fun d=>5∣d)).card+1)^17
          ≤ N'.divisors.card^17 := Nat.pow_le_pow_left hcard 17
        _ ≤ 1170320*N'^4 := ht17
        _ ≤ 1170320*((8*B+11)/25)^4 :=
            Nat.mul_le_mul_left 1170320 (Nat.pow_le_pow_left hN'X 4)
    · calc ((D.filter (fun d=>5∣d)).card+1)^39
          ≤ N'.divisors.card^39 := Nat.pow_le_pow_left hcard 39
        _ ≤ 110172446671147734642461*N'^8 := ht39
        _ ≤ 110172446671147734642461*((8*B+11)/25)^8 :=
            Nat.mul_le_mul_left 110172446671147734642461
              (Nat.pow_le_pow_left hN'X 8)
  · have hempty: (D.filter (fun d=>5∣d)).card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      have hdD := (Finset.mem_filter.mp hd).1
      have hd5 := (Finset.mem_filter.mp hd).2
      obtain ⟨hd7,hdvd,hd3,hdodd⟩ := hDp d hdD
      exact h5N (dvd_trans hd5 hdvd)
    have hX2: 1 ≤ ((8*B+11)/25)^2 := by
      have h := Nat.pow_le_pow_left hX 2
      simpa using h
    have hX4: 1 ≤ ((8*B+11)/25)^4 := by
      have h := Nat.pow_le_pow_left hX 4
      simpa using h
    have hX8: 1 ≤ ((8*B+11)/25)^8 := by
      have h := Nat.pow_le_pow_left hX 8
      simpa using h
    rw [hempty]
    refine ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem RY: ∀ t B: ℕ,∀ L: Finset ℕ,0 < t→2^(6*t)≤2*3^(B+1)+1→
    L=(2^(6*t-1)+1).divisors.filter (fun ℓ=>Nat.Prime ℓ∧ℓ≠3∧ℓ≠11∧ℓ≤2*3^B+1)→
    ∀ Y: ℕ, ∃ D: Finset ℕ, ∃ f: ℕ→ ℕ, D= (6 * t - 1).divisors.filter (fun d => 7≤ d∧ ¬ 3 ∣ d∧ Odd d)∧ (∀ ℓ∈ L, f ℓ∈ D∧ ℓ ∣ 2 ^ (f ℓ) + 1∧ 2 * f ℓ ∣ ℓ - 1)∧ (∀ d∈ D, let m:=((L.filter (fun ℓ => ℓ≤ Y)).filter (fun ℓ => f ℓ= d)).card; m≤ Y/(6*d)+4∧ (¬ 5 ∣ d→ m≤ 2*Y/(15*d)+7)∧ 7*m≤ d+6∧ 15*m≤ 2*d+17∧ 8*m≤ d+13∧ (483≤ d→ 29*m≤ 2*d+1)∧ (1031≤ d→ 33*m≤ 2*d+1)∧ (2184≤ d→ 37*m≤ 2*d+1)∧ (4599≤ d→ 41*m≤ 2*d+1)∧ (9636≤ d→ 45*m≤ 2*d+1)∧ (20109≤ d→ 49*m≤ 2*d+1)∧ (41828≤ d→ 53*m≤ 2*d+1)∧ (86755≤ d→ 57*m≤ 2*d+1)∧ (179495≤ d→ 61*m≤ 2*d+1)∧ (370574≤ d→ 65*m≤ 2*d+1)∧ (763613≤ d→ 69*m≤ 2*d+1)∧ (1570869≤ d→ 73*m≤ 2*d+1)∧ (6618827≤ d→ 81*m≤ 2*d+1))∧ (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card≤ 3 ^ B∧ D.card≤ 2 * (Nat.sqrt (6 * t - 1) / 3) + 1∧ (D.card + 1) ^ 4 * 50≤ 663 * ((8 * B + 11) / 5)∧ (D.card + 1) ^ 5 * 10≤ 17343 * ((8 * B + 11) / 5)∧ (D.card + 1) ^ 9≤ 10600 * ((8 * B + 11) / 5) ^ 2∧ (D.card + 1) ^ 17≤ 1170320 * ((8 * B + 11) / 5) ^ 4∧ (D.card + 1) ^ 39≤ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8∧ (let n5:=(D.filter (fun d=>5∣d)).card; (n5+1)^4*50≤ 663*((8*B+11)/25)∧ (n5+1)^5*10≤ 17343*((8*B+11)/25)∧ (n5+1)^9≤ 10600*((8*B+11)/25)^2∧ (n5+1)^17≤ 1170320*((8*B+11)/25)^4∧ (n5+1)^39≤ 110172446671147734642461*((8*B+11)/25)^8)∧ ((L.filter (fun ℓ => ℓ≤ Y)).card≤ ∑ d∈ D, min (min (Y / (6 * d) + 4) (if 5 ∣ d then Nat.sqrt (Y / 42) + 5 else min (Nat.sqrt (Y / 42) + 5) (min (2 * Y / (15 * d) + 7) (Nat.sqrt (2 * Y / 105) + 5)))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) (min ((d + 13) / 8) (min (max ((2 * d + 1) / 29) 61) (min (max ((2 * d + 1) / 33) 71) (min (max ((2 * d + 1) / 37) 132) (min (max ((2 * d + 1) / 41) 248) (min (max ((2 * d + 1) / 45) 470) (min (max ((2 * d + 1) / 49) 893) (min (max ((2 * d + 1) / 53) 1707) (min (max ((2 * d + 1) / 57) 3273) (min (max ((2 * d + 1) / 61) 6298) (min (max ((2 * d + 1) / 65) 12149) (min (max ((2 * d + 1) / 69) 23495) (min (max ((2 * d + 1) / 73) 45532) (max ((2 * d + 1) / 81) 181337)))))))))))))))))∧ (∀ w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ, ∀ F: ℕ→ ℕ, (∀ s: ℕ, F s= (let c:=min (Nat.sqrt (4*s^2/21)+5) (min (max 61 (Nat.sqrt (8*s^2/87)+5)) (min (max 71 (Nat.sqrt (8*s^2/99)+5)) (min (max 132 (Nat.sqrt (8*s^2/111)+5)) (min (max 248 (Nat.sqrt (8*s^2/123)+5)) (min (max 470 (Nat.sqrt (8*s^2/135)+5)) (min (max 893 (Nat.sqrt (8*s^2/147)+5)) (min (max 1707 (Nat.sqrt (8*s^2/159)+5)) (min (max 3273 (Nat.sqrt (8*s^2/171)+5)) (min (max 6298 (Nat.sqrt (8*s^2/183)+5)) (min (max 12149 (Nat.sqrt (8*s^2/195)+5)) (min (max 23495 (Nat.sqrt (8*s^2/207)+5)) (min (max 45532 (Nat.sqrt (8*s^2/219)+5)) (max 181337 (Nat.sqrt (8*s^2/243)+5))))))))))))));let e:=min (Nat.sqrt (5*s^2/21)+5) (min (max 61 (Nat.sqrt (10*s^2/87)+5)) (min (max 71 (Nat.sqrt (10*s^2/99)+5)) (min (max 132 (Nat.sqrt (10*s^2/111)+5)) (min (max 248 (Nat.sqrt (10*s^2/123)+5)) (min (max 470 (Nat.sqrt (10*s^2/135)+5)) (min (max 893 (Nat.sqrt (10*s^2/147)+5)) (min (max 1707 (Nat.sqrt (10*s^2/159)+5)) (min (max 3273 (Nat.sqrt (10*s^2/171)+5)) (min (max 6298 (Nat.sqrt (10*s^2/183)+5)) (min (max 12149 (Nat.sqrt (10*s^2/195)+5)) (min (max 23495 (Nat.sqrt (10*s^2/207)+5)) (min (max 45532 (Nat.sqrt (10*s^2/219)+5)) (max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))));(w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (min (max ((2*(5*s)+1)/65) 12149) (min (max ((2*(5*s)+1)/69) 23495) (min (max ((2*(5*s)+1)/73) 45532) (max ((2*(5*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (min (max ((2*(7*s)+1)/65) 12149) (min (max ((2*(7*s)+1)/69) 23495) (min (max ((2*(7*s)+1)/73) 45532) (max ((2*(7*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (min (max ((2*(10*s)+1)/65) 12149) (min (max ((2*(10*s)+1)/69) 23495) (min (max ((2*(10*s)+1)/73) 45532) (max ((2*(10*s)+1)/81) 181337)))))))))))))) c+min w ((8*B+11)/(150*s)+1)*c+w5*(e-c)))→ 663 * ((8 * B + 11) / 5) < 50 * (w + 2) ^ 4 ∨ 17343 * ((8 * B + 11) / 5) < 10 * (w + 2) ^ 5 ∨ 10600 * ((8 * B + 11) / 5) ^ 2 < (w + 2) ^ 9 ∨ 1170320 * ((8 * B + 11) / 5) ^ 4 < (w + 2) ^ 17 ∨ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8 < (w + 2) ^ 39→ 663*((8*B+11)/25)<50*(w5+2)^4∨17343*((8*B+11)/25)<10*(w5+2)^5∨10600*((8*B+11)/25)^2<(w5+2)^9∨1170320*((8*B+11)/25)^4<(w5+2)^17∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39→ s1≤ s2→ s2≤ s3→ s3≤ s4→ s4≤ s5→ s5≤ s6→ s6≤ s7→ s7≤ s8→ k0≤ k1→ k1≤ k2→ k2≤ k3→ k3≤ k4→ k4≤ k5→ k5≤ k6→ k6≤ k7→ k7≤ k8→ 3 ^ k0≤ 43 ^ m→ 3 ^ k1≤ (10 * s1 ^ 2 + 1) ^ m→ 3 ^ k2≤ (10 * s2 ^ 2 + 1) ^ m→ 3 ^ k3≤ (10 * s3 ^ 2 + 1) ^ m→ 3 ^ k4≤ (10 * s4 ^ 2 + 1) ^ m→ 3 ^ k5≤ (10 * s5 ^ 2 + 1) ^ m→ 3 ^ k6≤ (10 * s6 ^ 2 + 1) ^ m→ 3 ^ k7≤ (10 * s7 ^ 2 + 1) ^ m→ 3 ^ k8≤ (10 * s8 ^ 2 + 1) ^ m→ (∑ ℓ∈ L, if ℓ≤ 10 * s1 ^ 2 then k0 else if ℓ≤ 10 * s2 ^ 2 then k1 else if ℓ≤ 10 * s3 ^ 2 then k2 else if ℓ≤ 10 * s4 ^ 2 then k3 else if ℓ≤ 10 * s5 ^ 2 then k4 else if ℓ≤ 10 * s6 ^ 2 then k5 else if ℓ≤ 10 * s7 ^ 2 then k6 else if ℓ≤ 10 * s8 ^ 2 then k7 else k8)≤ m * B∧ k8 * L.card≤ m * B + (k1 - k0) * F s1 + (k2 - k1) * F s2 + (k3 - k2) * F s3 + (k4 - k3) * F s4 + (k5 - k4) * F s5 + (k6 - k5) * F s6 + (k7 - k6) * F s7 + (k8 - k7) * F s8) := by
  intro t B L ht hmax hL Y
  obtain ⟨hst,h6t,h6t5,hpl,hY⟩ :=
    Conjectures.ArxivProblems.EvenBandBlockingSetTripleThresholdCapTradeoffBound t B L ht hmax hL
  obtain ⟨D,f,hD,hfD,h10,hlarge,hcardb,htau4,htau5,htau9,htau17,htau39,
    hf7,hf15,hf8,hq29,hq33,hq37,hq41,hq45,hq49,hq53,hq57,hq61,hq65,
    hsumold,htradeold⟩ := hY Y
  have hmem: ∀ ℓ ∈ L,Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ∣2^(6*t-1)+1 := by
    intro ℓ hℓ
    rw [hL] at hℓ
    have h2 := Finset.mem_filter.mp hℓ
    have hdvd: ℓ∣2^(6*t-1)+1 := by
      have hne: 2^(6*t-1)+1 ≠ 0 := by positivity
      exact (Nat.mem_divisors.mp h2.1).1
    exact ⟨h2.2.1,h2.2.2.1,h2.2.2.2.1,hdvd⟩
  have hmod5: ∀ ℓ ∈ L,ℓ % 5 ≠ 0 := by
    intro ℓ hℓ h0
    have hprime := (hmem ℓ hℓ).1
    have h43 := (hst ℓ hℓ).1
    have h5dvd: 5∣ℓ := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.Prime.dvd_iff_eq hprime (by norm_num)).mp h5dvd
    omega
  have hDp: ∀ d ∈ D,7 ≤ d ∧ d∣6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d := by
    intro d hd
    rw [hD] at hd
    have hd2 := Finset.mem_filter.mp hd
    have hdvd: d∣6*t-1 := by
      have hne: 6*t-1 ≠ 0 := by omega
      exact (Nat.mem_divisors.mp hd2.1).1
    exact ⟨hd2.2.1,hdvd,hd2.2.2.1,hd2.2.2.2⟩
  have hqextra: ∀ (Y': ℕ) (D': Finset ℕ) (f': ℕ → ℕ),
      D' = D → (∀ ℓ ∈ L,f' ℓ ∈ D' ∧ ℓ∣2^(f' ℓ)+1∧2*f' ℓ ∣ ℓ-1) →
      (∀ d ∈ D',763613≤d→69*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1)
      ∧ (∀ d ∈ D',1570869≤d→73*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1)
      ∧ (∀ d ∈ D',6618827≤d→81*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) := by
    intro Y' D' f' hDD hfD'
    have hfact: ∀ d ∈ D',(529*d^2*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card^2)^((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card
        ≤81*2^(2*d+7*((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d)).card+2) := by
      intro d hd
      have hdD: d ∈ D := by rw [← hDD]; exact hd
      obtain ⟨hd7,hdvd,hd3,hdodd⟩ := hDp d hdD
      have h := EBGp t L hmem hst d
        ((L.filter (fun ℓ=>ℓ ≤ Y')).filter (fun ℓ=>f' ℓ = d))
        (by omega) hdodd hd3
        (fun ℓ hℓ=>(Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1)
        (fun ℓ hℓ=>by
          have hℓL: ℓ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1
          have hfeq: f' ℓ = d := (Finset.mem_filter.mp hℓ).2
          have h2 := hfD' ℓ hℓL
          rw [hfeq] at h2
          exact ⟨h2.2.1,h2.2.2⟩)
      exact h.2.2.2.2.2.2.2.2
    refine ⟨fun d hd hd0=>?_,fun d hd hd0=>?_,fun d hd hd0=>?_⟩
    · exact EBPCR 69 _ d (by omega)
        (by have hmono: 529*763613^2*(763613+1)^2≤529*d^2*(d+1)^2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd0 2))
                (Nat.pow_le_pow_left (show 763613+1 ≤ d+1 by omega) 2)
            exact lt_of_lt_of_le (by norm_num) hmono) (hfact d hd)
    · exact EBPCR 73 _ d (by omega)
        (by have hmono: 529*1570869^2*(1570869+1)^2≤529*d^2*(d+1)^2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd0 2))
                (Nat.pow_le_pow_left (show 1570869+1 ≤ d+1 by omega) 2)
            exact lt_of_lt_of_le (by norm_num) hmono) (hfact d hd)
    · exact EBPCR 81 _ d (by omega)
        (by have hmono: 529*6618827^2*(6618827+1)^2≤529*d^2*(d+1)^2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd0 2))
                (Nat.pow_le_pow_left (show 6618827+1 ≤ d+1 by omega) 2)
            exact lt_of_lt_of_le (by norm_num) hmono) (hfact d hd)
  obtain ⟨hq69,hq73,hq81⟩ := hqextra Y D f rfl hfD
  have hspace: ∀ d ∈ D,((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ Y/(6*d)+4 := by
    intro d hd
    obtain ⟨hd7,hdvd,hd3,hdodd⟩ := hDp d hd
    exact RSpace L f Y d (fun ℓ hℓ=>(hst ℓ hℓ).2.1)
      (fun ℓ hℓ hfeq=>by
        have h := (hfD ℓ hℓ).2.2
        rw [hfeq] at h
        exact h) hdodd hd3
  have hspace5: ∀ d ∈ D,¬ 5∣d →
      ((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ 2*Y/(15*d)+7 := by
    intro d hd h5
    obtain ⟨hd7,hdvd,hd3,hdodd⟩ := hDp d hd
    exact M5Space L f Y d (fun ℓ hℓ=>(hst ℓ hℓ).1) (fun ℓ hℓ=>(hst ℓ hℓ).2.1)
      hmod5
      (fun ℓ hℓ hfeq=>by
        have h := (hfD ℓ hℓ).2.2
        rw [hfeq] at h
        exact h) hdodd hd3 h5
  have hsumm: (∀ Y': ℕ,(L.filter (fun ℓ=>ℓ ≤ Y')).card ≤ ∑ d ∈ D,min (min (Y'/(6*d)+4) (if 5∣d then Nat.sqrt (Y'/42)+5 else min (Nat.sqrt (Y'/42)+5) (min (2*Y'/(15*d)+7) (Nat.sqrt (2*Y'/105)+5)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))))) := by
    intro Y'
    obtain ⟨D',f',hD',hfD',h10',hlarge',hcardb',htau4',htau5',htau9',htau17',htau39',
      gf7,gf15,gf8,gq29,gq33,gq37,gq41,gq45,gq49,gq53,gq57,gq61,gq65,
      hsumold',htradeold'⟩ := hY Y'
    have hDD: D' = D := by rw [hD',hD]
    obtain ⟨gq69,gq73,gq81⟩ := hqextra Y' D' f' hDD hfD'
    rw [← hDD]
    refine RTermSum L Y' D' f' (fun ℓ hℓ=>(hst ℓ hℓ).1)
      (fun ℓ hℓ=>(hst ℓ hℓ).2.1) hmod5 ?_ hfD'
      gf7 gf15 gf8 gq29 gq33 gq37 gq41 gq45 gq49 gq53 gq57 gq61 gq65
      gq69 gq73 gq81
    intro d hd
    rw [hD'] at hd
    have hd2 := Finset.mem_filter.mp hd
    exact ⟨hd2.2.1,hd2.2.2.1,hd2.2.2.2⟩
  have hsum := hsumm Y
  have hlg: ∀ a: ℕ,0 < a→∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ a*s)).card≤(8*B+11)/(15*a*s)+1 := by
    intro a ha s hs
    have h1 := EBDl t D (a*s) ht (Nat.mul_pos ha hs) hDp
    have h2: (6*t-1)/(a*s)/3 ≤ (8*B+11)/(15*a*s) := by
      have hdiv: (6*t-1)/(a*s)/3 = (6*t-1)/(3*(a*s)) := by
        rw [Nat.div_div_eq_div_mul]
        congr 1
        ring
      rw [hdiv,Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by norm_num) ha) hs)]
      calc (6*t-1)/(3*(a*s))*(15*a*s) = 5*((6*t-1)/(3*(a*s))*(3*(a*s))) := by ring
        _ ≤ 5*(6*t-1) := Nat.mul_le_mul_left 5 (Nat.div_mul_le_self (6*t-1) (3*(a*s)))
        _ ≤ 8*B+11 := h6t5
    omega
  have hd5: ∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1 := by
    intro s hs
    have h := hlg 5 (by norm_num) s hs
    have e: 15*5*s = 75*s := by ring
    rwa [e] at h
  have hd7: ∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1 := by
    intro s hs
    have h := hlg 7 (by norm_num) s hs
    have e: 15*7*s = 105*s := by ring
    rwa [e] at h
  have hd10: ∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1 := by
    intro s hs
    have h := hlg 10 (by norm_num) s hs
    have e: 15*10*s = 150*s := by ring
    rwa [e] at h
  have hzq52: ∀ w: ℕ,663*((8*B+11)/5)<50*(w+2)^4∨17343*((8*B+11)/5)<10*(w+2)^5∨10600*((8*B+11)/5)^2<(w+2)^9∨1170320*((8*B+11)/5)^4<(w+2)^17∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 → D.card ≤ w :=
    fun w hw=>EBWB B w D.card htau4 htau5 htau9 htau17 htau39 hw
  have htrade := RSP B L D hsumm hzq52 hd5 hd7 hd10 hpl (fun ℓ hℓ=>(hst ℓ hℓ).1)
  have hfiber: ∀ d∈ D, let m:=((L.filter (fun ℓ => ℓ≤ Y)).filter (fun ℓ => f ℓ= d)).card; m≤ Y/(6*d)+4∧ (¬ 5 ∣ d→ m≤ 2*Y/(15*d)+7)∧ 7*m≤ d+6∧ 15*m≤ 2*d+17∧ 8*m≤ d+13∧ (483≤ d→ 29*m≤ 2*d+1)∧ (1031≤ d→ 33*m≤ 2*d+1)∧ (2184≤ d→ 37*m≤ 2*d+1)∧ (4599≤ d→ 41*m≤ 2*d+1)∧ (9636≤ d→ 45*m≤ 2*d+1)∧ (20109≤ d→ 49*m≤ 2*d+1)∧ (41828≤ d→ 53*m≤ 2*d+1)∧ (86755≤ d→ 57*m≤ 2*d+1)∧ (179495≤ d→ 61*m≤ 2*d+1)∧ (370574≤ d→ 65*m≤ 2*d+1)∧ (763613≤ d→ 69*m≤ 2*d+1)∧ (1570869≤ d→ 73*m≤ 2*d+1)∧ (6618827≤ d→ 81*m≤ 2*d+1) :=
    fun d hd=>⟨hspace d hd,hspace5 d hd,hf7 d hd,hf15 d hd,hf8 d hd,
      hq29 d hd,hq33 d hd,hq37 d hd,hq41 d hd,hq45 d hd,hq49 d hd,hq53 d hd,
      hq57 d hd,hq61 d hd,hq65 d hd,hq69 d hd,hq73 d hd,hq81 d hd⟩
  have htau5b := Tau5 t B ht h6t5 D hD
  exact ⟨D,f,hD,hfD,hfiber,hlarge,hcardb,htau4,htau5,htau9,htau17,htau39,
    htau5b,hsum,by
    intro w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF hw
      hw5d hs12 hs23 hs34 hs45 hs56 hs67 hs78
      hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
      hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
    exact htrade w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8
      F hF hw
      (WBgen ((8*B+11)/25) w5 (D.filter (fun d=>5∣d)).card
        htau5b.1 htau5b.2.1 htau5b.2.2.1 htau5b.2.2.2.1 htau5b.2.2.2.2 hw5d)
      hs12 hs23 hs34 hs45 hs56 hs67 hs78
      hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
      hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8⟩

theorem Conjectures.ArxivProblems.EvenBandBlockingSetModFiveTauCapTradeoffBound : (∀ t B: ℕ, ∀ L: Finset ℕ, 0 < t→ 2 ^ (6 * t)≤ 2 * 3 ^ (B + 1) + 1→ L= (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ∧ ℓ ≠ 3∧ ℓ ≠ 11∧ ℓ≤ 2 * 3 ^ B + 1)→ (∀ ℓ∈ L, 43≤ ℓ∧ (ℓ % 24= 1 ∨ ℓ % 24= 11 ∨ ℓ % 24= 17 ∨ ℓ % 24= 19)∧ ∃ d: ℕ, 7≤ d∧ d ∣ 6 * t - 1∧ ¬ 3 ∣ d∧ Odd d∧ ℓ ∣ 2 ^ d + 1∧ 2 * d ∣ ℓ - 1∧ 2 * d + 1≤ ℓ)∧ 6 * t - 1≤ 2 * B + 2∧ 5 * (6 * t - 1)≤ 8 * B + 11∧ (∏ ℓ∈ L, ℓ)≤ 3 ^ B∧ ∀ Y: ℕ, ∃ D: Finset ℕ, ∃ f: ℕ→ ℕ, D= (6 * t - 1).divisors.filter (fun d => 7≤ d∧ ¬ 3 ∣ d∧ Odd d)∧ (∀ ℓ∈ L, f ℓ∈ D∧ ℓ ∣ 2 ^ (f ℓ) + 1∧ 2 * f ℓ ∣ ℓ - 1)∧ (∀ d∈ D, let m:=((L.filter (fun ℓ => ℓ≤ Y)).filter (fun ℓ => f ℓ= d)).card; m≤ Y/(6*d)+4∧ (¬ 5 ∣ d→ m≤ 2*Y/(15*d)+7)∧ 7*m≤ d+6∧ 15*m≤ 2*d+17∧ 8*m≤ d+13∧ (483≤ d→ 29*m≤ 2*d+1)∧ (1031≤ d→ 33*m≤ 2*d+1)∧ (2184≤ d→ 37*m≤ 2*d+1)∧ (4599≤ d→ 41*m≤ 2*d+1)∧ (9636≤ d→ 45*m≤ 2*d+1)∧ (20109≤ d→ 49*m≤ 2*d+1)∧ (41828≤ d→ 53*m≤ 2*d+1)∧ (86755≤ d→ 57*m≤ 2*d+1)∧ (179495≤ d→ 61*m≤ 2*d+1)∧ (370574≤ d→ 65*m≤ 2*d+1)∧ (763613≤ d→ 69*m≤ 2*d+1)∧ (1570869≤ d→ 73*m≤ 2*d+1)∧ (6618827≤ d→ 81*m≤ 2*d+1))∧ (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card≤ 3 ^ B∧ D.card≤ 2 * (Nat.sqrt (6 * t - 1) / 3) + 1∧ (D.card + 1) ^ 4 * 50≤ 663 * ((8 * B + 11) / 5)∧ (D.card + 1) ^ 5 * 10≤ 17343 * ((8 * B + 11) / 5)∧ (D.card + 1) ^ 9≤ 10600 * ((8 * B + 11) / 5) ^ 2∧ (D.card + 1) ^ 17≤ 1170320 * ((8 * B + 11) / 5) ^ 4∧ (D.card + 1) ^ 39≤ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8∧ (let n5:=(D.filter (fun d=>5∣d)).card; (n5+1)^4*50≤ 663*((8*B+11)/25)∧ (n5+1)^5*10≤ 17343*((8*B+11)/25)∧ (n5+1)^9≤ 10600*((8*B+11)/25)^2∧ (n5+1)^17≤ 1170320*((8*B+11)/25)^4∧ (n5+1)^39≤ 110172446671147734642461*((8*B+11)/25)^8)∧ ((L.filter (fun ℓ => ℓ≤ Y)).card≤ ∑ d∈ D, min (min (Y / (6 * d) + 4) (if 5 ∣ d then Nat.sqrt (Y / 42) + 5 else min (Nat.sqrt (Y / 42) + 5) (min (2 * Y / (15 * d) + 7) (Nat.sqrt (2 * Y / 105) + 5)))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) (min ((d + 13) / 8) (min (max ((2 * d + 1) / 29) 61) (min (max ((2 * d + 1) / 33) 71) (min (max ((2 * d + 1) / 37) 132) (min (max ((2 * d + 1) / 41) 248) (min (max ((2 * d + 1) / 45) 470) (min (max ((2 * d + 1) / 49) 893) (min (max ((2 * d + 1) / 53) 1707) (min (max ((2 * d + 1) / 57) 3273) (min (max ((2 * d + 1) / 61) 6298) (min (max ((2 * d + 1) / 65) 12149) (min (max ((2 * d + 1) / 69) 23495) (min (max ((2 * d + 1) / 73) 45532) (max ((2 * d + 1) / 81) 181337)))))))))))))))))∧ (∀ w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ, ∀ F: ℕ→ ℕ, (∀ s: ℕ, F s= (let c:=min (Nat.sqrt (4*s^2/21)+5) (min (max 61 (Nat.sqrt (8*s^2/87)+5)) (min (max 71 (Nat.sqrt (8*s^2/99)+5)) (min (max 132 (Nat.sqrt (8*s^2/111)+5)) (min (max 248 (Nat.sqrt (8*s^2/123)+5)) (min (max 470 (Nat.sqrt (8*s^2/135)+5)) (min (max 893 (Nat.sqrt (8*s^2/147)+5)) (min (max 1707 (Nat.sqrt (8*s^2/159)+5)) (min (max 3273 (Nat.sqrt (8*s^2/171)+5)) (min (max 6298 (Nat.sqrt (8*s^2/183)+5)) (min (max 12149 (Nat.sqrt (8*s^2/195)+5)) (min (max 23495 (Nat.sqrt (8*s^2/207)+5)) (min (max 45532 (Nat.sqrt (8*s^2/219)+5)) (max 181337 (Nat.sqrt (8*s^2/243)+5))))))))))))));let e:=min (Nat.sqrt (5*s^2/21)+5) (min (max 61 (Nat.sqrt (10*s^2/87)+5)) (min (max 71 (Nat.sqrt (10*s^2/99)+5)) (min (max 132 (Nat.sqrt (10*s^2/111)+5)) (min (max 248 (Nat.sqrt (10*s^2/123)+5)) (min (max 470 (Nat.sqrt (10*s^2/135)+5)) (min (max 893 (Nat.sqrt (10*s^2/147)+5)) (min (max 1707 (Nat.sqrt (10*s^2/159)+5)) (min (max 3273 (Nat.sqrt (10*s^2/171)+5)) (min (max 6298 (Nat.sqrt (10*s^2/183)+5)) (min (max 12149 (Nat.sqrt (10*s^2/195)+5)) (min (max 23495 (Nat.sqrt (10*s^2/207)+5)) (min (max 45532 (Nat.sqrt (10*s^2/219)+5)) (max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))));(w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (min (max ((2*(5*s)+1)/65) 12149) (min (max ((2*(5*s)+1)/69) 23495) (min (max ((2*(5*s)+1)/73) 45532) (max ((2*(5*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (min (max ((2*(7*s)+1)/65) 12149) (min (max ((2*(7*s)+1)/69) 23495) (min (max ((2*(7*s)+1)/73) 45532) (max ((2*(7*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (min (max ((2*(10*s)+1)/65) 12149) (min (max ((2*(10*s)+1)/69) 23495) (min (max ((2*(10*s)+1)/73) 45532) (max ((2*(10*s)+1)/81) 181337)))))))))))))) c+min w ((8*B+11)/(150*s)+1)*c+w5*(e-c)))→ 663 * ((8 * B + 11) / 5) < 50 * (w + 2) ^ 4 ∨ 17343 * ((8 * B + 11) / 5) < 10 * (w + 2) ^ 5 ∨ 10600 * ((8 * B + 11) / 5) ^ 2 < (w + 2) ^ 9 ∨ 1170320 * ((8 * B + 11) / 5) ^ 4 < (w + 2) ^ 17 ∨ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8 < (w + 2) ^ 39→ 663*((8*B+11)/25)<50*(w5+2)^4∨17343*((8*B+11)/25)<10*(w5+2)^5∨10600*((8*B+11)/25)^2<(w5+2)^9∨1170320*((8*B+11)/25)^4<(w5+2)^17∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39→ s1≤ s2→ s2≤ s3→ s3≤ s4→ s4≤ s5→ s5≤ s6→ s6≤ s7→ s7≤ s8→ k0≤ k1→ k1≤ k2→ k2≤ k3→ k3≤ k4→ k4≤ k5→ k5≤ k6→ k6≤ k7→ k7≤ k8→ 3 ^ k0≤ 43 ^ m→ 3 ^ k1≤ (10 * s1 ^ 2 + 1) ^ m→ 3 ^ k2≤ (10 * s2 ^ 2 + 1) ^ m→ 3 ^ k3≤ (10 * s3 ^ 2 + 1) ^ m→ 3 ^ k4≤ (10 * s4 ^ 2 + 1) ^ m→ 3 ^ k5≤ (10 * s5 ^ 2 + 1) ^ m→ 3 ^ k6≤ (10 * s6 ^ 2 + 1) ^ m→ 3 ^ k7≤ (10 * s7 ^ 2 + 1) ^ m→ 3 ^ k8≤ (10 * s8 ^ 2 + 1) ^ m→ (∑ ℓ∈ L, if ℓ≤ 10 * s1 ^ 2 then k0 else if ℓ≤ 10 * s2 ^ 2 then k1 else if ℓ≤ 10 * s3 ^ 2 then k2 else if ℓ≤ 10 * s4 ^ 2 then k3 else if ℓ≤ 10 * s5 ^ 2 then k4 else if ℓ≤ 10 * s6 ^ 2 then k5 else if ℓ≤ 10 * s7 ^ 2 then k6 else if ℓ≤ 10 * s8 ^ 2 then k7 else k8)≤ m * B∧ k8 * L.card≤ m * B + (k1 - k0) * F s1 + (k2 - k1) * F s2 + (k3 - k2) * F s3 + (k4 - k3) * F s4 + (k5 - k4) * F s5 + (k6 - k5) * F s6 + (k7 - k6) * F s7 + (k8 - k7) * F s8)) := by
  intro t B L ht hmax hL
  obtain ⟨hst,h6t,h6t5,hpl,hY⟩ :=
    Conjectures.ArxivProblems.EvenBandBlockingSetTripleThresholdCapTradeoffBound t B L ht hmax hL
  exact ⟨hst,h6t,h6t5,hpl,RY t B L ht hmax hL⟩
