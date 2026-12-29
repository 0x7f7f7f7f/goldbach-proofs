import Mathlib
import Conjectures.ArxivProblems.EvenBandBlockingSetModFiveTauCapTradeoffBound
open Finset Nat
def RC5S (s: ℕ): ℕ:=min (Nat.sqrt (4*s^2/21)+2) (min (max 61 (Nat.sqrt (8*s^2/87)+2)) (min (max 71 (Nat.sqrt (8*s^2/99)+2)) (min (max 132 (Nat.sqrt (8*s^2/111)+2)) (min (max 248 (Nat.sqrt (8*s^2/123)+2)) (min (max 470 (Nat.sqrt (8*s^2/135)+2)) (min (max 893 (Nat.sqrt (8*s^2/147)+2)) (min (max 1707 (Nat.sqrt (8*s^2/159)+2)) (min (max 3273 (Nat.sqrt (8*s^2/171)+2)) (min (max 6298 (Nat.sqrt (8*s^2/183)+2)) (min (max 12149 (Nat.sqrt (8*s^2/195)+2)) (min (max 23495 (Nat.sqrt (8*s^2/207)+2)) (min (max 45532 (Nat.sqrt (8*s^2/219)+2)) (max 181337 (Nat.sqrt (8*s^2/243)+2))))))))))))))
def RT5S (s d: ℕ): ℕ:=min (min (10*s^2/(6*d)+4) (min (Nat.sqrt (10*s^2/42)+5) (min (2*(10*s^2)/(15*d)+2) (Nat.sqrt (2*(10*s^2)/105)+2)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))))
def TDS (s d: ℕ): ℕ:=if 5∣d then RT s d else RT5S s d
def RPS (B w w5 s: ℕ): ℕ:=(w-min w ((8*B+11)/(75*s)+1))*min (SM 5 s) (RC5S s)+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (SM 7 s) (RC5S s)+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (SM 10 s) (RC5S s)+min w ((8*B+11)/(150*s)+1)*(RC5S s)+w5*(RC s-RC5S s)
theorem RPEqS: ∀ B w w5 s: ℕ,RPS B w w5 s=(let c:=min (Nat.sqrt (4*s^2/21)+2) (min (max 61 (Nat.sqrt (8*s^2/87)+2)) (min (max 71 (Nat.sqrt (8*s^2/99)+2)) (min (max 132 (Nat.sqrt (8*s^2/111)+2)) (min (max 248 (Nat.sqrt (8*s^2/123)+2)) (min (max 470 (Nat.sqrt (8*s^2/135)+2)) (min (max 893 (Nat.sqrt (8*s^2/147)+2)) (min (max 1707 (Nat.sqrt (8*s^2/159)+2)) (min (max 3273 (Nat.sqrt (8*s^2/171)+2)) (min (max 6298 (Nat.sqrt (8*s^2/183)+2)) (min (max 12149 (Nat.sqrt (8*s^2/195)+2)) (min (max 23495 (Nat.sqrt (8*s^2/207)+2)) (min (max 45532 (Nat.sqrt (8*s^2/219)+2)) (max 181337 (Nat.sqrt (8*s^2/243)+2))))))))))))));let e:=min (Nat.sqrt (5*s^2/21)+5) (min (max 61 (Nat.sqrt (10*s^2/87)+5)) (min (max 71 (Nat.sqrt (10*s^2/99)+5)) (min (max 132 (Nat.sqrt (10*s^2/111)+5)) (min (max 248 (Nat.sqrt (10*s^2/123)+5)) (min (max 470 (Nat.sqrt (10*s^2/135)+5)) (min (max 893 (Nat.sqrt (10*s^2/147)+5)) (min (max 1707 (Nat.sqrt (10*s^2/159)+5)) (min (max 3273 (Nat.sqrt (10*s^2/171)+5)) (min (max 6298 (Nat.sqrt (10*s^2/183)+5)) (min (max 12149 (Nat.sqrt (10*s^2/195)+5)) (min (max 23495 (Nat.sqrt (10*s^2/207)+5)) (min (max 45532 (Nat.sqrt (10*s^2/219)+5)) (max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))));(w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (min (max ((2*(5*s)+1)/65) 12149) (min (max ((2*(5*s)+1)/69) 23495) (min (max ((2*(5*s)+1)/73) 45532) (max ((2*(5*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (min (max ((2*(7*s)+1)/65) 12149) (min (max ((2*(7*s)+1)/69) 23495) (min (max ((2*(7*s)+1)/73) 45532) (max ((2*(7*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (min (max ((2*(10*s)+1)/65) 12149) (min (max ((2*(10*s)+1)/69) 23495) (min (max ((2*(10*s)+1)/73) 45532) (max ((2*(10*s)+1)/81) 181337)))))))))))))) c+min w ((8*B+11)/(150*s)+1)*c+w5*(e-c)):=fun B w w5 s=>rfl


abbrev SC (p d a: ℕ): Prop :=
  ((2*d*a+1) % 24 = 1 ∨ (2*d*a+1) % 24 = 11 ∨ (2*d*a+1) % 24 = 17
    ∨ (2*d*a+1) % 24 = 19) ∧ (2*d*a+1) % p ≠ 0

theorem SCshift: ∀ p d a q: ℕ, SC p d (a+12*p*q) ↔ SC p d a := by
  intro p d a q
  have e24: (2*d*(a+12*p*q)+1) % 24 = (2*d*a+1) % 24 := by
    have e: 2*d*(a+12*p*q)+1 = (2*d*a+1)+24*(d*p*q) := by ring
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _
  have ep: (2*d*(a+12*p*q)+1) % p = (2*d*a+1) % p := by
    have e: 2*d*(a+12*p*q)+1 = (2*d*a+1)+p*(24*d*q) := by ring
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _
  show (((2*d*(a+12*p*q)+1) % 24 = 1 ∨ (2*d*(a+12*p*q)+1) % 24 = 11
      ∨ (2*d*(a+12*p*q)+1) % 24 = 17 ∨ (2*d*(a+12*p*q)+1) % 24 = 19)
      ∧ (2*d*(a+12*p*q)+1) % p ≠ 0)
    ↔ (((2*d*a+1) % 24 = 1 ∨ (2*d*a+1) % 24 = 11 ∨ (2*d*a+1) % 24 = 17
      ∨ (2*d*a+1) % 24 = 19) ∧ (2*d*a+1) % p ≠ 0)
  rw [e24,ep]

theorem SCmodd: ∀ p d a: ℕ, SC p d a ↔ SC p (d % (12*p)) a := by
  intro p d a
  have hd: d = d % (12*p) + 12*p*(d/(12*p)) := by
    have h := Nat.mod_add_div d (12*p)
    omega
  have e24: (2*d*a+1) % 24 = (2*(d % (12*p))*a+1) % 24 := by
    have e: 2*d*a+1 = (2*(d % (12*p))*a+1)+24*(a*p*(d/(12*p))) := by
      nth_rewrite 1 [hd]
      ring
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _
  have ep: (2*d*a+1) % p = (2*(d % (12*p))*a+1) % p := by
    have e: 2*d*a+1 = (2*(d % (12*p))*a+1)+p*(24*a*(d/(12*p))) := by
      nth_rewrite 1 [hd]
      ring
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _
  show (((2*d*a+1) % 24 = 1 ∨ (2*d*a+1) % 24 = 11 ∨ (2*d*a+1) % 24 = 17
      ∨ (2*d*a+1) % 24 = 19) ∧ (2*d*a+1) % p ≠ 0)
    ↔ (((2*(d % (12*p))*a+1) % 24 = 1 ∨ (2*(d % (12*p))*a+1) % 24 = 11
      ∨ (2*(d % (12*p))*a+1) % 24 = 17 ∨ (2*(d % (12*p))*a+1) % 24 = 19)
      ∧ (2*(d % (12*p))*a+1) % p ≠ 0)
  rw [e24,ep]

theorem SharpCount: ∀ (p num den d: ℕ) (S: Finset ℕ) (K: ℕ),
    0 < p → Odd d → ¬ 3 ∣ d → ¬ p ∣ d →
    (∀ k ∈ S, 1 ≤ k ∧ k ≤ K ∧ SC p d k) →
    (∀ e: ℕ, e < 12*p → e % 2 = 1 → e % 3 ≠ 0 → e % p ≠ 0 →
      ((Finset.range (12*p)).filter (fun a => SC p e (a+1))).card
        ≤ num*(12*p)/den
      ∧ ∀ r: ℕ, r < 12*p →
        ((Finset.Icc 1 r).filter (fun a => SC p e a)).card ≤ num*r/den+2) →
    (∀ q r: ℕ, q*(num*(12*p)/den)+num*r/den ≤ num*(12*p*q+r)/den) →
    S.card ≤ num*K/den+2 := by
  intro p num den d S K hp hodd h3 hpd hS hfin hdiv
  obtain ⟨q,r,hK,hrM⟩: ∃ q r: ℕ, K = 12*p*q+r ∧ r < 12*p :=
    ⟨K/(12*p), K % (12*p), by
      have h := Nat.mod_add_div K (12*p)
      omega, Nat.mod_lt K (by omega)⟩
  have hd2: d % 2 = 1 := by
    rcases hodd with ⟨k,hk⟩
    omega
  have he := hfin (d % (12*p)) (Nat.mod_lt d (by omega))
    (by rw [Nat.mod_mod_of_dvd d (show 2 ∣ 12*p from ⟨6*p, by ring⟩)]
        exact hd2)
    (by rw [Nat.mod_mod_of_dvd d (show 3 ∣ 12*p from ⟨4*p, by ring⟩)]
        intro h
        exact h3 (Nat.dvd_of_mod_eq_zero h))
    (by rw [Nat.mod_mod_of_dvd d (show p ∣ 12*p from ⟨12, by ring⟩)]
        intro h
        exact hpd (Nat.dvd_of_mod_eq_zero h))
  have hsplit: S.card = (S.filter (fun k => k ≤ 12*p*q)).card
      + (S.filter (fun k => ¬ k ≤ 12*p*q)).card :=
    (Finset.card_filter_add_card_filter_not (fun k => k ≤ 12*p*q)).symm
  have hA: ((Finset.range (12*p)).filter (fun a => SC p d (a+1))).card
      ≤ num*(12*p)/den := by
    have hEq: (Finset.range (12*p)).filter (fun a => SC p d (a+1))
        = (Finset.range (12*p)).filter (fun a => SC p (d % (12*p)) (a+1)) := by
      apply Finset.filter_congr
      intro a _
      exact SCmodd p d (a+1)
    rw [hEq]
    exact he.1
  have h1: (S.filter (fun k => k ≤ 12*p*q)).card
      ≤ q*(num*(12*p)/den) := by
    have h := Finset.card_le_card_of_injOn
      (fun k => ((k-1)/(12*p), (k-1) % (12*p)))
      (s := S.filter (fun k => k ≤ 12*p*q))
      (t := Finset.range q ×ˢ
        (Finset.range (12*p)).filter (fun a => SC p d (a+1))) (by
        intro k hk
        have hkS := (Finset.mem_filter.mp hk).1
        have hkq := (Finset.mem_filter.mp hk).2
        obtain ⟨hk1,hkK,hkcond⟩ := hS k hkS
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 12*p),
            show q*(12*p) = 12*p*q by ring]
          omega
        · refine Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt (k-1) (by omega)), ?_⟩
          have e: k = ((k-1) % (12*p)+1)+12*p*((k-1)/(12*p)) := by
            have h2 := Nat.mod_add_div (k-1) (12*p)
            omega
          rw [e] at hkcond
          exact (SCshift p d ((k-1) % (12*p)+1) ((k-1)/(12*p))).mp hkcond) (by
        intro k hk k' hk' heq
        have hkS := (Finset.mem_filter.mp hk).1
        have hk'S := (Finset.mem_filter.mp hk').1
        obtain ⟨hk1,hkK,hkcond⟩ := hS k hkS
        obtain ⟨hk'1,hk'K,hk'cond⟩ := hS k' hk'S
        simp only [Prod.mk.injEq] at heq
        have e1 := Nat.mod_add_div (k-1) (12*p)
        have e2 := Nat.mod_add_div (k'-1) (12*p)
        rw [heq.1,heq.2] at e1
        omega)
    rw [Finset.card_product,Finset.card_range] at h
    calc (S.filter (fun k => k ≤ 12*p*q)).card
        ≤ q*((Finset.range (12*p)).filter (fun a => SC p d (a+1))).card := h
      _ ≤ q*(num*(12*p)/den) := Nat.mul_le_mul_left q hA
  have h2: (S.filter (fun k => ¬ k ≤ 12*p*q)).card ≤ num*r/den+2 := by
    have h := Finset.card_le_card_of_injOn (fun k => k-12*p*q)
      (s := S.filter (fun k => ¬ k ≤ 12*p*q))
      (t := (Finset.Icc 1 r).filter (fun a => SC p d a)) (by
        intro k hk
        have hkS := (Finset.mem_filter.mp hk).1
        have hkq := (Finset.mem_filter.mp hk).2
        obtain ⟨hk1,hkK,hkcond⟩ := hS k hkS
        have hle1: 1+12*p*q ≤ k := by omega
        have hle2: k ≤ r+12*p*q := by
          rw [hK] at hkK
          omega
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.le_sub_of_add_le hle1, Nat.sub_le_of_le_add hle2⟩, ?_⟩
        have e: k = (k-12*p*q)+12*p*q := by omega
        rw [e] at hkcond
        exact (SCshift p d (k-12*p*q) q).mp hkcond) (by
        intro k hk k' hk' heq
        have hkS := (Finset.mem_filter.mp hk).1
        have hk'S := (Finset.mem_filter.mp hk').1
        have hkq := (Finset.mem_filter.mp hk).2
        have hk'q := (Finset.mem_filter.mp hk').2
        change k-12*p*q = k'-12*p*q at heq
        omega)
    have hEq: (Finset.Icc 1 r).filter (fun a => SC p d a)
        = (Finset.Icc 1 r).filter (fun a => SC p (d % (12*p)) a) := by
      apply Finset.filter_congr
      intro a _
      exact SCmodd p d a
    calc (S.filter (fun k => ¬ k ≤ 12*p*q)).card
        ≤ ((Finset.Icc 1 r).filter (fun a => SC p d a)).card := h
      _ = ((Finset.Icc 1 r).filter (fun a => SC p (d % (12*p)) a)).card := by
          rw [hEq]
      _ ≤ num*r/den+2 := he.2 r hrM
  calc S.card = (S.filter (fun k => k ≤ 12*p*q)).card
        + (S.filter (fun k => ¬ k ≤ 12*p*q)).card := hsplit
    _ ≤ q*(num*(12*p)/den)+(num*r/den+2) := Nat.add_le_add h1 h2
    _ ≤ num*K/den+2 := by
        have h3 := hdiv q r
        rw [hK]
        omega

theorem Fin5: ∀ e: ℕ, e < 60 → e % 2 = 1 → e % 3 ≠ 0 → e % 5 ≠ 0 →
    ((Finset.range 60).filter (fun a => SC 5 e (a+1))).card ≤ 16
    ∧ ∀ r: ℕ, r < 60 →
      ((Finset.Icc 1 r).filter (fun a => SC 5 e a)).card ≤ 4*r/15+2 := by
  decide

theorem Fin7: ∀ e: ℕ, e < 84 → e % 2 = 1 → e % 3 ≠ 0 → e % 7 ≠ 0 →
    ((Finset.range 84).filter (fun a => SC 7 e (a+1))).card ≤ 24
    ∧ ∀ r: ℕ, r < 84 →
      ((Finset.Icc 1 r).filter (fun a => SC 7 e a)).card ≤ 2*r/7+2 := by
  decide +kernel

theorem SharpSpaceGen: ∀ (p num den numY denY: ℕ) (L: Finset ℕ)
    (f: ℕ → ℕ) (Y d: ℕ),
    (∀ ℓ ∈ L, 43 ≤ ℓ) →
    (∀ ℓ ∈ L, ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) →
    (∀ ℓ ∈ L, ℓ % p ≠ 0) →
    (∀ ℓ ∈ L, f ℓ = d → 2*d ∣ ℓ-1) → Odd d →
    (∀ (S: Finset ℕ) (K: ℕ), (∀ k ∈ S, 1 ≤ k ∧ k ≤ K ∧ SC p d k) →
      S.card ≤ num*K/den+2) →
    num*(Y/(2*d))/den ≤ numY*Y/(denY*d) →
    ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card
      ≤ numY*Y/(denY*d)+2 := by
  intro p num den numY denY L f Y d h43 hmod hmodp hdvd hodd hcount hdivY
  have hdpos: 0 < d := by
    rcases hodd with ⟨k,hk⟩
    omega
  set S := (L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d) with hS
  set T := S.image (fun ℓ => (ℓ-1)/(2*d)) with hT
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
      rw [hk]
      exact Nat.mul_div_cancel_left k (by omega)
    have hk'div: (ℓ'-1)/(2*d) = k' := by
      rw [hk']
      exact Nat.mul_div_cancel_left k' (by omega)
    change (ℓ-1)/(2*d) = (ℓ'-1)/(2*d) at heq
    rw [hkdiv,hk'div] at heq
    have hℓeq: ℓ = 2*d*k+1 := by omega
    have hℓ'eq: ℓ' = 2*d*k'+1 := by omega
    rw [heq] at hℓeq
    omega
  have hTprop: ∀ k ∈ T, 1 ≤ k ∧ k ≤ Y/(2*d) ∧ SC p d k := by
    intro k hk
    obtain ⟨ℓ,hℓ,hkℓ⟩ := Finset.mem_image.mp hk
    have hℓL: ℓ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1
    have hℓY: ℓ ≤ Y := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2
    have hℓf: f ℓ = d := (Finset.mem_filter.mp hℓ).2
    obtain ⟨k0,hk0⟩ := hdvd ℓ hℓL hℓf
    have hℓ43 := h43 ℓ hℓL
    have hkdiv: (ℓ-1)/(2*d) = k0 := by
      rw [hk0]
      exact Nat.mul_div_cancel_left k0 (by omega)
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
    · have e: 2*d*k0+1 = ℓ := by omega
      show (((2*d*k0+1) % 24 = 1 ∨ (2*d*k0+1) % 24 = 11
          ∨ (2*d*k0+1) % 24 = 17 ∨ (2*d*k0+1) % 24 = 19)
          ∧ (2*d*k0+1) % p ≠ 0)
      rw [e]
      exact ⟨hmod ℓ hℓL,hmodp ℓ hℓL⟩
  have hle := hcount T (Y/(2*d)) hTprop
  omega

theorem SharpSpace5: ∀ (L: Finset ℕ) (f: ℕ → ℕ) (Y d: ℕ),
    (∀ ℓ ∈ L, 43 ≤ ℓ) →
    (∀ ℓ ∈ L, ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) →
    (∀ ℓ ∈ L, ℓ % 5 ≠ 0) →
    (∀ ℓ ∈ L, f ℓ = d → 2*d ∣ ℓ-1) → Odd d → ¬ 3 ∣ d → ¬ 5 ∣ d →
    ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card
      ≤ 2*Y/(15*d)+2 := by
  intro L f Y d h43 hmod hmod5 hdvd hodd h3 h5
  refine SharpSpaceGen 5 4 15 2 15 L f Y d h43 hmod hmod5 hdvd hodd ?_ ?_
  · intro S K hS
    refine SharpCount 5 4 15 d S K (by norm_num) hodd h3 h5 hS ?_ ?_
    · intro e he he2 he3 he5
      have h := Fin5 e (by omega) he2 he3 he5
      refine ⟨h.1,fun r hr => h.2 r (by omega)⟩
    · intro q r
      omega
  · have hdpos: 0 < d := by
      rcases hodd with ⟨k,hk⟩
      omega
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

theorem SharpSpace7: ∀ (L: Finset ℕ) (f: ℕ → ℕ) (Y d: ℕ),
    (∀ ℓ ∈ L, 43 ≤ ℓ) →
    (∀ ℓ ∈ L, ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) →
    (∀ ℓ ∈ L, ℓ % 7 ≠ 0) →
    (∀ ℓ ∈ L, f ℓ = d → 2*d ∣ ℓ-1) → Odd d → ¬ 3 ∣ d → ¬ 7 ∣ d →
    ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card
      ≤ Y/(7*d)+2 := by
  intro L f Y d h43 hmod hmod7 hdvd hodd h3 h7
  refine le_trans (SharpSpaceGen 7 2 7 1 7 L f Y d h43 hmod hmod7 hdvd hodd ?_ ?_) (by simp)
  · intro S K hS
    refine SharpCount 7 2 7 d S K (by norm_num) hodd h3 h7 hS ?_ ?_
    · intro e he he2 he3 he7
      have h := Fin7 e (by omega) he2 he3 he7
      refine ⟨h.1,fun r hr => h.2 r (by omega)⟩
    · intro q r
      omega
  · have hdpos: 0 < d := by
      rcases hodd with ⟨k,hk⟩
      omega
    show 2*(Y/(2*d))/7 ≤ 1*Y/(7*d)
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 7*d)]
    have h1: (Y/(2*d))*(2*d) ≤ Y := Nat.div_mul_le_self Y (2*d)
    have h2: (2*(Y/(2*d))/7)*7 ≤ 2*(Y/(2*d)) :=
      Nat.div_mul_le_self (2*(Y/(2*d))) 7
    have e1: (2*(Y/(2*d))/7)*(7*d) = ((2*(Y/(2*d))/7)*7)*d := by ring
    have e2: (2*(Y/(2*d)))*d = (Y/(2*d))*(2*d) := by ring
    calc (2*(Y/(2*d))/7)*(7*d) = ((2*(Y/(2*d))/7)*7)*d := e1
      _ ≤ (2*(Y/(2*d)))*d := Nat.mul_le_mul_right d h2
      _ = (Y/(2*d))*(2*d) := e2
      _ ≤ Y := h1
      _ = 1*Y := by ring

theorem M5SlopeS: ∀ (Y d u: ℕ), u ≤ 2*Y/(15*d)+2 →
    7*u ≤ d+6 → u ≤ Nat.sqrt (2*Y/105)+2 := by
  intro Y d u hsp hsl
  by_cases hu: u ≤ 2
  · omega
  obtain ⟨n,hn⟩: ∃ n, u = 2+n := ⟨u-2,by omega⟩
  subst hn
  have hdpos: 0 < d := by omega
  have h1: n*(15*d) ≤ 2*Y :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 15*d)).mp (by omega)
  have h2 := Nat.mul_le_mul_left n (show 7*n+8 ≤ d by omega)
  have hkey: 105*(n*n) ≤ 2*Y := by nlinarith [h1,h2]
  have h8: n*n ≤ 2*Y/105 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 105)]
    nlinarith [hkey]
  have h9: n ≤ Nat.sqrt (2*Y/105) := by
    rw [Nat.le_sqrt]
    exact h8
  omega

theorem M7SlopeS: ∀ (Y d u: ℕ), u ≤ Y/(7*d)+2 →
    7*u ≤ d+6 → u ≤ Nat.sqrt (Y/49)+2 := by
  intro Y d u hsp hsl
  by_cases hu: u ≤ 2
  · omega
  obtain ⟨n,hn⟩: ∃ n, u = 2+n := ⟨u-2,by omega⟩
  subst hn
  have hdpos: 0 < d := by omega
  have h1: n*(7*d) ≤ Y :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 7*d)).mp (by omega)
  have h2 := Nat.mul_le_mul_left n (show 7*n+8 ≤ d by omega)
  have hkey: 49*(n*n) ≤ Y := by nlinarith [h1,h2]
  have h8: n*n ≤ Y/49 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 49)]
    nlinarith [hkey]
  have h9: n ≤ Nat.sqrt (Y/49) := by
    rw [Nat.le_sqrt]
    exact h8
  omega

theorem M5RungS: ∀ (s d u q c: ℕ), 1 ≤ q → 8 ≤ c →
    u ≤ 2*(10*s^2)/(15*d)+2 →
    u ≤ max ((2*d+1)/q) c → u ≤ max c (Nat.sqrt (8*s^2/(3*q))+2) := by
  intro s d u q c hq hc hsp hr
  by_cases hcu: u ≤ c
  · exact le_max_of_le_left hcu
  have hqd: u ≤ (2*d+1)/q := by
    rcases le_max_iff.mp hr with h|h
    · exact h
    · omega
  obtain ⟨n,hn⟩: ∃ n, u = 2+n := ⟨u-2,by omega⟩
  subst hn
  have hdpos: 0 < d := by
    by_contra h
    interval_cases d
    simp at hsp
    omega
  have hnle: n ≤ 2*(10*s^2)/(15*d) :=
    Nat.le_of_add_le_add_right (show n+2 ≤ 2*(10*s^2)/(15*d)+2 by omega)
  have h2: n*(15*d) ≤ 2*(10*s^2) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 15*d)).mp hnle
  have hqd2: (2+n)*q ≤ 2*d+1 :=
    (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hqd
  have h3 := Nat.mul_le_mul_left (15*n) hqd2
  have hkey: 3*q*(n*n) ≤ 8*s^2 := by nlinarith [h2,h3,hq]
  have h8: n*n ≤ 8*s^2/(3*q) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 3*q)]
    nlinarith [hkey]
  have h9: n ≤ Nat.sqrt (8*s^2/(3*q)) := by
    rw [Nat.le_sqrt]
    exact h8
  exact le_max_of_le_right (by omega)

theorem TauGen: ∀ p t B: ℕ, 0 < p → 0 < t → 5*(6*t-1) ≤ 8*B+11 →
    ∀ D: Finset ℕ,
    D = (6*t-1).divisors.filter (fun d => 7 ≤ d ∧ ¬ 3 ∣ d ∧ Odd d) →
    (let n := (D.filter (fun d => p ∣ d)).card;
      n^4*50 ≤ 663*((8*B+11)/(5*p)) ∧ n^5*10 ≤ 17343*((8*B+11)/(5*p))
      ∧ n^9 ≤ 10600*((8*B+11)/(5*p))^2
      ∧ n^17 ≤ 1170320*((8*B+11)/(5*p))^4
      ∧ n^39 ≤ 110172446671147734642461*((8*B+11)/(5*p))^8) := by
  intro p t B hp ht hB D hD
  have hDp: ∀ d ∈ D, 7 ≤ d ∧ d ∣ 6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d := by
    intro d hd
    rw [hD] at hd
    have hd2 := Finset.mem_filter.mp hd
    have hdvd: d ∣ 6*t-1 := by
      have hne: 6*t-1 ≠ 0 := by omega
      exact (Nat.mem_divisors.mp hd2.1).1
    exact ⟨hd2.2.1,hdvd,hd2.2.2.1,hd2.2.2.2⟩
  show (D.filter (fun d => p ∣ d)).card^4*50 ≤ 663*((8*B+11)/(5*p))
    ∧ (D.filter (fun d => p ∣ d)).card^5*10 ≤ 17343*((8*B+11)/(5*p))
    ∧ (D.filter (fun d => p ∣ d)).card^9 ≤ 10600*((8*B+11)/(5*p))^2
    ∧ (D.filter (fun d => p ∣ d)).card^17 ≤ 1170320*((8*B+11)/(5*p))^4
    ∧ (D.filter (fun d => p ∣ d)).card^39
      ≤ 110172446671147734642461*((8*B+11)/(5*p))^8
  by_cases hpN: p ∣ 6*t-1
  · obtain ⟨N',hN'⟩ := hpN
    have hN'pos: 0 < N' := by
      by_contra h
      interval_cases N'
      simp at hN'
      omega
    have hN'X: N' ≤ (8*B+11)/(5*p) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 5*p)]
      have e: N'*(5*p) = 5*(6*t-1) := by
        rw [hN']
        ring
      omega
    have hcard: (D.filter (fun d => p ∣ d)).card ≤ N'.divisors.card := by
      have hsub: (D.filter (fun d => p ∣ d)).image (fun d => d/p)
          ⊆ N'.divisors := by
        intro e he
        obtain ⟨d,hd,hde⟩ := Finset.mem_image.mp he
        have hdD := (Finset.mem_filter.mp hd).1
        have hdp := (Finset.mem_filter.mp hd).2
        obtain ⟨hd7,hdvd,hd3,hdodd⟩ := hDp d hdD
        obtain ⟨e0,he0⟩ := hdp
        have hee: e = e0 := by
          rw [← hde,he0]
          exact Nat.mul_div_cancel_left e0 hp
        rw [hee,Nat.mem_divisors]
        refine ⟨?_,by omega⟩
        have hpp: p*e0 ∣ p*N' := by
          rw [← he0,← hN']
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hp).mp hpp
      have hcardimg: ((D.filter (fun d => p ∣ d)).image (fun d => d/p)).card
          = (D.filter (fun d => p ∣ d)).card := by
        apply Finset.card_image_of_injOn
        intro d hd d' hd' heq
        have hdp := (Finset.mem_filter.mp hd).2
        have hd'p := (Finset.mem_filter.mp hd').2
        obtain ⟨e,he⟩ := hdp
        obtain ⟨e',he'⟩ := hd'p
        have h1: d = p*(d/p) := by
          rw [he,Nat.mul_div_cancel_left e hp]
        have h2: d' = p*(d'/p) := by
          rw [he',Nat.mul_div_cancel_left e' hp]
        change d/p = d'/p at heq
        rw [h1,h2,heq]
      have hle := Finset.card_le_card hsub
      rw [hcardimg] at hle
      exact hle
    have h2N: ¬ 2 ∣ N' := by
      intro h
      obtain ⟨k,hk⟩ := h
      have h2d: 2 ∣ 6*t-1 := by
        rw [hN',hk]
        exact ⟨p*k,by ring⟩
      omega
    have h3N: ¬ 3 ∣ N' := by
      intro h
      obtain ⟨k,hk⟩ := h
      have h3d: 3 ∣ 6*t-1 := by
        rw [hN',hk]
        exact ⟨p*k,by ring⟩
      omega
    have ht4 := EBT4 N' hN'pos h2N h3N
    have ht5 := EBT5 N' hN'pos h2N h3N
    have ht9 := EBT9h N' hN'pos h2N h3N
    have ht17 := EBT17 N' hN'pos h2N h3N
    have ht39 := EBT39 N' hN'pos h2N h3N
    refine ⟨?_,?_,?_,?_,?_⟩
    · calc (D.filter (fun d => p ∣ d)).card^4*50
          ≤ N'.divisors.card^4*50 :=
            Nat.mul_le_mul_right 50 (Nat.pow_le_pow_left hcard 4)
        _ ≤ 663*N' := ht4
        _ ≤ 663*((8*B+11)/(5*p)) := Nat.mul_le_mul_left 663 hN'X
    · calc (D.filter (fun d => p ∣ d)).card^5*10
          ≤ N'.divisors.card^5*10 :=
            Nat.mul_le_mul_right 10 (Nat.pow_le_pow_left hcard 5)
        _ ≤ 17343*N' := ht5
        _ ≤ 17343*((8*B+11)/(5*p)) := Nat.mul_le_mul_left 17343 hN'X
    · calc (D.filter (fun d => p ∣ d)).card^9
          ≤ N'.divisors.card^9 := Nat.pow_le_pow_left hcard 9
        _ ≤ 10600*N'^2 := ht9
        _ ≤ 10600*((8*B+11)/(5*p))^2 :=
            Nat.mul_le_mul_left 10600 (Nat.pow_le_pow_left hN'X 2)
    · calc (D.filter (fun d => p ∣ d)).card^17
          ≤ N'.divisors.card^17 := Nat.pow_le_pow_left hcard 17
        _ ≤ 1170320*N'^4 := ht17
        _ ≤ 1170320*((8*B+11)/(5*p))^4 :=
            Nat.mul_le_mul_left 1170320 (Nat.pow_le_pow_left hN'X 4)
    · calc (D.filter (fun d => p ∣ d)).card^39
          ≤ N'.divisors.card^39 := Nat.pow_le_pow_left hcard 39
        _ ≤ 110172446671147734642461*N'^8 := ht39
        _ ≤ 110172446671147734642461*((8*B+11)/(5*p))^8 :=
            Nat.mul_le_mul_left 110172446671147734642461
              (Nat.pow_le_pow_left hN'X 8)
  · have hempty: (D.filter (fun d => p ∣ d)).card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      have hdD := (Finset.mem_filter.mp hd).1
      have hdp := (Finset.mem_filter.mp hd).2
      obtain ⟨hd7,hdvd,hd3,hdodd⟩ := hDp d hdD
      exact hpN (dvd_trans hdp hdvd)
    rw [hempty]
    refine ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem RTC5S: ∀ s d u: ℕ,u ≤ 10*s^2/(6*d)+4 → u ≤ 2*(10*s^2)/(15*d)+2 → u ≤ (d+6)/7 → u ≤ max ((2*d+1)/29) 61 → u ≤ max ((2*d+1)/33) 71 → u ≤ max ((2*d+1)/37) 132 → u ≤ max ((2*d+1)/41) 248 → u ≤ max ((2*d+1)/45) 470 → u ≤ max ((2*d+1)/49) 893 → u ≤ max ((2*d+1)/53) 1707 → u ≤ max ((2*d+1)/57) 3273 → u ≤ max ((2*d+1)/61) 6298 → u ≤ max ((2*d+1)/65) 12149 → u ≤ max ((2*d+1)/69) 23495 → u ≤ max ((2*d+1)/73) 45532 → u ≤ max ((2*d+1)/81) 181337 → u ≤ RC5S s:= by
  intro s d u hsp hsp5 hsl h29 h33 h37 h41 h45 h49 h53 h57 h61 h65 h69 h73 h81
  show u ≤ (min (Nat.sqrt (4*s^2/21)+2) (min (max 61 (Nat.sqrt (8*s^2/87)+2)) (min (max 71 (Nat.sqrt (8*s^2/99)+2)) (min (max 132 (Nat.sqrt (8*s^2/111)+2)) (min (max 248 (Nat.sqrt (8*s^2/123)+2)) (min (max 470 (Nat.sqrt (8*s^2/135)+2)) (min (max 893 (Nat.sqrt (8*s^2/147)+2)) (min (max 1707 (Nat.sqrt (8*s^2/159)+2)) (min (max 3273 (Nat.sqrt (8*s^2/171)+2)) (min (max 6298 (Nat.sqrt (8*s^2/183)+2)) (min (max 12149 (Nat.sqrt (8*s^2/195)+2)) (min (max 23495 (Nat.sqrt (8*s^2/207)+2)) (min (max 45532 (Nat.sqrt (8*s^2/219)+2)) (max 181337 (Nat.sqrt (8*s^2/243)+2)))))))))))))))
  have hslope: u ≤ Nat.sqrt (4*s^2/21)+2 := by
    have h := M5SlopeS (10*s^2) d u hsp5 (by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 7)).mp hsl
      omega)
    have e: 2*(10*s^2)/105 = 4*s^2/21 := by
      have hx: ∀ x: ℕ,(2*(10*x))/105 = (4*x)/21 := by intro x; omega
      exact hx (s^2)
    rwa [e] at h
  exact le_min hslope (le_min (M5RungS s d u 29 61 (by norm_num) (by norm_num) hsp5 h29) (le_min (M5RungS s d u 33 71 (by norm_num) (by norm_num) hsp5 h33) (le_min (M5RungS s d u 37 132 (by norm_num) (by norm_num) hsp5 h37) (le_min (M5RungS s d u 41 248 (by norm_num) (by norm_num) hsp5 h41) (le_min (M5RungS s d u 45 470 (by norm_num) (by norm_num) hsp5 h45) (le_min (M5RungS s d u 49 893 (by norm_num) (by norm_num) hsp5 h49) (le_min (M5RungS s d u 53 1707 (by norm_num) (by norm_num) hsp5 h53) (le_min (M5RungS s d u 57 3273 (by norm_num) (by norm_num) hsp5 h57) (le_min (M5RungS s d u 61 6298 (by norm_num) (by norm_num) hsp5 h61) (le_min (M5RungS s d u 65 12149 (by norm_num) (by norm_num) hsp5 h65) (le_min (M5RungS s d u 69 23495 (by norm_num) (by norm_num) hsp5 h69) (le_min (M5RungS s d u 73 45532 (by norm_num) (by norm_num) hsp5 h73) ((M5RungS s d u 81 181337 (by norm_num) (by norm_num) hsp5 h81))))))))))))))


theorem TDleRCS: ∀ s d: ℕ,TDS s d ≤ RC s := by
  intro s d
  by_cases h5: 5∣d
  · rw [TDS,if_pos h5]
    show RT s d ≤ RC s
    show (min (min (10*s^2/(6*d)+4) (Nat.sqrt (10*s^2/42)+5)) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))))) ≤ RC s
    exact RTC s d _ (EBL _ _ _ (min_le_left _ _)) (EBR _ _ _ (min_le_left _ _)) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_right _ _))))))))))))))))
  · rw [TDS,if_neg h5]
    show RT5S s d ≤ RC s
    show (min (min (10*s^2/(6*d)+4) (min (Nat.sqrt (10*s^2/42)+5) (min (2*(10*s^2)/(15*d)+2) (Nat.sqrt (2*(10*s^2)/105)+2)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))))) ≤ RC s
    exact RTC s d _ (EBL _ _ _ (min_le_left _ _)) (EBR _ _ _ (min_le_left _ _)) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_right _ _))))))))))))))))


theorem TDleRC5SS: ∀ s d: ℕ,¬ 5∣d → TDS s d ≤ RC5S s := by
  intro s d h5
  rw [TDS,if_neg h5]
  show RT5S s d ≤ RC5S s
  show (min (min (10*s^2/(6*d)+4) (min (Nat.sqrt (10*s^2/42)+5) (min (2*(10*s^2)/(15*d)+2) (Nat.sqrt (2*(10*s^2)/105)+2)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))))) ≤ RC5S s
  exact RTC5S s d _ (EBL _ _ _ (min_le_left _ _))
    (EBL _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))
    (EBR _ _ _ (min_le_left _ _)) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_right _ _))))))))))))))))


theorem TDleSMS: ∀ a s d: ℕ,d ≤ a*s → TDS s d ≤ SM a s := by
  intro a s d hd
  have hcap: TDS s d ≤ min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337))))))))))))))) := by
    by_cases h5: 5∣d
    · rw [TDS,if_pos h5]
      show RT s d ≤ min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))
      exact min_le_right _ _
    · rw [TDS,if_neg h5]
      show RT5S s d ≤ min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))
      exact min_le_right _ _
  refine le_trans hcap ?_
  show (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))) ≤ (min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (min (max ((2*(a*s)+1)/65) 12149) (min (max ((2*(a*s)+1)/69) 23495) (min (max ((2*(a*s)+1)/73) 45532) (max ((2*(a*s)+1)/81) 181337))))))))))))))
  exact le_min (le_trans (min_le_left _ _) (Nat.div_le_div_right (by omega))) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) ((le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_right _ _))))))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)))))))))))))))


theorem RCS5S: ∀ (B: ℕ) (L D: Finset ℕ) (w w5 s: ℕ),
    (L.filter (fun ℓ=>ℓ≤10*s^2)).card ≤ ∑ d ∈ D,TDS s d →
    (D.filter (fun d=>5∣d)).card ≤ w5 →
    D.card≤w→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1→
    (D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1→
    (D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1→0 < s→
    (L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RPS B w w5 s := by
  intro B L D w w5 s hg hw5 hwD hl5 hl7 hl10 hs
  have hterm: ∀ d: ℕ,TDS s d ≤ min (TDS s d) (RC5S s)
      + (if 5∣d then RC s-RC5S s else 0) := by
    intro d
    by_cases h5: 5∣d
    · rw [if_pos h5]
      have h1 := TDleRCS s d
      omega
    · rw [if_neg h5]
      have h1 := TDleRC5SS s d h5
      omega
  have hsum: ∑ d ∈ D,TDS s d ≤ (∑ d ∈ D,min (TDS s d) (RC5S s))
      + w5*(RC s-RC5S s) := by
    calc ∑ d ∈ D,TDS s d
        ≤ ∑ d ∈ D,(min (TDS s d) (RC5S s) + (if 5∣d then RC s-RC5S s else 0)) :=
          Finset.sum_le_sum (fun d _=>hterm d)
      _ = (∑ d ∈ D,min (TDS s d) (RC5S s))
          + ∑ d ∈ D,(if 5∣d then RC s-RC5S s else 0) := Finset.sum_add_distrib
      _ = (∑ d ∈ D,min (TDS s d) (RC5S s))
          + (D.filter (fun d=>5∣d)).card*(RC s-RC5S s) := by
          congr 1
          rw [← Finset.sum_filter]
          simp [Finset.sum_const,smul_eq_mul]
      _ ≤ (∑ d ∈ D,min (TDS s d) (RC5S s)) + w5*(RC s-RC5S s) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right (RC s-RC5S s) hw5) _
  have hgen := RCSgen B D w s (fun d=>min (TDS s d) (RC5S s)) (RC5S s)
    (fun d=>min_le_right _ _)
    (fun a d hd=>le_min (le_trans (min_le_left _ _) (TDleSMS a s d hd))
      (min_le_right _ _))
    hwD hl5 hl7 hl10 hs
  show (L.filter (fun ℓ=>ℓ≤10*s^2)).card ≤ RPS B w w5 s
  unfold RPS
  omega


theorem RTLS: ∀ (B: ℕ) (L D: Finset ℕ) (w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ),(∏ ℓ ∈ L,ℓ)≤3^B→(∀ ℓ ∈ L,43 ≤ ℓ) → s1 ≤ s2 → s2 ≤ s3 → s3 ≤ s4 → s4 ≤ s5 → s5 ≤ s6 → s6 ≤ s7 → s7 ≤ s8 → k0 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → k4 ≤ k5 → k5 ≤ k6 → k6 ≤ k7 → k7 ≤ k8→3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→(∀ s: ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RPS B w w5 s)→(∑ ℓ ∈ L,if ℓ≤10*s1^2 then k0 else if ℓ≤10*s2^2 then k1 else if ℓ≤10*s3^2 then k2 else if ℓ≤10*s4^2 then k3 else if ℓ≤10*s5^2 then k4 else if ℓ≤10*s6^2 then k5 else if ℓ≤10*s7^2 then k6 else if ℓ≤10*s8^2 then k7 else k8) ≤ m*B ∧ k8*L.card ≤ m*B+(k1-k0)*RPS B w w5 s1+(k2-k1)*RPS B w w5 s2+(k3-k2)*RPS B w w5 s3+(k4-k3)*RPS B w w5 s4+(k5-k4)*RPS B w w5 s5+(k6-k5)*RPS B w w5 s6+(k7-k6)*RPS B w w5 s7+(k8-k7)*RPS B w w5 s8:= by
  intro B L D w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 hprod h43 hs12 hs23 hs34 hs45 hs56 hs67 hs78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hcard
  set C1:= RPS B w w5 s1 with hC1
  set C2:= RPS B w w5 s2 with hC2
  set C3:= RPS B w w5 s3 with hC3
  set C4:= RPS B w w5 s4 with hC4
  set C5:= RPS B w w5 s5 with hC5
  set C6:= RPS B w w5 s6 with hC6
  set C7:= RPS B w w5 s7 with hC7
  set C8:= RPS B w w5 s8 with hC8
  exact EBRationalEight L B m (10*s1^2) (10*s2^2) (10*s3^2) (10*s4^2) (10*s5^2) (10*s6^2) (10*s7^2) (10*s8^2) k0 k1 k2 k3 k4 k5 k6 k7 k8 C1 C2 C3 C4 C5 C6 C7 C8 hprod h43 (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs12 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs23 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs34 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs45 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs56 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs67 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs78 2)) hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 (hcard s1) (hcard s2) (hcard s3) (hcard s4) (hcard s5) (hcard s6) (hcard s7) (hcard s8)

theorem RSPS: ∀ (B: ℕ) (L D: Finset ℕ),(∀ Y': ℕ,(L.filter (fun ℓ=>ℓ ≤ Y')).card ≤ ∑ d ∈ D,min (min (Y'/(6*d)+4) (if 5∣d then Nat.sqrt (Y'/42)+5 else min (Nat.sqrt (Y'/42)+5) (min (2*Y'/(15*d)+2) (Nat.sqrt (2*Y'/105)+2)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))))→(∀ w: ℕ,663*((8*B+11)/5)<50*(w+2)^4∨17343*((8*B+11)/5)<10*(w+2)^5∨10600*((8*B+11)/5)^2<(w+2)^9∨1170320*((8*B+11)/5)^4<(w+2)^17∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 → D.card ≤ w)→
    (∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1)→(∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1)→(∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1)→
    (∏ ℓ ∈ L,ℓ)≤3^B→(∀ ℓ ∈ L,43 ≤ ℓ)→(∀ w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ, ∀ F: ℕ→ ℕ, (∀ s: ℕ, F s= (let c:=min (Nat.sqrt (4*s^2/21)+2) (min (max 61 (Nat.sqrt (8*s^2/87)+2)) (min (max 71 (Nat.sqrt (8*s^2/99)+2)) (min (max 132 (Nat.sqrt (8*s^2/111)+2)) (min (max 248 (Nat.sqrt (8*s^2/123)+2)) (min (max 470 (Nat.sqrt (8*s^2/135)+2)) (min (max 893 (Nat.sqrt (8*s^2/147)+2)) (min (max 1707 (Nat.sqrt (8*s^2/159)+2)) (min (max 3273 (Nat.sqrt (8*s^2/171)+2)) (min (max 6298 (Nat.sqrt (8*s^2/183)+2)) (min (max 12149 (Nat.sqrt (8*s^2/195)+2)) (min (max 23495 (Nat.sqrt (8*s^2/207)+2)) (min (max 45532 (Nat.sqrt (8*s^2/219)+2)) (max 181337 (Nat.sqrt (8*s^2/243)+2))))))))))))));let e:=min (Nat.sqrt (5*s^2/21)+5) (min (max 61 (Nat.sqrt (10*s^2/87)+5)) (min (max 71 (Nat.sqrt (10*s^2/99)+5)) (min (max 132 (Nat.sqrt (10*s^2/111)+5)) (min (max 248 (Nat.sqrt (10*s^2/123)+5)) (min (max 470 (Nat.sqrt (10*s^2/135)+5)) (min (max 893 (Nat.sqrt (10*s^2/147)+5)) (min (max 1707 (Nat.sqrt (10*s^2/159)+5)) (min (max 3273 (Nat.sqrt (10*s^2/171)+5)) (min (max 6298 (Nat.sqrt (10*s^2/183)+5)) (min (max 12149 (Nat.sqrt (10*s^2/195)+5)) (min (max 23495 (Nat.sqrt (10*s^2/207)+5)) (min (max 45532 (Nat.sqrt (10*s^2/219)+5)) (max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))));(w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (min (max ((2*(5*s)+1)/65) 12149) (min (max ((2*(5*s)+1)/69) 23495) (min (max ((2*(5*s)+1)/73) 45532) (max ((2*(5*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (min (max ((2*(7*s)+1)/65) 12149) (min (max ((2*(7*s)+1)/69) 23495) (min (max ((2*(7*s)+1)/73) 45532) (max ((2*(7*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (min (max ((2*(10*s)+1)/65) 12149) (min (max ((2*(10*s)+1)/69) 23495) (min (max ((2*(10*s)+1)/73) 45532) (max ((2*(10*s)+1)/81) 181337)))))))))))))) c+min w ((8*B+11)/(150*s)+1)*c+w5*(e-c)))→ 663 * ((8 * B + 11) / 5) < 50 * (w + 2) ^ 4 ∨ 17343 * ((8 * B + 11) / 5) < 10 * (w + 2) ^ 5 ∨ 10600 * ((8 * B + 11) / 5) ^ 2 < (w + 2) ^ 9 ∨ 1170320 * ((8 * B + 11) / 5) ^ 4 < (w + 2) ^ 17 ∨ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8 < (w + 2) ^ 39→ (D.filter (fun d => 5 ∣ d)).card≤ w5→ s1≤ s2→ s2≤ s3→ s3≤ s4→ s4≤ s5→ s5≤ s6→ s6≤ s7→ s7≤ s8→ k0≤ k1→ k1≤ k2→ k2≤ k3→ k3≤ k4→ k4≤ k5→ k5≤ k6→ k6≤ k7→ k7≤ k8→ 3 ^ k0≤ 43 ^ m→ 3 ^ k1≤ (10 * s1 ^ 2 + 1) ^ m→ 3 ^ k2≤ (10 * s2 ^ 2 + 1) ^ m→ 3 ^ k3≤ (10 * s3 ^ 2 + 1) ^ m→ 3 ^ k4≤ (10 * s4 ^ 2 + 1) ^ m→ 3 ^ k5≤ (10 * s5 ^ 2 + 1) ^ m→ 3 ^ k6≤ (10 * s6 ^ 2 + 1) ^ m→ 3 ^ k7≤ (10 * s7 ^ 2 + 1) ^ m→ 3 ^ k8≤ (10 * s8 ^ 2 + 1) ^ m→ (∑ ℓ∈ L, if ℓ≤ 10 * s1 ^ 2 then k0 else if ℓ≤ 10 * s2 ^ 2 then k1 else if ℓ≤ 10 * s3 ^ 2 then k2 else if ℓ≤ 10 * s4 ^ 2 then k3 else if ℓ≤ 10 * s5 ^ 2 then k4 else if ℓ≤ 10 * s6 ^ 2 then k5 else if ℓ≤ 10 * s7 ^ 2 then k6 else if ℓ≤ 10 * s8 ^ 2 then k7 else k8)≤ m * B∧ k8 * L.card≤ m * B + (k1 - k0) * F s1 + (k2 - k1) * F s2 + (k3 - k2) * F s3 + (k4 - k3) * F s4 + (k5 - k4) * F s5 + (k6 - k5) * F s6 + (k7 - k6) * F s7 + (k8 - k7) * F s8) := by
  intro B L D hsumm hzq52 hl5 hl7 hl10 hprod h43
    w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF hw hw5
    hs12 hs23 hs34 hs45 hs56 hs67 hs78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
  have hcard: ∀ s: ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RPS B w w5 s := by
    intro s
    by_cases hs: 0 < s
    · apply RCS5S B L D w w5 s _ hw5 (hzq52 w hw) (hl5 s hs) (hl7 s hs) (hl10 s hs) hs
      refine le_trans (hsumm (10*s^2)) (Finset.sum_le_sum (fun d _=>?_))
      by_cases h5: 5∣d
      · rw [TDS,if_pos h5]
        rw [if_pos h5]
        show RT s d ≤ RT s d
        exact le_rfl
      · rw [TDS,if_neg h5]
        rw [if_neg h5]
        show RT5S s d ≤ RT5S s d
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
  have h := RTLS B L D w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8
    hprod h43 hs12 hs23 hs34 hs45 hs56 hs67 hs78
    hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hcard
  have hEF: ∀ s: ℕ,F s = RPS B w w5 s := fun s=>(hF s).trans (RPEqS B w w5 s).symm
  rw [← hEF s1,← hEF s2,← hEF s3,← hEF s4,← hEF s5,← hEF s6,← hEF s7,← hEF s8] at h
  exact h



theorem RTermSumS: ∀ (L: Finset ℕ) (Y': ℕ) (D': Finset ℕ) (f': ℕ → ℕ),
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
        min (min (Y'/(6*d)+4) (if 5∣d then Nat.sqrt (Y'/42)+5 else min (Nat.sqrt (Y'/42)+5) (min (2*Y'/(15*d)+2) (Nat.sqrt (2*Y'/105)+2)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))) := by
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
    have hsp5 := SharpSpace5 L f' Y' d h43 hmod hmod5
      (fun ℓ hℓ hfeq=>by
        have h := (hfD' ℓ hℓ).2.2
        rw [hfeq] at h
        exact h) hdodd hd3 h5
    have hsqrt5 := M5SlopeS Y' d _ hsp5 (g7 d hd)
    exact le_min (le_min hsp (le_min hsqrt (le_min hsp5 hsqrt5))) hcap



theorem Conjectures.ArxivProblems.EvenBandBlockingSetSharpSevenTauCapTradeoffBound : (∀ t B: ℕ, ∀ L: Finset ℕ, 0 < t→ 2 ^ (6 * t)≤ 2 * 3 ^ (B + 1) + 1→ L= (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ∧ ℓ ≠ 3∧ ℓ ≠ 11∧ ℓ≤ 2 * 3 ^ B + 1)→ (∀ ℓ∈ L, 43≤ ℓ∧ (ℓ % 24= 1 ∨ ℓ % 24= 11 ∨ ℓ % 24= 17 ∨ ℓ % 24= 19)∧ ∃ d: ℕ, 7≤ d∧ d ∣ 6 * t - 1∧ ¬ 3 ∣ d∧ Odd d∧ ℓ ∣ 2 ^ d + 1∧ 2 * d ∣ ℓ - 1∧ 2 * d + 1≤ ℓ)∧ 6 * t - 1≤ 2 * B + 2∧ 5 * (6 * t - 1)≤ 8 * B + 11∧ (∏ ℓ∈ L, ℓ)≤ 3 ^ B∧ ∀ Y: ℕ, ∃ D: Finset ℕ, ∃ f: ℕ→ ℕ, D= (6 * t - 1).divisors.filter (fun d => 7≤ d∧ ¬ 3 ∣ d∧ Odd d)∧ (∀ ℓ∈ L, f ℓ∈ D∧ ℓ ∣ 2 ^ (f ℓ) + 1∧ 2 * f ℓ ∣ ℓ - 1)∧ (∀ d∈ D, let m:=((L.filter (fun ℓ => ℓ≤ Y)).filter (fun ℓ => f ℓ= d)).card; m≤ Y/(6*d)+4∧ (¬ 5 ∣ d→ m≤ 2*Y/(15*d)+2)∧ (¬ 7 ∣ d→ m≤ Y/(7*d)+2)∧ (¬ 5 ∣ d→ m≤ Nat.sqrt (2*Y/105)+2)∧ (¬ 7 ∣ d→ m≤ Nat.sqrt (Y/49)+2)∧ 7*m≤ d+6∧ 15*m≤ 2*d+17∧ 8*m≤ d+13∧ (483≤ d→ 29*m≤ 2*d+1)∧ (1031≤ d→ 33*m≤ 2*d+1)∧ (2184≤ d→ 37*m≤ 2*d+1)∧ (4599≤ d→ 41*m≤ 2*d+1)∧ (9636≤ d→ 45*m≤ 2*d+1)∧ (20109≤ d→ 49*m≤ 2*d+1)∧ (41828≤ d→ 53*m≤ 2*d+1)∧ (86755≤ d→ 57*m≤ 2*d+1)∧ (179495≤ d→ 61*m≤ 2*d+1)∧ (370574≤ d→ 65*m≤ 2*d+1)∧ (763613≤ d→ 69*m≤ 2*d+1)∧ (1570869≤ d→ 73*m≤ 2*d+1)∧ (6618827≤ d→ 81*m≤ 2*d+1))∧ (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card≤ 3 ^ B∧ D.card≤ 2 * (Nat.sqrt (6 * t - 1) / 3) + 1∧ (D.card + 1) ^ 4 * 50≤ 663 * ((8 * B + 11) / 5)∧ (D.card + 1) ^ 5 * 10≤ 17343 * ((8 * B + 11) / 5)∧ (D.card + 1) ^ 9≤ 10600 * ((8 * B + 11) / 5) ^ 2∧ (D.card + 1) ^ 17≤ 1170320 * ((8 * B + 11) / 5) ^ 4∧ (D.card + 1) ^ 39≤ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8∧ (let n5:=(D.filter (fun d=>5∣d)).card; (n5+1)^4*50≤ 663*((8*B+11)/25)∧ (n5+1)^5*10≤ 17343*((8*B+11)/25)∧ (n5+1)^9≤ 10600*((8*B+11)/25)^2∧ (n5+1)^17≤ 1170320*((8*B+11)/25)^4∧ (n5+1)^39≤ 110172446671147734642461*((8*B+11)/25)^8)∧ (let n7:=(D.filter (fun d=>7∣d)).card; n7^4*50≤ 663*((8*B+11)/35)∧ n7^5*10≤ 17343*((8*B+11)/35)∧ n7^9≤ 10600*((8*B+11)/35)^2∧ n7^17≤ 1170320*((8*B+11)/35)^4∧ n7^39≤ 110172446671147734642461*((8*B+11)/35)^8)∧ (let n35:=(D.filter (fun d=>35∣d)).card; n35^4*50≤ 663*((8*B+11)/175)∧ n35^5*10≤ 17343*((8*B+11)/175)∧ n35^9≤ 10600*((8*B+11)/175)^2∧ n35^17≤ 1170320*((8*B+11)/175)^4∧ n35^39≤ 110172446671147734642461*((8*B+11)/175)^8)∧ ((L.filter (fun ℓ => ℓ≤ Y)).card≤ ∑ d∈ D, min (min (Y / (6 * d) + 4) (if 5 ∣ d then Nat.sqrt (Y / 42) + 5 else min (Nat.sqrt (Y / 42) + 5) (min (2 * Y / (15 * d) + 2) (Nat.sqrt (2 * Y / 105) + 2)))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) (min ((d + 13) / 8) (min (max ((2 * d + 1) / 29) 61) (min (max ((2 * d + 1) / 33) 71) (min (max ((2 * d + 1) / 37) 132) (min (max ((2 * d + 1) / 41) 248) (min (max ((2 * d + 1) / 45) 470) (min (max ((2 * d + 1) / 49) 893) (min (max ((2 * d + 1) / 53) 1707) (min (max ((2 * d + 1) / 57) 3273) (min (max ((2 * d + 1) / 61) 6298) (min (max ((2 * d + 1) / 65) 12149) (min (max ((2 * d + 1) / 69) 23495) (min (max ((2 * d + 1) / 73) 45532) (max ((2 * d + 1) / 81) 181337)))))))))))))))))∧ (∀ w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ, ∀ F: ℕ→ ℕ, (∀ s: ℕ, F s= (let c:=min (Nat.sqrt (4*s^2/21)+2) (min (max 61 (Nat.sqrt (8*s^2/87)+2)) (min (max 71 (Nat.sqrt (8*s^2/99)+2)) (min (max 132 (Nat.sqrt (8*s^2/111)+2)) (min (max 248 (Nat.sqrt (8*s^2/123)+2)) (min (max 470 (Nat.sqrt (8*s^2/135)+2)) (min (max 893 (Nat.sqrt (8*s^2/147)+2)) (min (max 1707 (Nat.sqrt (8*s^2/159)+2)) (min (max 3273 (Nat.sqrt (8*s^2/171)+2)) (min (max 6298 (Nat.sqrt (8*s^2/183)+2)) (min (max 12149 (Nat.sqrt (8*s^2/195)+2)) (min (max 23495 (Nat.sqrt (8*s^2/207)+2)) (min (max 45532 (Nat.sqrt (8*s^2/219)+2)) (max 181337 (Nat.sqrt (8*s^2/243)+2))))))))))))));let e:=min (Nat.sqrt (5*s^2/21)+5) (min (max 61 (Nat.sqrt (10*s^2/87)+5)) (min (max 71 (Nat.sqrt (10*s^2/99)+5)) (min (max 132 (Nat.sqrt (10*s^2/111)+5)) (min (max 248 (Nat.sqrt (10*s^2/123)+5)) (min (max 470 (Nat.sqrt (10*s^2/135)+5)) (min (max 893 (Nat.sqrt (10*s^2/147)+5)) (min (max 1707 (Nat.sqrt (10*s^2/159)+5)) (min (max 3273 (Nat.sqrt (10*s^2/171)+5)) (min (max 6298 (Nat.sqrt (10*s^2/183)+5)) (min (max 12149 (Nat.sqrt (10*s^2/195)+5)) (min (max 23495 (Nat.sqrt (10*s^2/207)+5)) (min (max 45532 (Nat.sqrt (10*s^2/219)+5)) (max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))));(w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (min (max ((2*(5*s)+1)/65) 12149) (min (max ((2*(5*s)+1)/69) 23495) (min (max ((2*(5*s)+1)/73) 45532) (max ((2*(5*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (min (max ((2*(7*s)+1)/65) 12149) (min (max ((2*(7*s)+1)/69) 23495) (min (max ((2*(7*s)+1)/73) 45532) (max ((2*(7*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (min (max ((2*(10*s)+1)/65) 12149) (min (max ((2*(10*s)+1)/69) 23495) (min (max ((2*(10*s)+1)/73) 45532) (max ((2*(10*s)+1)/81) 181337)))))))))))))) c+min w ((8*B+11)/(150*s)+1)*c+w5*(e-c)))→ 663 * ((8 * B + 11) / 5) < 50 * (w + 2) ^ 4 ∨ 17343 * ((8 * B + 11) / 5) < 10 * (w + 2) ^ 5 ∨ 10600 * ((8 * B + 11) / 5) ^ 2 < (w + 2) ^ 9 ∨ 1170320 * ((8 * B + 11) / 5) ^ 4 < (w + 2) ^ 17 ∨ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8 < (w + 2) ^ 39→ 663*((8*B+11)/25)<50*(w5+2)^4∨17343*((8*B+11)/25)<10*(w5+2)^5∨10600*((8*B+11)/25)^2<(w5+2)^9∨1170320*((8*B+11)/25)^4<(w5+2)^17∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39→ s1≤ s2→ s2≤ s3→ s3≤ s4→ s4≤ s5→ s5≤ s6→ s6≤ s7→ s7≤ s8→ k0≤ k1→ k1≤ k2→ k2≤ k3→ k3≤ k4→ k4≤ k5→ k5≤ k6→ k6≤ k7→ k7≤ k8→ 3 ^ k0≤ 43 ^ m→ 3 ^ k1≤ (10 * s1 ^ 2 + 1) ^ m→ 3 ^ k2≤ (10 * s2 ^ 2 + 1) ^ m→ 3 ^ k3≤ (10 * s3 ^ 2 + 1) ^ m→ 3 ^ k4≤ (10 * s4 ^ 2 + 1) ^ m→ 3 ^ k5≤ (10 * s5 ^ 2 + 1) ^ m→ 3 ^ k6≤ (10 * s6 ^ 2 + 1) ^ m→ 3 ^ k7≤ (10 * s7 ^ 2 + 1) ^ m→ 3 ^ k8≤ (10 * s8 ^ 2 + 1) ^ m→ (∑ ℓ∈ L, if ℓ≤ 10 * s1 ^ 2 then k0 else if ℓ≤ 10 * s2 ^ 2 then k1 else if ℓ≤ 10 * s3 ^ 2 then k2 else if ℓ≤ 10 * s4 ^ 2 then k3 else if ℓ≤ 10 * s5 ^ 2 then k4 else if ℓ≤ 10 * s6 ^ 2 then k5 else if ℓ≤ 10 * s7 ^ 2 then k6 else if ℓ≤ 10 * s8 ^ 2 then k7 else k8)≤ m * B∧ k8 * L.card≤ m * B + (k1 - k0) * F s1 + (k2 - k1) * F s2 + (k3 - k2) * F s3 + (k4 - k3) * F s4 + (k5 - k4) * F s5 + (k6 - k5) * F s6 + (k7 - k6) * F s7 + (k8 - k7) * F s8)) := by
  intro t B L ht hmax hL
  obtain ⟨hst,h6t,h6t5,hpl,hY⟩ :=
    Conjectures.ArxivProblems.EvenBandBlockingSetModFiveTauCapTradeoffBound
      t B L ht hmax hL
  refine ⟨hst,h6t,h6t5,hpl,?_⟩
  intro Y
  obtain ⟨D,f,hD,hfD,hfiber,hlarge,hcardb,htau4,htau5,htau9,htau17,htau39,
    htau5b,hsumold,htradeold⟩ := hY Y
  have h43: ∀ ℓ ∈ L, 43 ≤ ℓ := fun ℓ hℓ => (hst ℓ hℓ).1
  have hmod: ∀ ℓ ∈ L, ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17
      ∨ ℓ % 24 = 19 := fun ℓ hℓ => (hst ℓ hℓ).2.1
  have hmem: ∀ ℓ ∈ L, Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 := by
    intro ℓ hℓ
    rw [hL] at hℓ
    have h2 := Finset.mem_filter.mp hℓ
    exact ⟨h2.2.1,h2.2.2.1,h2.2.2.2.1⟩
  have hmod5: ∀ ℓ ∈ L, ℓ % 5 ≠ 0 := by
    intro ℓ hℓ h0
    have hprime := (hmem ℓ hℓ).1
    have h5dvd: 5 ∣ ℓ := Nat.dvd_of_mod_eq_zero h0
    have h5eq := (Nat.Prime.dvd_iff_eq hprime (by norm_num)).mp h5dvd
    have h43ℓ := h43 ℓ hℓ
    omega
  have hmod7: ∀ ℓ ∈ L, ℓ % 7 ≠ 0 := by
    intro ℓ hℓ h0
    have hprime := (hmem ℓ hℓ).1
    have h7dvd: 7 ∣ ℓ := Nat.dvd_of_mod_eq_zero h0
    have h7eq := (Nat.Prime.dvd_iff_eq hprime (by norm_num)).mp h7dvd
    have h43ℓ := h43 ℓ hℓ
    omega
  have hDp: ∀ d ∈ D, 7 ≤ d ∧ d ∣ 6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d := by
    intro d hd
    rw [hD] at hd
    have hd2 := Finset.mem_filter.mp hd
    have hdvd: d ∣ 6*t-1 := by
      have hne: 6*t-1 ≠ 0 := by omega
      exact (Nat.mem_divisors.mp hd2.1).1
    exact ⟨hd2.2.1,hdvd,hd2.2.2.1,hd2.2.2.2⟩
  have hsummS: ∀ Y': ℕ, (L.filter (fun ℓ => ℓ ≤ Y')).card
      ≤ ∑ d ∈ D, min (min (Y'/(6*d)+4)
        (if 5 ∣ d then Nat.sqrt (Y'/42)+5
          else min (Nat.sqrt (Y'/42)+5)
            (min (2*Y'/(15*d)+2) (Nat.sqrt (2*Y'/105)+2))))
        (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8)
          (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71)
          (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248)
          (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893)
          (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273)
          (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149)
          (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532)
          (max ((2*d+1)/81) 181337)))))))))))))))) := by
    intro Y'
    obtain ⟨D',f',hD',hfD',hfiber',hlarge',hcardb',htau4',htau5',htau9',
      htau17',htau39',htau5b',hsumold',htradeold'⟩ := hY Y'
    have hDD: D' = D := by rw [hD',hD]
    rw [← hDD]
    refine RTermSumS L Y' D' f' h43 hmod hmod5 ?_ hfD'
      (fun d hd => (hfiber' d hd).2.2.1) (fun d hd => (hfiber' d hd).2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    intro d hd
    rw [hD'] at hd
    have hd2 := Finset.mem_filter.mp hd
    exact ⟨hd2.2.1,hd2.2.2.1,hd2.2.2.2⟩
  have hsum := hsummS Y
  have hlg: ∀ a: ℕ, 0 < a → ∀ s: ℕ, 0 < s →
      (D.filter (fun d => ¬ d ≤ a*s)).card ≤ (8*B+11)/(15*a*s)+1 := by
    intro a ha s hs
    have h1 := EBDl t D (a*s) ht (Nat.mul_pos ha hs) hDp
    have h2: (6*t-1)/(a*s)/3 ≤ (8*B+11)/(15*a*s) := by
      have hdiv: (6*t-1)/(a*s)/3 = (6*t-1)/(3*(a*s)) := by
        rw [Nat.div_div_eq_div_mul]
        congr 1
        ring
      rw [hdiv,Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by norm_num) ha) hs)]
      calc (6*t-1)/(3*(a*s))*(15*a*s)
          = 5*((6*t-1)/(3*(a*s))*(3*(a*s))) := by ring
        _ ≤ 5*(6*t-1) :=
            Nat.mul_le_mul_left 5 (Nat.div_mul_le_self (6*t-1) (3*(a*s)))
        _ ≤ 8*B+11 := h6t5
    omega
  have hd5: ∀ s: ℕ, 0 < s →
      (D.filter (fun d => ¬ d ≤ 5*s)).card ≤ (8*B+11)/(75*s)+1 := by
    intro s hs
    have h := hlg 5 (by norm_num) s hs
    have e: 15*5*s = 75*s := by ring
    rwa [e] at h
  have hd7: ∀ s: ℕ, 0 < s →
      (D.filter (fun d => ¬ d ≤ 7*s)).card ≤ (8*B+11)/(105*s)+1 := by
    intro s hs
    have h := hlg 7 (by norm_num) s hs
    have e: 15*7*s = 105*s := by ring
    rwa [e] at h
  have hd10: ∀ s: ℕ, 0 < s →
      (D.filter (fun d => ¬ d ≤ 10*s)).card ≤ (8*B+11)/(150*s)+1 := by
    intro s hs
    have h := hlg 10 (by norm_num) s hs
    have e: 15*10*s = 150*s := by ring
    rwa [e] at h
  have hzq52: ∀ w: ℕ, 663*((8*B+11)/5) < 50*(w+2)^4
      ∨ 17343*((8*B+11)/5) < 10*(w+2)^5
      ∨ 10600*((8*B+11)/5)^2 < (w+2)^9
      ∨ 1170320*((8*B+11)/5)^4 < (w+2)^17
      ∨ 110172446671147734642461*((8*B+11)/5)^8 < (w+2)^39
      → D.card ≤ w :=
    fun w hw => EBWB B w D.card htau4 htau5 htau9 htau17 htau39 hw
  have htrade := RSPS B L D hsummS hzq52 hd5 hd7 hd10 hpl h43
  have hdvd: ∀ d: ℕ, ∀ ℓ ∈ L, f ℓ = d → 2*d ∣ ℓ-1 :=
    fun d ℓ hℓ hfeq => by
      have h := (hfD ℓ hℓ).2.2
      rw [hfeq] at h
      exact h
  have hspace5S: ∀ d ∈ D, ¬ 5 ∣ d →
      ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card
        ≤ 2*Y/(15*d)+2 :=
    fun d hd h5 => SharpSpace5 L f Y d h43 hmod hmod5 (hdvd d)
      (hDp d hd).2.2.2 (hDp d hd).2.2.1 h5
  have hspace7S: ∀ d ∈ D, ¬ 7 ∣ d →
      ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card
        ≤ Y/(7*d)+2 :=
    fun d hd h7 => SharpSpace7 L f Y d h43 hmod hmod7 (hdvd d)
      (hDp d hd).2.2.2 (hDp d hd).2.2.1 h7
  have hfiberS: ∀ d ∈ D,
      let m := ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card;
      m ≤ Y/(6*d)+4 ∧ (¬ 5 ∣ d → m ≤ 2*Y/(15*d)+2)
      ∧ (¬ 7 ∣ d → m ≤ Y/(7*d)+2)
      ∧ (¬ 5 ∣ d → m ≤ Nat.sqrt (2*Y/105)+2)
      ∧ (¬ 7 ∣ d → m ≤ Nat.sqrt (Y/49)+2) ∧ 7*m ≤ d+6 ∧ 15*m ≤ 2*d+17
      ∧ 8*m ≤ d+13 ∧ (483 ≤ d → 29*m ≤ 2*d+1) ∧ (1031 ≤ d → 33*m ≤ 2*d+1)
      ∧ (2184 ≤ d → 37*m ≤ 2*d+1) ∧ (4599 ≤ d → 41*m ≤ 2*d+1)
      ∧ (9636 ≤ d → 45*m ≤ 2*d+1) ∧ (20109 ≤ d → 49*m ≤ 2*d+1)
      ∧ (41828 ≤ d → 53*m ≤ 2*d+1) ∧ (86755 ≤ d → 57*m ≤ 2*d+1)
      ∧ (179495 ≤ d → 61*m ≤ 2*d+1) ∧ (370574 ≤ d → 65*m ≤ 2*d+1)
      ∧ (763613 ≤ d → 69*m ≤ 2*d+1) ∧ (1570869 ≤ d → 73*m ≤ 2*d+1)
      ∧ (6618827 ≤ d → 81*m ≤ 2*d+1) :=
    fun d hd => ⟨(hfiber d hd).1,hspace5S d hd,hspace7S d hd,
      fun h5 => M5SlopeS Y d _ (hspace5S d hd h5) (hfiber d hd).2.2.1,
      fun h7 => M7SlopeS Y d _ (hspace7S d hd h7) (hfiber d hd).2.2.1,
      (hfiber d hd).2.2.1,(hfiber d hd).2.2.2.1,(hfiber d hd).2.2.2.2.1,(hfiber d hd).2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have htau7 := TauGen 7 t B (by norm_num) ht h6t5 D hD
  have htau35 := TauGen 35 t B (by norm_num) ht h6t5 D hD
  exact ⟨D,f,hD,hfD,hfiberS,hlarge,hcardb,htau4,htau5,htau9,htau17,htau39,
    htau5b,htau7,htau35,hsum,by
    intro w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF hw
      hw5d hs12 hs23 hs34 hs45 hs56 hs67 hs78
      hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
      hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
    exact htrade w w5 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8
      F hF hw
      (WBgen ((8*B+11)/25) w5 (D.filter (fun d => 5 ∣ d)).card
        htau5b.1 htau5b.2.1 htau5b.2.2.1 htau5b.2.2.2.1 htau5b.2.2.2.2 hw5d)
      hs12 hs23 hs34 hs45 hs56 hs67 hs78
      hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
      hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8⟩
