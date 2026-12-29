import Mathlib
import Conjectures.ArxivProblems.EvenBandBlockingSetSharpSevenTauCapTradeoffBound
open Finset Nat
def RC57 (s: ℕ): ℕ:=Nat.min (Nat.sqrt (8*s^2/49)+3) (Nat.min (Nat.max 61 (Nat.sqrt (16*s^2/203)+3)) (Nat.min (Nat.max 71 (Nat.sqrt (16*s^2/231)+3)) (Nat.min (Nat.max 132 (Nat.sqrt (16*s^2/259)+3)) (Nat.min (Nat.max 248 (Nat.sqrt (16*s^2/287)+3)) (Nat.min (Nat.max 470 (Nat.sqrt (16*s^2/315)+3)) (Nat.min (Nat.max 893 (Nat.sqrt (16*s^2/343)+3)) (Nat.min (Nat.max 1707 (Nat.sqrt (16*s^2/371)+3)) (Nat.min (Nat.max 3273 (Nat.sqrt (16*s^2/399)+3)) (Nat.min (Nat.max 6298 (Nat.sqrt (16*s^2/427)+3)) (Nat.min (Nat.max 12149 (Nat.sqrt (16*s^2/455)+3)) (Nat.min (Nat.max 23495 (Nat.sqrt (16*s^2/483)+3)) (Nat.min (Nat.max 45532 (Nat.sqrt (16*s^2/511)+3)) (Nat.max 181337 (Nat.sqrt (16*s^2/567)+3))))))))))))))
def RC7S (s: ℕ): ℕ:=Nat.min (Nat.sqrt (10*s^2/49)+2) (Nat.min (Nat.max 61 (Nat.sqrt (20*s^2/203)+2)) (Nat.min (Nat.max 71 (Nat.sqrt (20*s^2/231)+2)) (Nat.min (Nat.max 132 (Nat.sqrt (20*s^2/259)+2)) (Nat.min (Nat.max 248 (Nat.sqrt (20*s^2/287)+2)) (Nat.min (Nat.max 470 (Nat.sqrt (20*s^2/315)+2)) (Nat.min (Nat.max 893 (Nat.sqrt (20*s^2/343)+2)) (Nat.min (Nat.max 1707 (Nat.sqrt (20*s^2/371)+2)) (Nat.min (Nat.max 3273 (Nat.sqrt (20*s^2/399)+2)) (Nat.min (Nat.max 6298 (Nat.sqrt (20*s^2/427)+2)) (Nat.min (Nat.max 12149 (Nat.sqrt (20*s^2/455)+2)) (Nat.min (Nat.max 23495 (Nat.sqrt (20*s^2/483)+2)) (Nat.min (Nat.max 45532 (Nat.sqrt (20*s^2/511)+2)) (Nat.max 181337 (Nat.sqrt (20*s^2/567)+2))))))))))))))
def RT7S (s d: ℕ): ℕ:=min (RT s d) (min (10*s^2/(7*d)+2) (Nat.sqrt (10*s^2/49)+2))
def RT57S (s d: ℕ): ℕ:=min (RT5S s d) (min (10*s^2/(7*d)+2) (min (Nat.sqrt (10*s^2/49)+2) (min (4*(10*s^2)/(35*d)+4) (Nat.sqrt (4*(10*s^2)/245)+4))))
def TD57 (s d: ℕ): ℕ:=if 5∣d then (if 7∣d then RT s d else RT7S s d) else (if 7∣d then RT5S s d else RT57S s d)
def RP57 (B w w5 w7 w35 s: ℕ): ℕ:=(w-min w ((8*B+11)/(75*s)+1))*min (SM 5 s) (RC57 s)+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (SM 7 s) (RC57 s)+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (SM 10 s) (RC57 s)+min w ((8*B+11)/(150*s)+1)*(RC57 s)+w5*(RC7S s-RC57 s)+w7*(RC5S s-RC57 s)+w35*(RC s+RC57 s-RC7S s-RC5S s)
theorem RPEq57: ∀ B w w5 w7 w35 s: ℕ,RP57 B w w5 w7 w35 s=(let c:=Nat.min (Nat.sqrt (8*s^2/49)+3) (Nat.min (Nat.max 61 (Nat.sqrt (16*s^2/203)+3)) (Nat.min (Nat.max 71 (Nat.sqrt (16*s^2/231)+3)) (Nat.min (Nat.max 132 (Nat.sqrt (16*s^2/259)+3)) (Nat.min (Nat.max 248 (Nat.sqrt (16*s^2/287)+3)) (Nat.min (Nat.max 470 (Nat.sqrt (16*s^2/315)+3)) (Nat.min (Nat.max 893 (Nat.sqrt (16*s^2/343)+3)) (Nat.min (Nat.max 1707 (Nat.sqrt (16*s^2/371)+3)) (Nat.min (Nat.max 3273 (Nat.sqrt (16*s^2/399)+3)) (Nat.min (Nat.max 6298 (Nat.sqrt (16*s^2/427)+3)) (Nat.min (Nat.max 12149 (Nat.sqrt (16*s^2/455)+3)) (Nat.min (Nat.max 23495 (Nat.sqrt (16*s^2/483)+3)) (Nat.min (Nat.max 45532 (Nat.sqrt (16*s^2/511)+3)) (Nat.max 181337 (Nat.sqrt (16*s^2/567)+3))))))))))))));let c5:=Nat.min (Nat.sqrt (4*s^2/21)+2) (Nat.min (Nat.max 61 (Nat.sqrt (8*s^2/87)+2)) (Nat.min (Nat.max 71 (Nat.sqrt (8*s^2/99)+2)) (Nat.min (Nat.max 132 (Nat.sqrt (8*s^2/111)+2)) (Nat.min (Nat.max 248 (Nat.sqrt (8*s^2/123)+2)) (Nat.min (Nat.max 470 (Nat.sqrt (8*s^2/135)+2)) (Nat.min (Nat.max 893 (Nat.sqrt (8*s^2/147)+2)) (Nat.min (Nat.max 1707 (Nat.sqrt (8*s^2/159)+2)) (Nat.min (Nat.max 3273 (Nat.sqrt (8*s^2/171)+2)) (Nat.min (Nat.max 6298 (Nat.sqrt (8*s^2/183)+2)) (Nat.min (Nat.max 12149 (Nat.sqrt (8*s^2/195)+2)) (Nat.min (Nat.max 23495 (Nat.sqrt (8*s^2/207)+2)) (Nat.min (Nat.max 45532 (Nat.sqrt (8*s^2/219)+2)) (Nat.max 181337 (Nat.sqrt (8*s^2/243)+2))))))))))))));let c7:=Nat.min (Nat.sqrt (10*s^2/49)+2) (Nat.min (Nat.max 61 (Nat.sqrt (20*s^2/203)+2)) (Nat.min (Nat.max 71 (Nat.sqrt (20*s^2/231)+2)) (Nat.min (Nat.max 132 (Nat.sqrt (20*s^2/259)+2)) (Nat.min (Nat.max 248 (Nat.sqrt (20*s^2/287)+2)) (Nat.min (Nat.max 470 (Nat.sqrt (20*s^2/315)+2)) (Nat.min (Nat.max 893 (Nat.sqrt (20*s^2/343)+2)) (Nat.min (Nat.max 1707 (Nat.sqrt (20*s^2/371)+2)) (Nat.min (Nat.max 3273 (Nat.sqrt (20*s^2/399)+2)) (Nat.min (Nat.max 6298 (Nat.sqrt (20*s^2/427)+2)) (Nat.min (Nat.max 12149 (Nat.sqrt (20*s^2/455)+2)) (Nat.min (Nat.max 23495 (Nat.sqrt (20*s^2/483)+2)) (Nat.min (Nat.max 45532 (Nat.sqrt (20*s^2/511)+2)) (Nat.max 181337 (Nat.sqrt (20*s^2/567)+2))))))))))))));let e:=Nat.min (Nat.sqrt (5*s^2/21)+5) (Nat.min (Nat.max 61 (Nat.sqrt (10*s^2/87)+5)) (Nat.min (Nat.max 71 (Nat.sqrt (10*s^2/99)+5)) (Nat.min (Nat.max 132 (Nat.sqrt (10*s^2/111)+5)) (Nat.min (Nat.max 248 (Nat.sqrt (10*s^2/123)+5)) (Nat.min (Nat.max 470 (Nat.sqrt (10*s^2/135)+5)) (Nat.min (Nat.max 893 (Nat.sqrt (10*s^2/147)+5)) (Nat.min (Nat.max 1707 (Nat.sqrt (10*s^2/159)+5)) (Nat.min (Nat.max 3273 (Nat.sqrt (10*s^2/171)+5)) (Nat.min (Nat.max 6298 (Nat.sqrt (10*s^2/183)+5)) (Nat.min (Nat.max 12149 (Nat.sqrt (10*s^2/195)+5)) (Nat.min (Nat.max 23495 (Nat.sqrt (10*s^2/207)+5)) (Nat.min (Nat.max 45532 (Nat.sqrt (10*s^2/219)+5)) (Nat.max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))));(w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (min (max ((2*(5*s)+1)/65) 12149) (min (max ((2*(5*s)+1)/69) 23495) (min (max ((2*(5*s)+1)/73) 45532) (max ((2*(5*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (min (max ((2*(7*s)+1)/65) 12149) (min (max ((2*(7*s)+1)/69) 23495) (min (max ((2*(7*s)+1)/73) 45532) (max ((2*(7*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (min (max ((2*(10*s)+1)/65) 12149) (min (max ((2*(10*s)+1)/69) 23495) (min (max ((2*(10*s)+1)/73) 45532) (max ((2*(10*s)+1)/81) 181337)))))))))))))) c+min w ((8*B+11)/(150*s)+1)*c+w5*(c7-c)+w7*(c5-c)+w35*(e+c-c7-c5)):=fun B w w5 w7 w35 s=>rfl

abbrev P57 (d k: ℕ): Prop := SC 5 d k ∧ SC 7 d k

def Q57 (e k: ℕ): Bool := decide (P57 e k)

def Go57 (e: ℕ): ℕ → ℕ → ℕ → Bool
  | 0, k, c => decide (c ≤ 96)
  | n+1, k, c => decide (c ≤ 8*k/35+4) &&
      Go57 e n (k+1) (c + if Q57 e (k+1) then 1 else 0)

def All57: ℕ → Bool
  | 0 => true
  | n+1 => (if n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0
      then Go57 n 420 0 0 else true) && All57 n

theorem All57eq: All57 420 = true := by
  decide +kernel

theorem All57spec: ∀ N e: ℕ, e < N → e % 2 = 1 → e % 3 ≠ 0 → e % 5 ≠ 0 →
    e % 7 ≠ 0 → All57 N = true → Go57 e 420 0 0 = true := by
  intro N
  induction N with
  | zero =>
    intro e he
    omega
  | succ N ih =>
    intro e he h2 h3 h5 h7 hall
    simp only [All57] at hall
    simp only [Bool.and_eq_true] at hall
    by_cases hEN: e = N
    · subst hEN
      rw [if_pos ⟨h2,h3,h5,h7⟩] at hall
      exact hall.1
    · exact ih e (by omega) h2 h3 h5 h7 hall.2

theorem CardIccSucc: ∀ e r: ℕ,
    ((Finset.Icc 1 (r+1)).filter (fun a => P57 e a)).card
      = ((Finset.Icc 1 r).filter (fun a => P57 e a)).card
        + if Q57 e (r+1) then 1 else 0 := by
  intro e r
  rw [Finset.card_filter, Finset.card_filter]
  have h := Finset.sum_Icc_succ_top (show 1 ≤ r+1 by omega)
    (fun a => if P57 e a then 1 else 0)
  rw [h]
  have hq: (if P57 e (r+1) then 1 else 0)
      = if Q57 e (r+1) then 1 else 0 := by
    by_cases hp: P57 e (r+1)
    · rw [if_pos hp]
      have: Q57 e (r+1) = true := by
        rw [Q57]
        exact decide_eq_true hp
      rw [if_pos this]
    · rw [if_neg hp]
      have: Q57 e (r+1) = false := by
        rw [Q57]
        exact decide_eq_false hp
      rw [if_neg (by simp [this])]
  rw [hq]

theorem Go57spec: ∀ n e r: ℕ,
    Go57 e n r ((Finset.Icc 1 r).filter (fun a => P57 e a)).card = true →
    (∀ m: ℕ, r ≤ m → m < r+n →
      ((Finset.Icc 1 m).filter (fun a => P57 e a)).card ≤ 8*m/35+4)
    ∧ ((Finset.Icc 1 (r+n)).filter (fun a => P57 e a)).card ≤ 96 := by
  intro n
  induction n with
  | zero =>
    intro e r hgo
    simp only [Go57] at hgo
    have hc: ((Finset.Icc 1 r).filter (fun a => P57 e a)).card ≤ 96 :=
      of_decide_eq_true hgo
    refine ⟨fun m hm1 hm2 => by omega, ?_⟩
    simpa using hc
  | succ n ih =>
    intro e r hgo
    simp only [Go57] at hgo
    simp only [Bool.and_eq_true] at hgo
    have hcur: ((Finset.Icc 1 r).filter (fun a => P57 e a)).card
        ≤ 8*r/35+4 := of_decide_eq_true hgo.1
    have hnext: Go57 e n (r+1)
        ((Finset.Icc 1 (r+1)).filter (fun a => P57 e a)).card = true := by
      rw [CardIccSucc e r]
      exact hgo.2
    obtain ⟨ih1,ih2⟩ := ih e (r+1) hnext
    refine ⟨fun m hm1 hm2 => ?_, ?_⟩
    · by_cases hmr: m = r
      · subst hmr
        exact hcur
      · exact ih1 m (by omega) (by omega)
    · have e1: r+(n+1) = r+1+n := by omega
      rw [e1]
      exact ih2

theorem Fin57: ∀ e: ℕ, e < 420 → e % 2 = 1 → e % 3 ≠ 0 → e % 5 ≠ 0 →
    e % 7 ≠ 0 →
    ((Finset.Icc 1 420).filter (fun a => P57 e a)).card ≤ 96
    ∧ ∀ r: ℕ, r < 420 →
      ((Finset.Icc 1 r).filter (fun a => P57 e a)).card ≤ 8*r/35+4 := by
  intro e he h2 h3 h5 h7
  have hgo: Go57 e 420 0 0 = true :=
    All57spec 420 e he h2 h3 h5 h7 All57eq
  have hcard0: ((Finset.Icc 1 0).filter (fun a => P57 e a)).card = 0 := by
    simp
  rw [← hcard0] at hgo
  obtain ⟨h1,h2'⟩ := Go57spec 420 e 0 hgo
  refine ⟨by simpa using h2', fun r hr => h1 r (by omega) (by omega)⟩

theorem P57shift: ∀ d a: ℕ, P57 d (a+420) ↔ P57 d a := by
  intro d a
  constructor
  · intro h
    constructor
    · have e1: a+420 = a+12*5*7 := by omega
      rw [e1] at h
      exact (SCshift 5 d a 7).mp h.1
    · have e1: a+420 = a+12*7*5 := by omega
      rw [e1] at h
      exact (SCshift 7 d a 5).mp h.2
  · intro h
    constructor
    · have e1: a+420 = a+12*5*7 := by omega
      rw [e1]
      exact (SCshift 5 d a 7).mpr h.1
    · have e1: a+420 = a+12*7*5 := by omega
      rw [e1]
      exact (SCshift 7 d a 5).mpr h.2

theorem P57shiftMul: ∀ d a q: ℕ, P57 d (a+420*q) ↔ P57 d a := by
  intro d a q
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have e: a+420*(q+1) = (a+420*q)+420 := by omega
    rw [e]
    exact Iff.trans (P57shift d (a+420*q)) ih

theorem P57mod: ∀ d a: ℕ, P57 d a ↔ P57 (d % 420) a := by
  intro d a
  constructor
  · intro h
    constructor
    · have h1: SC 5 d a ↔ SC 5 (d % 60) a := SCmodd 5 d a
      have h2: SC 5 (d % 420) a ↔ SC 5 ((d % 420) % 60) a :=
        SCmodd 5 (d % 420) a
      have e1: (d % 420) % 60 = d % 60 :=
        Nat.mod_mod_of_dvd d (by norm_num)
      rw [e1] at h2
      exact h2.mpr (h1.mp h.1)
    · have h1: SC 7 d a ↔ SC 7 (d % 84) a := SCmodd 7 d a
      have h2: SC 7 (d % 420) a ↔ SC 7 ((d % 420) % 84) a :=
        SCmodd 7 (d % 420) a
      have e1: (d % 420) % 84 = d % 84 :=
        Nat.mod_mod_of_dvd d (by norm_num)
      rw [e1] at h2
      exact h2.mpr (h1.mp h.2)
  · intro h
    constructor
    · have h1: SC 5 d a ↔ SC 5 (d % 60) a := SCmodd 5 d a
      have h2: SC 5 (d % 420) a ↔ SC 5 ((d % 420) % 60) a :=
        SCmodd 5 (d % 420) a
      have e1: (d % 420) % 60 = d % 60 :=
        Nat.mod_mod_of_dvd d (by norm_num)
      rw [e1] at h2
      exact h1.mpr (h2.mp h.1)
    · have h1: SC 7 d a ↔ SC 7 (d % 84) a := SCmodd 7 d a
      have h2: SC 7 (d % 420) a ↔ SC 7 ((d % 420) % 84) a :=
        SCmodd 7 (d % 420) a
      have e1: (d % 420) % 84 = d % 84 :=
        Nat.mod_mod_of_dvd d (by norm_num)
      rw [e1] at h2
      exact h1.mpr (h2.mp h.2)

theorem SharpCount57: ∀ (d: ℕ) (S: Finset ℕ) (K: ℕ),
    Odd d → ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 7 ∣ d →
    (∀ k ∈ S, 1 ≤ k ∧ k ≤ K ∧ P57 d k) →
    S.card ≤ 8*K/35+4 := by
  intro d S K hodd h3 h5 h7 hS
  obtain ⟨q,r,hK,hrM⟩: ∃ q r: ℕ, K = 420*q+r ∧ r < 420 :=
    ⟨K/420, K % 420, by
      have h := Nat.mod_add_div K 420
      omega, Nat.mod_lt K (by norm_num)⟩
  have hd2: d % 2 = 1 := by
    rcases hodd with ⟨k,hk⟩
    omega
  have he := Fin57 (d % 420) (Nat.mod_lt d (by norm_num))
    (by rw [Nat.mod_mod_of_dvd d (show 2 ∣ 420 from by norm_num)]
        exact hd2)
    (by rw [Nat.mod_mod_of_dvd d (show 3 ∣ 420 from by norm_num)]
        intro h
        exact h3 (Nat.dvd_of_mod_eq_zero h))
    (by rw [Nat.mod_mod_of_dvd d (show 5 ∣ 420 from by norm_num)]
        intro h
        exact h5 (Nat.dvd_of_mod_eq_zero h))
    (by rw [Nat.mod_mod_of_dvd d (show 7 ∣ 420 from by norm_num)]
        intro h
        exact h7 (Nat.dvd_of_mod_eq_zero h))
  have hA: ((Finset.Icc 1 420).filter (fun a => P57 d a)).card ≤ 96 := by
    have hEq: (Finset.Icc 1 420).filter (fun a => P57 d a)
        = (Finset.Icc 1 420).filter (fun a => P57 (d % 420) a) := by
      apply Finset.filter_congr
      intro a _
      exact P57mod d a
    rw [hEq]
    exact he.1
  have hsplit: S.card = (S.filter (fun k => k ≤ 420*q)).card
      + (S.filter (fun k => ¬ k ≤ 420*q)).card :=
    (Finset.card_filter_add_card_filter_not (fun k => k ≤ 420*q)).symm
  have h1: (S.filter (fun k => k ≤ 420*q)).card ≤ q*96 := by
    have h := Finset.card_le_card_of_injOn
      (fun k => ((k-1)/420, (k-1) % 420+1))
      (s := S.filter (fun k => k ≤ 420*q))
      (t := Finset.range q ×ˢ
        (Finset.Icc 1 420).filter (fun a => P57 d a)) (by
        intro k hk
        have hkS := (Finset.mem_filter.mp hk).1
        have hkq := (Finset.mem_filter.mp hk).2
        obtain ⟨hk1,hkK,hkcond⟩ := hS k hkS
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 420)]
          omega
        · have hmodlt := Nat.mod_lt (k-1) (by norm_num : 0 < 420)
          have hmem: (k-1) % 420+1 ∈ Finset.Icc 1 420 :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
          have e: k = ((k-1) % 420+1)+420*((k-1)/420) := by
            have h2 := Nat.mod_add_div (k-1) 420
            omega
          rw [e] at hkcond
          exact (P57shiftMul d ((k-1) % 420+1) ((k-1)/420)).mp hkcond) (by
        intro k hk k' hk' heq
        have hkS := (Finset.mem_filter.mp hk).1
        have hk'S := (Finset.mem_filter.mp hk').1
        obtain ⟨hk1,hkK,hkcond⟩ := hS k hkS
        obtain ⟨hk'1,hk'K,hk'cond⟩ := hS k' hk'S
        simp only [Prod.mk.injEq] at heq
        have e1 := Nat.mod_add_div (k-1) 420
        have e2 := Nat.mod_add_div (k'-1) 420
        omega)
    rw [Finset.card_product,Finset.card_range] at h
    calc (S.filter (fun k => k ≤ 420*q)).card
        ≤ q*((Finset.Icc 1 420).filter (fun a => P57 d a)).card := h
      _ ≤ q*96 := Nat.mul_le_mul_left q hA
  have h2: (S.filter (fun k => ¬ k ≤ 420*q)).card ≤ 8*r/35+4 := by
    have h := Finset.card_le_card_of_injOn (fun k => k-420*q)
      (s := S.filter (fun k => ¬ k ≤ 420*q))
      (t := (Finset.Icc 1 r).filter (fun a => P57 d a)) (by
        intro k hk
        have hkS := (Finset.mem_filter.mp hk).1
        have hkq := (Finset.mem_filter.mp hk).2
        obtain ⟨hk1,hkK,hkcond⟩ := hS k hkS
        have hle1: 1+420*q ≤ k := by omega
        have hle2: k ≤ r+420*q := by
          rw [hK] at hkK
          omega
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.le_sub_of_add_le hle1,
            Nat.sub_le_of_le_add hle2⟩, ?_⟩
        have e: k = (k-420*q)+420*q := by omega
        rw [e] at hkcond
        exact (P57shiftMul d (k-420*q) q).mp hkcond) (by
        intro k hk k' hk' heq
        have hkS := (Finset.mem_filter.mp hk).1
        have hk'S := (Finset.mem_filter.mp hk').1
        have hkq := (Finset.mem_filter.mp hk).2
        have hk'q := (Finset.mem_filter.mp hk').2
        obtain ⟨hk1,hkK,hkcond⟩ := hS k hkS
        obtain ⟨hk'1,hk'K,hk'cond⟩ := hS k' hk'S
        change k-420*q = k'-420*q at heq
        omega)
    have hEq: (Finset.Icc 1 r).filter (fun a => P57 d a)
        = (Finset.Icc 1 r).filter (fun a => P57 (d % 420) a) := by
      apply Finset.filter_congr
      intro a _
      exact P57mod d a
    calc (S.filter (fun k => ¬ k ≤ 420*q)).card
        ≤ ((Finset.Icc 1 r).filter (fun a => P57 d a)).card := h
      _ = ((Finset.Icc 1 r).filter (fun a => P57 (d % 420) a)).card := by
          rw [hEq]
      _ ≤ 8*r/35+4 := he.2 r hrM
  calc S.card = (S.filter (fun k => k ≤ 420*q)).card
        + (S.filter (fun k => ¬ k ≤ 420*q)).card := hsplit
    _ ≤ q*96+(8*r/35+4) := Nat.add_le_add h1 h2
    _ ≤ 8*K/35+4 := by
        have hdiv: 8*K/35 = 96*q+8*r/35 := by
          rw [hK]
          have e: 8*(420*q+r) = 8*r+35*(96*q) := by ring
          rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 35)]
          omega
        omega

theorem SharpSpace57: ∀ (L: Finset ℕ) (f: ℕ → ℕ) (Y d: ℕ),
    (∀ ℓ ∈ L, 43 ≤ ℓ) →
    (∀ ℓ ∈ L, ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) →
    (∀ ℓ ∈ L, ℓ % 5 ≠ 0) →
    (∀ ℓ ∈ L, ℓ % 7 ≠ 0) →
    (∀ ℓ ∈ L, f ℓ = d → 2*d ∣ ℓ-1) → Odd d → ¬ 3 ∣ d → ¬ 5 ∣ d →
    ¬ 7 ∣ d →
    ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card
      ≤ 4*Y/(35*d)+4 := by
  intro L f Y d h43 hmod hmod5 hmod7 hdvd hodd h3 h5 h7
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
  have hTprop: ∀ k ∈ T, 1 ≤ k ∧ k ≤ Y/(2*d) ∧ P57 d k := by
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
      show P57 d k0
      show ((((2*d*k0+1) % 24 = 1 ∨ (2*d*k0+1) % 24 = 11
          ∨ (2*d*k0+1) % 24 = 17 ∨ (2*d*k0+1) % 24 = 19)
          ∧ (2*d*k0+1) % 5 ≠ 0)
        ∧ (((2*d*k0+1) % 24 = 1 ∨ (2*d*k0+1) % 24 = 11
          ∨ (2*d*k0+1) % 24 = 17 ∨ (2*d*k0+1) % 24 = 19)
          ∧ (2*d*k0+1) % 7 ≠ 0))
      rw [e]
      exact ⟨⟨hmod ℓ hℓL,hmod5 ℓ hℓL⟩,⟨hmod ℓ hℓL,hmod7 ℓ hℓL⟩⟩
  have hle := SharpCount57 d T (Y/(2*d)) hodd h3 h5 h7 hTprop
  have hdivY: 8*(Y/(2*d))/35 ≤ 4*Y/(35*d) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 35*d)]
    have h1: (Y/(2*d))*(2*d) ≤ Y := Nat.div_mul_le_self Y (2*d)
    have h2: (8*(Y/(2*d))/35)*35 ≤ 8*(Y/(2*d)) :=
      Nat.div_mul_le_self (8*(Y/(2*d))) 35
    have e1: (8*(Y/(2*d))/35)*(35*d) = ((8*(Y/(2*d))/35)*35)*d := by ring
    have e2: (8*(Y/(2*d)))*d = 4*((Y/(2*d))*(2*d)) := by ring
    calc (8*(Y/(2*d))/35)*(35*d) = ((8*(Y/(2*d))/35)*35)*d := e1
      _ ≤ (8*(Y/(2*d)))*d := Nat.mul_le_mul_right d h2
      _ = 4*((Y/(2*d))*(2*d)) := e2
      _ ≤ 4*Y := Nat.mul_le_mul_left 4 h1
  omega

theorem M57Slope: ∀ (Y d u: ℕ), u ≤ 4*Y/(35*d)+4 →
    u ≤ 2*Y/(15*d)+2 → 7*u ≤ d+6 →
    u ≤ Nat.sqrt (4*Y/245)+3 := by
  intro Y d u hsp57 hsp5 hsl
  by_cases hu: u ≤ 3
  · omega
  obtain ⟨n,hn⟩: ∃ n, u = 3+n := ⟨u-3,by omega⟩
  subst hn
  by_cases hn1: n ≤ 1
  · have hu4: 3+n = 4 := by omega
    have hdpos: 0 < d := by omega
    have h1: 2 ≤ 2*Y/(15*d) := by omega
    have h2: 2*(15*d) ≤ 2*Y :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 15*d)).mp h1
    have h3: 1 ≤ 4*Y/245 := by omega
    have h4: 1 ≤ Nat.sqrt (4*Y/245) := by
      rw [Nat.le_sqrt]
      omega
    omega
  · have hdpos: 0 < d := by omega
    have h1: (n-1)*(35*d) ≤ 4*Y := by
      have hle: n-1 ≤ 4*Y/(35*d) := by omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 35*d)).mp hle
    have h2: 7*n+15 ≤ d := by omega
    have h3 := Nat.mul_le_mul_left ((n-1)*35) h2
    obtain ⟨m,hm⟩: ∃ m, n = m+2 := ⟨n-2,by omega⟩
    subst hm
    have hkey: 245*((m+2)*(m+2)) ≤ 4*Y := by
      rw [show m+2-1 = m+1 from rfl] at h1 h3
      ring_nf at h1 h3 ⊢
      linarith [h1,h3]
    have h8: (m+2)*(m+2) ≤ 4*Y/245 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 245)]
      nlinarith [hkey]
    have h9: m+2 ≤ Nat.sqrt (4*Y/245) := by
      rw [Nat.le_sqrt]
      exact h8
    omega

theorem M57Rung: ∀ (s d u q c: ℕ), 1 ≤ q → 8 ≤ c →
    u ≤ 4*(10*s^2)/(35*d)+4 →
    u ≤ max ((2*d+1)/q) c → u ≤ max c (Nat.sqrt (16*s^2/(7*q))+3) := by
  intro s d u q c hq hc hsp hr
  by_cases hcu: u ≤ c
  · exact le_max_of_le_left hcu
  have hqd: u ≤ (2*d+1)/q := by
    rcases le_max_iff.mp hr with h|h
    · exact h
    · omega
  obtain ⟨n,hn⟩: ∃ n, u = 3+n := ⟨u-3,by omega⟩
  subst hn
  have hdpos: 0 < d := by
    by_contra h
    interval_cases d
    simp at hsp
    omega
  have h1: (n-1)*(35*d) ≤ 4*(10*s^2) := by
    have hle: n-1 ≤ 4*(10*s^2)/(35*d) := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 35*d)).mp hle
  have hqd2: (3+n)*q ≤ 2*d+1 :=
    (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hqd
  have hqd3: (n+2)*q ≤ 2*d := by
    have e: (3+n)*q = (n+2)*q+q := by ring
    omega
  have h3 := Nat.mul_le_mul_left ((n-1)*35) hqd3
  obtain ⟨m,hm⟩: ∃ m, n = m+2 := ⟨n-2,by omega⟩
  subst hm
  have hkey: 7*q*((m+2)*(m+2)) ≤ 16*s^2 := by
    rw [show m+2-1 = m+1 from rfl] at h1 h3
    have hqm: m ≤ q*m := Nat.le_mul_of_pos_left m hq
    ring_nf at h1 h3 ⊢
    nlinarith [h1,h3,hq,hqm]
  have h8: (m+2)*(m+2) ≤ 16*s^2/(7*q) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 7*q)]
    nlinarith [hkey]
  have h9: m+2 ≤ Nat.sqrt (16*s^2/(7*q)) := by
    rw [Nat.le_sqrt]
    exact h8
  exact le_max_of_le_right (by omega)

theorem M7Rung: ∀ (s d u q c: ℕ), 1 ≤ q → 8 ≤ c →
    u ≤ 10*s^2/(7*d)+2 →
    u ≤ max ((2*d+1)/q) c → u ≤ max c (Nat.sqrt (20*s^2/(7*q))+2) := by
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
  have h1: n*(7*d) ≤ 10*s^2 := by
    have hle: n ≤ 10*s^2/(7*d) := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 7*d)).mp hle
  have hqd2: (2+n)*q ≤ 2*d+1 :=
    (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hqd
  have h3 := Nat.mul_le_mul_left (n*7) (show (2+n)*q-1 ≤ 2*d by omega)
  have hkey: 7*q*(n*n) ≤ 20*s^2 := by nlinarith [h1,h3,hq,hc]
  have h8: n*n ≤ 20*s^2/(7*q) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 7*q)]
    nlinarith [hkey]
  have h9: n ≤ Nat.sqrt (20*s^2/(7*q)) := by
    rw [Nat.le_sqrt]
    exact h8
  exact le_max_of_le_right (by omega)

theorem WBn: ∀ X w d: ℕ, d^4*50≤663*X → d^5*10≤17343*X →
    d^9≤10600*X^2 → d^17≤1170320*X^4 →
    d^39≤110172446671147734642461*X^8 →
    663*X<50*(w+1)^4 ∨ 10600*X^2<(w+1)^9
    ∨ 1170320*X^4<(w+1)^17
    ∨ 110172446671147734642461*X^8<(w+1)^39 → d≤w := by
  intro X w d h4 h5 h9 h17 h39 hw
  by_contra hcon
  push_neg at hcon
  rcases hw with hw|hw|hw|hw
  · have hpow: (w+1)^4≤d^4 := Nat.pow_le_pow_left (by omega) 4
    omega
  · have hpow: (w+1)^9≤d^9 := Nat.pow_le_pow_left (by omega) 9
    omega
  · have hpow: (w+1)^17≤d^17 := Nat.pow_le_pow_left (by omega) 17
    omega
  · have hpow: (w+1)^39≤d^39 := Nat.pow_le_pow_left (by omega) 39
    omega

theorem RTC57: ∀ s d u: ℕ, u ≤ 2*(10*s^2)/(15*d)+2 →
    u ≤ 4*(10*s^2)/(35*d)+4 → u ≤ (d+6)/7 → u ≤ max ((2*d+1)/29) 61 → u ≤ max ((2*d+1)/33) 71 → u ≤ max ((2*d+1)/37) 132 → u ≤ max ((2*d+1)/41) 248 → u ≤ max ((2*d+1)/45) 470 → u ≤ max ((2*d+1)/49) 893 → u ≤ max ((2*d+1)/53) 1707 → u ≤ max ((2*d+1)/57) 3273 → u ≤ max ((2*d+1)/61) 6298 → u ≤ max ((2*d+1)/65) 12149 → u ≤ max ((2*d+1)/69) 23495 → u ≤ max ((2*d+1)/73) 45532 → u ≤ max ((2*d+1)/81) 181337 →
    u ≤ RC57 s := by
  intro s d u hsp5 hsp57 hsl h29 h33 h37 h41 h45 h49 h53 h57 h61 h65 h69 h73 h81
  show u ≤ (Nat.min (Nat.sqrt (8*s^2/49)+3) (Nat.min (Nat.max 61 (Nat.sqrt (16*s^2/203)+3)) (Nat.min (Nat.max 71 (Nat.sqrt (16*s^2/231)+3)) (Nat.min (Nat.max 132 (Nat.sqrt (16*s^2/259)+3)) (Nat.min (Nat.max 248 (Nat.sqrt (16*s^2/287)+3)) (Nat.min (Nat.max 470 (Nat.sqrt (16*s^2/315)+3)) (Nat.min (Nat.max 893 (Nat.sqrt (16*s^2/343)+3)) (Nat.min (Nat.max 1707 (Nat.sqrt (16*s^2/371)+3)) (Nat.min (Nat.max 3273 (Nat.sqrt (16*s^2/399)+3)) (Nat.min (Nat.max 6298 (Nat.sqrt (16*s^2/427)+3)) (Nat.min (Nat.max 12149 (Nat.sqrt (16*s^2/455)+3)) (Nat.min (Nat.max 23495 (Nat.sqrt (16*s^2/483)+3)) (Nat.min (Nat.max 45532 (Nat.sqrt (16*s^2/511)+3)) (Nat.max 181337 (Nat.sqrt (16*s^2/567)+3)))))))))))))))
  have hslope: u ≤ Nat.sqrt (8*s^2/49)+3 := by
    have h := M57Slope (10*s^2) d u hsp57 hsp5 (by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 7)).mp hsl
      omega)
    have e: 4*(10*s^2)/245 = 8*s^2/49 := by
      have hx: ∀ x: ℕ, (4*(10*x))/245 = (8*x)/49 := by intro x; omega
      exact hx (s^2)
    rwa [e] at h
  exact le_min hslope (le_min (M57Rung s d u 29 61 (by norm_num) (by norm_num) hsp57 h29) (le_min (M57Rung s d u 33 71 (by norm_num) (by norm_num) hsp57 h33) (le_min (M57Rung s d u 37 132 (by norm_num) (by norm_num) hsp57 h37) (le_min (M57Rung s d u 41 248 (by norm_num) (by norm_num) hsp57 h41) (le_min (M57Rung s d u 45 470 (by norm_num) (by norm_num) hsp57 h45) (le_min (M57Rung s d u 49 893 (by norm_num) (by norm_num) hsp57 h49) (le_min (M57Rung s d u 53 1707 (by norm_num) (by norm_num) hsp57 h53) (le_min (M57Rung s d u 57 3273 (by norm_num) (by norm_num) hsp57 h57) (le_min (M57Rung s d u 61 6298 (by norm_num) (by norm_num) hsp57 h61) (le_min (M57Rung s d u 65 12149 (by norm_num) (by norm_num) hsp57 h65) (le_min (M57Rung s d u 69 23495 (by norm_num) (by norm_num) hsp57 h69) (le_min (M57Rung s d u 73 45532 (by norm_num) (by norm_num) hsp57 h73) (M57Rung s d u 81 181337 (by norm_num) (by norm_num) hsp57 h81)))))))))))))

theorem RTC7: ∀ s d u: ℕ, u ≤ 10*s^2/(7*d)+2 → u ≤ (d+6)/7 →
    u ≤ max ((2*d+1)/29) 61 → u ≤ max ((2*d+1)/33) 71 → u ≤ max ((2*d+1)/37) 132 → u ≤ max ((2*d+1)/41) 248 → u ≤ max ((2*d+1)/45) 470 → u ≤ max ((2*d+1)/49) 893 → u ≤ max ((2*d+1)/53) 1707 → u ≤ max ((2*d+1)/57) 3273 → u ≤ max ((2*d+1)/61) 6298 → u ≤ max ((2*d+1)/65) 12149 → u ≤ max ((2*d+1)/69) 23495 → u ≤ max ((2*d+1)/73) 45532 → u ≤ max ((2*d+1)/81) 181337 → u ≤ RC7S s := by
  intro s d u hsp7 hsl h29 h33 h37 h41 h45 h49 h53 h57 h61 h65 h69 h73 h81
  show u ≤ (Nat.min (Nat.sqrt (10*s^2/49)+2) (Nat.min (Nat.max 61 (Nat.sqrt (20*s^2/203)+2)) (Nat.min (Nat.max 71 (Nat.sqrt (20*s^2/231)+2)) (Nat.min (Nat.max 132 (Nat.sqrt (20*s^2/259)+2)) (Nat.min (Nat.max 248 (Nat.sqrt (20*s^2/287)+2)) (Nat.min (Nat.max 470 (Nat.sqrt (20*s^2/315)+2)) (Nat.min (Nat.max 893 (Nat.sqrt (20*s^2/343)+2)) (Nat.min (Nat.max 1707 (Nat.sqrt (20*s^2/371)+2)) (Nat.min (Nat.max 3273 (Nat.sqrt (20*s^2/399)+2)) (Nat.min (Nat.max 6298 (Nat.sqrt (20*s^2/427)+2)) (Nat.min (Nat.max 12149 (Nat.sqrt (20*s^2/455)+2)) (Nat.min (Nat.max 23495 (Nat.sqrt (20*s^2/483)+2)) (Nat.min (Nat.max 45532 (Nat.sqrt (20*s^2/511)+2)) (Nat.max 181337 (Nat.sqrt (20*s^2/567)+2)))))))))))))))
  have hslope: u ≤ Nat.sqrt (10*s^2/49)+2 := by
    have h := M7SlopeS (10*s^2) d u hsp7 (by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 7)).mp hsl
      omega)
    exact h
  exact le_min hslope (le_min (M7Rung s d u 29 61 (by norm_num) (by norm_num) hsp7 h29) (le_min (M7Rung s d u 33 71 (by norm_num) (by norm_num) hsp7 h33) (le_min (M7Rung s d u 37 132 (by norm_num) (by norm_num) hsp7 h37) (le_min (M7Rung s d u 41 248 (by norm_num) (by norm_num) hsp7 h41) (le_min (M7Rung s d u 45 470 (by norm_num) (by norm_num) hsp7 h45) (le_min (M7Rung s d u 49 893 (by norm_num) (by norm_num) hsp7 h49) (le_min (M7Rung s d u 53 1707 (by norm_num) (by norm_num) hsp7 h53) (le_min (M7Rung s d u 57 3273 (by norm_num) (by norm_num) hsp7 h57) (le_min (M7Rung s d u 61 6298 (by norm_num) (by norm_num) hsp7 h61) (le_min (M7Rung s d u 65 12149 (by norm_num) (by norm_num) hsp7 h65) (le_min (M7Rung s d u 69 23495 (by norm_num) (by norm_num) hsp7 h69) (le_min (M7Rung s d u 73 45532 (by norm_num) (by norm_num) hsp7 h73) (M7Rung s d u 81 181337 (by norm_num) (by norm_num) hsp7 h81)))))))))))))

theorem TD57leRC57: ∀ s d: ℕ, ¬ 5∣d → ¬ 7∣d → TD57 s d ≤ RC57 s := by
  intro s d h5 h7
  rw [TD57,if_neg h5,if_neg h7]
  show RT57S s d ≤ RC57 s
  exact RTC57 s d _ (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_rfl))))))))))))))))))

theorem TD57leRC7: ∀ s d: ℕ, 5∣d → ¬ 7∣d → TD57 s d ≤ RC7S s := by
  intro s d h5 h7
  rw [TD57,if_pos h5,if_neg h7]
  show RT7S s d ≤ RC7S s
  exact RTC7 s d _ (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))))))))) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_rfl))))))))))))))))))

theorem TD57leRC5: ∀ s d: ℕ, ¬ 5∣d → 7∣d → TD57 s d ≤ RC5S s := by
  intro s d h5 h7
  rw [TD57,if_neg h5,if_pos h7]
  have h := TDleRC5SS s d h5
  rw [TDS,if_neg h5] at h
  exact h

theorem TD57leRC: ∀ s d: ℕ, 5∣d → 7∣d → TD57 s d ≤ RC s := by
  intro s d h5 h7
  rw [TD57,if_pos h5,if_pos h7]
  have h := TDleRCS s d
  rw [TDS,if_pos h5] at h
  exact h

theorem TD57leTDS: ∀ s d: ℕ, TD57 s d ≤ TDS s d := by
  intro s d
  by_cases h5: 5∣d
  · by_cases h7: 7∣d
    · rw [TD57,if_pos h5,if_pos h7,TDS,if_pos h5]
    · rw [TD57,if_pos h5,if_neg h7,TDS,if_pos h5]
      show RT7S s d ≤ RT s d
      exact min_le_left _ _
  · by_cases h7: 7∣d
    · rw [TD57,if_neg h5,if_pos h7,TDS,if_neg h5]
    · rw [TD57,if_neg h5,if_neg h7,TDS,if_neg h5]
      show RT57S s d ≤ RT5S s d
      exact min_le_left _ _

theorem TD57leSM: ∀ a s d: ℕ, d ≤ a*s → TD57 s d ≤ SM a s :=
  fun a s d hd => le_trans (TD57leTDS s d) (TDleSMS a s d hd)

theorem RCS57: ∀ (B: ℕ) (L D: Finset ℕ) (w w5 w7 w35 s: ℕ),
    (L.filter (fun ℓ=>ℓ≤10*s^2)).card ≤ ∑ d ∈ D,TD57 s d →
    (D.filter (fun d=>5∣d)).card ≤ w5 →
    (D.filter (fun d=>7∣d)).card ≤ w7 →
    (D.filter (fun d=>35∣d)).card ≤ w35 →
    D.card≤w→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1→
    (D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1→
    (D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1→0 < s→
    (L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RP57 B w w5 w7 w35 s := by
  intro B L D w w5 w7 w35 s hg hw5 hw7 hw35 hwD hl5 hl7 hl10 hs
  have hterm: ∀ d: ℕ,TD57 s d ≤ min (TD57 s d) (RC57 s)
      + (if 5∣d then RC7S s-RC57 s else 0)
      + (if 7∣d then RC5S s-RC57 s else 0)
      + (if 35∣d then RC s+RC57 s-RC7S s-RC5S s else 0) := by
    intro d
    by_cases h5: 5∣d
    · by_cases h7: 7∣d
      · have h35: 35∣d := by
          obtain ⟨a,ha⟩ := h5
          have h7a: 7∣a := by
            have h: 7∣5*a := by
              rw [← ha]
              exact h7
            rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h|h
            · norm_num at h
            · exact h
          obtain ⟨c,hc⟩ := h7a
          use c
          omega
        rw [if_pos h5,if_pos h7,if_pos h35]
        have h1 := TD57leRC s d h5 h7
        omega
      · have h35: ¬ 35∣d := by
          intro h
          apply h7
          obtain ⟨a,ha⟩ := h
          use 5*a
          omega
        rw [if_pos h5,if_neg h7,if_neg h35]
        have h1 := TD57leRC7 s d h5 h7
        omega
    · by_cases h7: 7∣d
      · have h35: ¬ 35∣d := by
          intro h
          apply h5
          obtain ⟨a,ha⟩ := h
          use 7*a
          omega
        rw [if_neg h5,if_pos h7,if_neg h35]
        have h1 := TD57leRC5 s d h5 h7
        omega
      · have h35: ¬ 35∣d := by
          intro h
          apply h5
          obtain ⟨a,ha⟩ := h
          use 7*a
          omega
        rw [if_neg h5,if_neg h7,if_neg h35]
        have h1 := TD57leRC57 s d h5 h7
        omega
  have hsum: ∑ d ∈ D,TD57 s d ≤ (∑ d ∈ D,min (TD57 s d) (RC57 s))
      + w5*(RC7S s-RC57 s)+w7*(RC5S s-RC57 s)
      + w35*(RC s+RC57 s-RC7S s-RC5S s) := by
    calc ∑ d ∈ D,TD57 s d
        ≤ ∑ d ∈ D,(min (TD57 s d) (RC57 s)
            + (if 5∣d then RC7S s-RC57 s else 0)
            + (if 7∣d then RC5S s-RC57 s else 0)
            + (if 35∣d then RC s+RC57 s-RC7S s-RC5S s else 0)) :=
          Finset.sum_le_sum (fun d _=>hterm d)
      _ = (∑ d ∈ D,min (TD57 s d) (RC57 s))
          + (∑ d ∈ D,(if 5∣d then RC7S s-RC57 s else 0))
          + (∑ d ∈ D,(if 7∣d then RC5S s-RC57 s else 0))
          + (∑ d ∈ D,(if 35∣d then RC s+RC57 s-RC7S s-RC5S s else 0)) := by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
            Finset.sum_add_distrib]
      _ = (∑ d ∈ D,min (TD57 s d) (RC57 s))
          + (D.filter (fun d=>5∣d)).card*(RC7S s-RC57 s)
          + (D.filter (fun d=>7∣d)).card*(RC5S s-RC57 s)
          + (D.filter (fun d=>35∣d)).card*(RC s+RC57 s-RC7S s-RC5S s) := by
          congr 1
          · congr 1
            · congr 1
              rw [← Finset.sum_filter]
              simp [Finset.sum_const,smul_eq_mul]
            · rw [← Finset.sum_filter]
              simp [Finset.sum_const,smul_eq_mul]
          · rw [← Finset.sum_filter]
            simp [Finset.sum_const,smul_eq_mul]
      _ ≤ (∑ d ∈ D,min (TD57 s d) (RC57 s))
          + w5*(RC7S s-RC57 s)+w7*(RC5S s-RC57 s)
          + w35*(RC s+RC57 s-RC7S s-RC5S s) := by
          have ha := Nat.mul_le_mul_right (RC7S s-RC57 s) hw5
          have hb := Nat.mul_le_mul_right (RC5S s-RC57 s) hw7
          have hc := Nat.mul_le_mul_right (RC s+RC57 s-RC7S s-RC5S s) hw35
          omega
  have hgen := RCSgen B D w s (fun d=>min (TD57 s d) (RC57 s)) (RC57 s)
    (fun d=>min_le_right _ _)
    (fun a d hd=>le_min (le_trans (min_le_left _ _) (TD57leSM a s d hd))
      (min_le_right _ _))
    hwD hl5 hl7 hl10 hs
  show (L.filter (fun ℓ=>ℓ≤10*s^2)).card ≤ RP57 B w w5 w7 w35 s
  unfold RP57
  omega

theorem RTL57: ∀ (B: ℕ) (L D: Finset ℕ)
    (w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ),
    (∏ ℓ ∈ L,ℓ)≤3^B→(∀ ℓ ∈ L,43 ≤ ℓ) → s1 ≤ s2 → s2 ≤ s3 → s3 ≤ s4 →
    s4 ≤ s5 → s5 ≤ s6 → s6 ≤ s7 → s7 ≤ s8 → k0 ≤ k1 → k1 ≤ k2 →
    k2 ≤ k3 → k3 ≤ k4 → k4 ≤ k5 → k5 ≤ k6 → k6 ≤ k7 → k7 ≤ k8→
    3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→
    3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→
    3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→
    (∀ s: ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RP57 B w w5 w7 w35 s)→
    (∑ ℓ∈ L,if ℓ≤10*s1^2 then k0 else if ℓ≤10*s2^2 then k1
      else if ℓ≤10*s3^2 then k2 else if ℓ≤10*s4^2 then k3
      else if ℓ≤10*s5^2 then k4 else if ℓ≤10*s6^2 then k5
      else if ℓ≤10*s7^2 then k6 else if ℓ≤10*s8^2 then k7 else k8)≤ m * B
    ∧ k8 * L.card≤ m * B+(k1-k0)*RP57 B w w5 w7 w35 s1
      +(k2-k1)*RP57 B w w5 w7 w35 s2+(k3-k2)*RP57 B w w5 w7 w35 s3
      +(k4-k3)*RP57 B w w5 w7 w35 s4+(k5-k4)*RP57 B w w5 w7 w35 s5
      +(k6-k5)*RP57 B w w5 w7 w35 s6+(k7-k6)*RP57 B w w5 w7 w35 s7
      +(k8-k7)*RP57 B w w5 w7 w35 s8 := by
  intro B L D w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8
    k0 k1 k2 k3 k4 k5 k6 k7 k8 hprod h43 hs12 hs23 hs34 hs45 hs56 hs67 hs78
    hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hcard
  exact EBRationalEight L B m (10*s1^2) (10*s2^2) (10*s3^2) (10*s4^2)
    (10*s5^2) (10*s6^2) (10*s7^2) (10*s8^2) k0 k1 k2 k3 k4 k5 k6 k7 k8
    (RP57 B w w5 w7 w35 s1) (RP57 B w w5 w7 w35 s2)
    (RP57 B w w5 w7 w35 s3) (RP57 B w w5 w7 w35 s4)
    (RP57 B w w5 w7 w35 s5) (RP57 B w w5 w7 w35 s6)
    (RP57 B w w5 w7 w35 s7) (RP57 B w w5 w7 w35 s8) hprod h43
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs12 2))
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs23 2))
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs34 2))
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs45 2))
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs56 2))
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs67 2))
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs78 2))
    hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
    (hcard s1) (hcard s2) (hcard s3) (hcard s4)
    (hcard s5) (hcard s6) (hcard s7) (hcard s8)

theorem RTermSum57: ∀ (L: Finset ℕ) (s: ℕ) (D': Finset ℕ) (f': ℕ → ℕ),
    (∀ ℓ ∈ L,43 ≤ ℓ) →
    (∀ ℓ ∈ L,ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) →
    (∀ ℓ ∈ L,ℓ % 5 ≠ 0) →
    (∀ ℓ ∈ L,ℓ % 7 ≠ 0) →
    (∀ d ∈ D',7 ≤ d ∧ ¬ 3 ∣ d ∧ Odd d) →
    (∀ ℓ ∈ L,f' ℓ ∈ D' ∧ ℓ∣2^(f' ℓ)+1∧2*f' ℓ ∣ ℓ-1) →
      (∀ d ∈ D',7*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤d+6) →
      (∀ d ∈ D',15*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+17) →
      (∀ d ∈ D',8*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤d+13) →
      (∀ d ∈ D',483≤d→29*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',1031≤d→33*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',2184≤d→37*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',4599≤d→41*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',9636≤d→45*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',20109≤d→49*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',41828≤d→53*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',86755≤d→57*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',179495≤d→61*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',370574≤d→65*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',763613≤d→69*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',1570869≤d→73*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (∀ d ∈ D',6618827≤d→81*((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter (fun ℓ=>f' ℓ = d)).card≤2*d+1) →
      (L.filter (fun ℓ=>ℓ ≤ 10*s^2)).card ≤ ∑ d ∈ D',TD57 s d := by
  intro L s D' f' h43 hmod hmod5 hmod7 hDp' hfD'
    g7 g15 g8 g29 g33 g37 g41 g45 g49 g53 g57 g61 g65 g69 g73 g81
  have hpart: (∑ d ∈ D',((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter
        (fun ℓ=>f' ℓ = d)).card)
      = (L.filter (fun ℓ=>ℓ ≤ 10*s^2)).card :=
    (Finset.card_eq_sum_card_fiberwise (fun ℓ hℓ=>
      (hfD' ℓ (Finset.mem_filter.mp hℓ).1).1)).symm
  rw [← hpart]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hd7,hd3,hdodd⟩ := hDp' d hd
  have hdvd: ∀ ℓ ∈ L, f' ℓ = d → 2*d ∣ ℓ-1 :=
    fun ℓ hℓ hfeq => by
      have h := (hfD' ℓ hℓ).2.2
      rw [hfeq] at h
      exact h
  have hsp := RSpace L f' (10*s^2) d hmod hdvd hdodd hd3
  have hsqrt := RSlope (10*s^2) d _ hsp (g7 d hd)
  have hcap := RCap13 d _ (g7 d hd) (g15 d hd) (g8 d hd)
    (fun h=>g29 d hd h) (fun h=>g33 d hd h) (fun h=>g37 d hd h) (fun h=>g41 d hd h) (fun h=>g45 d hd h) (fun h=>g49 d hd h) (fun h=>g53 d hd h) (fun h=>g57 d hd h) (fun h=>g61 d hd h) (fun h=>g65 d hd h) (fun h=>g69 d hd h) (fun h=>g73 d hd h) (fun h=>g81 d hd h)
  have hRT: ((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter
        (fun ℓ=>f' ℓ = d)).card ≤ RT s d := by
    show _ ≤ min (min (10*s^2/(6*d)+4) (Nat.sqrt (10*s^2/42)+5))
      (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8)
        (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71)
        (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248)
        (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893)
        (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273)
        (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149)
        (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532)
        (max ((2*d+1)/81) 181337))))))))))))))))
    exact le_min (le_min hsp hsqrt) hcap
  by_cases h5: 5∣d
  · by_cases h7: 7∣d
    · rw [TD57,if_pos h5,if_pos h7]
      exact hRT
    · rw [TD57,if_pos h5,if_neg h7]
      show _ ≤ RT7S s d
      have hsp7 := SharpSpace7 L f' (10*s^2) d h43 hmod hmod7 hdvd
        hdodd hd3 h7
      have hsqrt7 := M7SlopeS (10*s^2) d _ hsp7 (g7 d hd)
      exact le_min hRT (le_min hsp7 hsqrt7)
  · have hsp5 := SharpSpace5 L f' (10*s^2) d h43 hmod hmod5 hdvd
      hdodd hd3 h5
    have hsqrt5 := M5SlopeS (10*s^2) d _ hsp5 (g7 d hd)
    have hRT5: ((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter
          (fun ℓ=>f' ℓ = d)).card ≤ RT5S s d := by
      show _ ≤ min (min (10*s^2/(6*d)+4)
          (min (Nat.sqrt (10*s^2/42)+5)
            (min (2*(10*s^2)/(15*d)+2) (Nat.sqrt (2*(10*s^2)/105)+2))))
        (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8)
          (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71)
          (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248)
          (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893)
          (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273)
          (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149)
          (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532)
          (max ((2*d+1)/81) 181337))))))))))))))))
      exact le_min (le_min hsp (le_min hsqrt (le_min hsp5 hsqrt5))) hcap
    by_cases h7: 7∣d
    · rw [TD57,if_neg h5,if_pos h7]
      exact hRT5
    · rw [TD57,if_neg h5,if_neg h7]
      show _ ≤ RT57S s d
      have hsp7 := SharpSpace7 L f' (10*s^2) d h43 hmod hmod7 hdvd
        hdodd hd3 h7
      have hsqrt7 := M7SlopeS (10*s^2) d _ hsp7 (g7 d hd)
      have hsp57 := SharpSpace57 L f' (10*s^2) d h43 hmod hmod5 hmod7
        hdvd hdodd hd3 h5 h7
      have hsqrt57: ((L.filter (fun ℓ=>ℓ ≤ 10*s^2)).filter
            (fun ℓ=>f' ℓ = d)).card
          ≤ Nat.sqrt (4*(10*s^2)/245)+4 := by
        have h := M57Slope (10*s^2) d _ hsp57 hsp5 (g7 d hd)
        omega
      exact le_min hRT5 (le_min hsp7 (le_min hsqrt7
        (le_min hsp57 hsqrt57)))

theorem RSP57: ∀ (B: ℕ) (L D: Finset ℕ),
    (∀ s: ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card ≤ ∑ d ∈ D,TD57 s d) →
    (∀ w: ℕ,
      1170320*((8*B+11)/5)^4<(w+2)^17
      ∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 → D.card≤w) →
    (∀ w5: ℕ,
      1170320*((8*B+11)/25)^4<(w5+2)^17
      ∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39 →
      (D.filter (fun d=>5∣d)).card≤w5) →
    (∀ w7: ℕ,
      1170320*((8*B+11)/35)^4<(w7+1)^17
      ∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39 →
      (D.filter (fun d=>7∣d)).card≤w7) →
    (∀ w35: ℕ,663*((8*B+11)/175)<50*(w35+1)^4
      ∨1170320*((8*B+11)/175)^4<(w35+1)^17
      ∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39 →
      (D.filter (fun d=>35∣d)).card≤w35) →
    (∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1) →
    (∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1) →
    (∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1) →
    (∏ ℓ ∈ L,ℓ)≤3^B → (∀ ℓ ∈ L,43 ≤ ℓ) →
    ∀ w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8
      k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ, ∀ F: ℕ→ ℕ,
    (∀ s: ℕ, F s = RP57 B w w5 w7 w35 s) →
    1170320*((8*B+11)/5)^4<(w+2)^17
      ∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 →
    1170320*((8*B+11)/25)^4<(w5+2)^17
      ∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39 →
    1170320*((8*B+11)/35)^4<(w7+1)^17
      ∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39 →
    663*((8*B+11)/175)<50*(w35+1)^4
      ∨1170320*((8*B+11)/175)^4<(w35+1)^17
      ∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39 →
    s1≤ s2→s2≤ s3→s3≤ s4→s4≤ s5→s5≤ s6→s6≤ s7→s7≤ s8→
    k0≤ k1→k1≤ k2→k2≤ k3→k3≤ k4→k4≤ k5→k5≤ k6→k6≤ k7→k7≤ k8→
    3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→
    3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→
    3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→
    (∑ ℓ∈ L,if ℓ≤10*s1^2 then k0 else if ℓ≤10*s2^2 then k1
      else if ℓ≤10*s3^2 then k2 else if ℓ≤10*s4^2 then k3
      else if ℓ≤10*s5^2 then k4 else if ℓ≤10*s6^2 then k5
      else if ℓ≤10*s7^2 then k6 else if ℓ≤10*s8^2 then k7 else k8)≤ m * B
    ∧ k8 * L.card≤ m * B+(k1-k0)*F s1+(k2-k1)*F s2+(k3-k2)*F s3
      +(k4-k3)*F s4+(k5-k4)*F s5+(k6-k5)*F s6+(k7-k6)*F s7
      +(k8-k7)*F s8 := by
  intro B L D hsumm hzq hzq5 hzq7 hzq35 hl5 hl7 hl10 hprod h43
    w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF
    hw hw5 hw7 hw35 hs12 hs23 hs34 hs45 hs56 hs67 hs78
    hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
  have hcard: ∀ s: ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card
      ≤RP57 B w w5 w7 w35 s := by
    intro s
    by_cases hs: 0 < s
    · exact RCS57 B L D w w5 w7 w35 s (hsumm s) (hzq5 w5 hw5)
        (hzq7 w7 hw7) (hzq35 w35 hw35) (hzq w hw)
        (hl5 s hs) (hl7 s hs) (hl10 s hs) hs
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
  have h := RTL57 B L D w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8
    k0 k1 k2 k3 k4 k5 k6 k7 k8 hprod h43 hs12 hs23 hs34 hs45 hs56 hs67 hs78
    hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hcard
  have hEF: ∀ s: ℕ,F s = RP57 B w w5 w7 w35 s := hF
  rw [← hEF s1,← hEF s2,← hEF s3,← hEF s4,← hEF s5,← hEF s6,
    ← hEF s7,← hEF s8] at h
  exact h

theorem Fiber57Pack: ∀ (L: Finset ℕ) (Y: ℕ) (D: Finset ℕ) (f: ℕ → ℕ),
    (∀ ℓ ∈ L, 43 ≤ ℓ) →
    (∀ ℓ ∈ L, ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) →
    (∀ ℓ ∈ L, ℓ % 5 ≠ 0) → (∀ ℓ ∈ L, ℓ % 7 ≠ 0) →
    (∀ d ∈ D, ¬ 3 ∣ d ∧ Odd d) →
    (∀ d: ℕ, ∀ ℓ ∈ L, f ℓ = d → 2*d ∣ ℓ-1) →
    (∀ d ∈ D,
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
      ∧ (6618827 ≤ d → 81*m ≤ 2*d+1)) →
    ∀ d ∈ D,
      let m := ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card;
      m ≤ Y/(6*d)+4 ∧ (¬ 5 ∣ d → m ≤ 2*Y/(15*d)+2)
      ∧ (¬ 7 ∣ d → m ≤ Y/(7*d)+2)
      ∧ (¬ 5 ∣ d → ¬ 7 ∣ d → m ≤ 4*Y/(35*d)+4)
      ∧ (¬ 5 ∣ d → ¬ 7 ∣ d → m ≤ Nat.sqrt (4*Y/245)+3)
      ∧ 7*m ≤ d+6 ∧ 15*m ≤ 2*d+17 ∧ 8*m ≤ d+13 := by
  intro L Y D f h43 hmod hmod5 hmod7 hDp hdvd hfiber d hd
  have hspace57: ¬ 5 ∣ d → ¬ 7 ∣ d →
      ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card
        ≤ 4*Y/(35*d)+4 :=
    fun h5 h7 => SharpSpace57 L f Y d h43 hmod hmod5 hmod7
      (hdvd d) (hDp d hd).2 (hDp d hd).1 h5 h7
  exact ⟨(hfiber d hd).1,(hfiber d hd).2.1,(hfiber d hd).2.2.1,
    fun h5 h7 => hspace57 h5 h7,
    fun h5 h7 => M57Slope Y d _ (hspace57 h5 h7)
      ((hfiber d hd).2.1 h5) (hfiber d hd).2.2.2.2.2.1,
    (hfiber d hd).2.2.2.2.2.1,(hfiber d hd).2.2.2.2.2.2.1,
    (hfiber d hd).2.2.2.2.2.2.2.1⟩


theorem TradeConv57: ∀ (B: ℕ) (F: ℕ → ℕ) (w w5 w7 w35: ℕ),
    (∀ s: ℕ, F s = (let c:=Nat.min (Nat.sqrt (8*s^2/49)+3) (Nat.min (Nat.max 61 (Nat.sqrt (16*s^2/203)+3)) (Nat.min (Nat.max 71 (Nat.sqrt (16*s^2/231)+3)) (Nat.min (Nat.max 132 (Nat.sqrt (16*s^2/259)+3)) (Nat.min (Nat.max 248 (Nat.sqrt (16*s^2/287)+3)) (Nat.min (Nat.max 470 (Nat.sqrt (16*s^2/315)+3)) (Nat.min (Nat.max 893 (Nat.sqrt (16*s^2/343)+3)) (Nat.min (Nat.max 1707 (Nat.sqrt (16*s^2/371)+3)) (Nat.min (Nat.max 3273 (Nat.sqrt (16*s^2/399)+3)) (Nat.min (Nat.max 6298 (Nat.sqrt (16*s^2/427)+3)) (Nat.min (Nat.max 12149 (Nat.sqrt (16*s^2/455)+3)) (Nat.min (Nat.max 23495 (Nat.sqrt (16*s^2/483)+3)) (Nat.min (Nat.max 45532 (Nat.sqrt (16*s^2/511)+3)) (Nat.max 181337 (Nat.sqrt (16*s^2/567)+3))))))))))))));let c5:=Nat.min (Nat.sqrt (4*s^2/21)+2) (Nat.min (Nat.max 61 (Nat.sqrt (8*s^2/87)+2)) (Nat.min (Nat.max 71 (Nat.sqrt (8*s^2/99)+2)) (Nat.min (Nat.max 132 (Nat.sqrt (8*s^2/111)+2)) (Nat.min (Nat.max 248 (Nat.sqrt (8*s^2/123)+2)) (Nat.min (Nat.max 470 (Nat.sqrt (8*s^2/135)+2)) (Nat.min (Nat.max 893 (Nat.sqrt (8*s^2/147)+2)) (Nat.min (Nat.max 1707 (Nat.sqrt (8*s^2/159)+2)) (Nat.min (Nat.max 3273 (Nat.sqrt (8*s^2/171)+2)) (Nat.min (Nat.max 6298 (Nat.sqrt (8*s^2/183)+2)) (Nat.min (Nat.max 12149 (Nat.sqrt (8*s^2/195)+2)) (Nat.min (Nat.max 23495 (Nat.sqrt (8*s^2/207)+2)) (Nat.min (Nat.max 45532 (Nat.sqrt (8*s^2/219)+2)) (Nat.max 181337 (Nat.sqrt (8*s^2/243)+2))))))))))))));let c7:=Nat.min (Nat.sqrt (10*s^2/49)+2) (Nat.min (Nat.max 61 (Nat.sqrt (20*s^2/203)+2)) (Nat.min (Nat.max 71 (Nat.sqrt (20*s^2/231)+2)) (Nat.min (Nat.max 132 (Nat.sqrt (20*s^2/259)+2)) (Nat.min (Nat.max 248 (Nat.sqrt (20*s^2/287)+2)) (Nat.min (Nat.max 470 (Nat.sqrt (20*s^2/315)+2)) (Nat.min (Nat.max 893 (Nat.sqrt (20*s^2/343)+2)) (Nat.min (Nat.max 1707 (Nat.sqrt (20*s^2/371)+2)) (Nat.min (Nat.max 3273 (Nat.sqrt (20*s^2/399)+2)) (Nat.min (Nat.max 6298 (Nat.sqrt (20*s^2/427)+2)) (Nat.min (Nat.max 12149 (Nat.sqrt (20*s^2/455)+2)) (Nat.min (Nat.max 23495 (Nat.sqrt (20*s^2/483)+2)) (Nat.min (Nat.max 45532 (Nat.sqrt (20*s^2/511)+2)) (Nat.max 181337 (Nat.sqrt (20*s^2/567)+2))))))))))))));let e:=Nat.min (Nat.sqrt (5*s^2/21)+5) (Nat.min (Nat.max 61 (Nat.sqrt (10*s^2/87)+5)) (Nat.min (Nat.max 71 (Nat.sqrt (10*s^2/99)+5)) (Nat.min (Nat.max 132 (Nat.sqrt (10*s^2/111)+5)) (Nat.min (Nat.max 248 (Nat.sqrt (10*s^2/123)+5)) (Nat.min (Nat.max 470 (Nat.sqrt (10*s^2/135)+5)) (Nat.min (Nat.max 893 (Nat.sqrt (10*s^2/147)+5)) (Nat.min (Nat.max 1707 (Nat.sqrt (10*s^2/159)+5)) (Nat.min (Nat.max 3273 (Nat.sqrt (10*s^2/171)+5)) (Nat.min (Nat.max 6298 (Nat.sqrt (10*s^2/183)+5)) (Nat.min (Nat.max 12149 (Nat.sqrt (10*s^2/195)+5)) (Nat.min (Nat.max 23495 (Nat.sqrt (10*s^2/207)+5)) (Nat.min (Nat.max 45532 (Nat.sqrt (10*s^2/219)+5)) (Nat.max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))));(w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (min (max ((2*(5*s)+1)/65) 12149) (min (max ((2*(5*s)+1)/69) 23495) (min (max ((2*(5*s)+1)/73) 45532) (max ((2*(5*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (min (max ((2*(7*s)+1)/65) 12149) (min (max ((2*(7*s)+1)/69) 23495) (min (max ((2*(7*s)+1)/73) 45532) (max ((2*(7*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (min (max ((2*(10*s)+1)/65) 12149) (min (max ((2*(10*s)+1)/69) 23495) (min (max ((2*(10*s)+1)/73) 45532) (max ((2*(10*s)+1)/81) 181337)))))))))))))) c+min w ((8*B+11)/(150*s)+1)*c+w5*(c7-c)+w7*(c5-c)+w35*(e+c-c7-c5))) →
    ∀ s: ℕ, F s = RP57 B w w5 w7 w35 s := by
  intro B F w w5 w7 w35 hF s
  rw [hF s]
  exact (RPEq57 B w w5 w7 w35 s).symm

theorem SummPack57: ∀ (L D: Finset ℕ),
    (∀ ℓ ∈ L, 43 ≤ ℓ) →
    (∀ ℓ ∈ L, ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) →
    (∀ ℓ ∈ L, ℓ % 5 ≠ 0) → (∀ ℓ ∈ L, ℓ % 7 ≠ 0) →
    (∀ s: ℕ, ∃ D': Finset ℕ, ∃ f': ℕ → ℕ, D' = D ∧
      (∀ d ∈ D', 7 ≤ d ∧ ¬ 3 ∣ d ∧ Odd d) ∧
      (∀ ℓ ∈ L, f' ℓ ∈ D' ∧ ℓ∣2^(f' ℓ)+1∧2*f' ℓ ∣ ℓ-1) ∧
      (∀ d ∈ D',
        let m := ((L.filter (fun ℓ => ℓ ≤ 10*s^2)).filter
          (fun ℓ => f' ℓ = d)).card;
        m ≤ 10*s^2/(6*d)+4 ∧ (¬ 5 ∣ d → m ≤ 2*(10*s^2)/(15*d)+2)
        ∧ (¬ 7 ∣ d → m ≤ 10*s^2/(7*d)+2)
        ∧ (¬ 5 ∣ d → m ≤ Nat.sqrt (2*(10*s^2)/105)+2)
        ∧ (¬ 7 ∣ d → m ≤ Nat.sqrt (10*s^2/49)+2)
        ∧ 7*m ≤ d+6 ∧ 15*m ≤ 2*d+17
        ∧ 8*m ≤ d+13 ∧ (483 ≤ d → 29*m ≤ 2*d+1)
        ∧ (1031 ≤ d → 33*m ≤ 2*d+1) ∧ (2184 ≤ d → 37*m ≤ 2*d+1)
        ∧ (4599 ≤ d → 41*m ≤ 2*d+1) ∧ (9636 ≤ d → 45*m ≤ 2*d+1)
        ∧ (20109 ≤ d → 49*m ≤ 2*d+1) ∧ (41828 ≤ d → 53*m ≤ 2*d+1)
        ∧ (86755 ≤ d → 57*m ≤ 2*d+1) ∧ (179495 ≤ d → 61*m ≤ 2*d+1)
        ∧ (370574 ≤ d → 65*m ≤ 2*d+1) ∧ (763613 ≤ d → 69*m ≤ 2*d+1)
        ∧ (1570869 ≤ d → 73*m ≤ 2*d+1)
        ∧ (6618827 ≤ d → 81*m ≤ 2*d+1))) →
    ∀ s: ℕ, (L.filter (fun ℓ => ℓ ≤ 10*s^2)).card
      ≤ ∑ d ∈ D, TD57 s d := by
  intro L D h43 hmod hmod5 hmod7 hpack s
  obtain ⟨D',f',hDD,hDp',hfD',hfiber'⟩ := hpack s
  rw [← hDD]
  exact RTermSum57 L s D' f' h43 hmod hmod5 hmod7 hDp' hfD'
    (fun d hd => (hfiber' d hd).2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
theorem TradePack57: ∀ (t B: ℕ) (L D: Finset ℕ), 0 < t → (∏ ℓ ∈ L, ℓ)≤3^B → 5*(6*t-1)≤8*B+11 → (∀ d ∈ D, 7 ≤ d ∧ d ∣ 6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d) → (∀ s: ℕ, (L.filter (fun ℓ => ℓ ≤ 10*s^2)).card ≤ ∑ d ∈ D, TD57 s d) → (D.card + 1)^4*50≤663*((8*B+11)/5) → (D.card + 1)^5*10≤17343*((8*B+11)/5) → (D.card + 1)^9≤10600*((8*B+11)/5)^2 → (D.card + 1)^17≤1170320*((8*B+11)/5)^4 → (D.card + 1)^39≤110172446671147734642461*((8*B+11)/5)^8 → (let n5:=(D.filter (fun d=>5∣d)).card; (n5+1)^4*50≤ 663*((8*B+11)/25)∧ (n5+1)^5*10≤ 17343*((8*B+11)/25)∧ (n5+1)^9≤ 10600*((8*B+11)/25)^2∧ (n5+1)^17≤ 1170320*((8*B+11)/25)^4∧ (n5+1)^39≤ 110172446671147734642461*((8*B+11)/25)^8) → (let n7:=(D.filter (fun d=>7∣d)).card; n7^4*50≤ 663*((8*B+11)/35)∧ n7^5*10≤ 17343*((8*B+11)/35)∧ n7^9≤ 10600*((8*B+11)/35)^2∧ n7^17≤ 1170320*((8*B+11)/35)^4∧ n7^39≤ 110172446671147734642461*((8*B+11)/35)^8) → (let n35:=(D.filter (fun d=>35∣d)).card; n35^4*50≤ 663*((8*B+11)/175)∧ n35^5*10≤ 17343*((8*B+11)/175)∧ n35^9≤ 10600*((8*B+11)/175)^2∧ n35^17≤ 1170320*((8*B+11)/175)^4∧ n35^39≤ 110172446671147734642461*((8*B+11)/175)^8) → (∀ ℓ ∈ L, 43 ≤ ℓ) → ∀ w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ, ∀ F: ℕ → ℕ, (∀ s: ℕ, F s = RP57 B w w5 w7 w35 s) → 1170320*((8*B+11)/5)^4<(w+2)^17∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 → 1170320*((8*B+11)/25)^4<(w5+2)^17∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39 → 1170320*((8*B+11)/35)^4<(w7+1)^17∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39 → 663*((8*B+11)/175)<50*(w35+1)^4∨1170320*((8*B+11)/175)^4<(w35+1)^17∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39 → s1≤ s2→s2≤ s3→s3≤ s4→s4≤ s5→s5≤ s6→s6≤ s7→s7≤ s8→k0≤ k1→k1≤ k2→k2≤ k3→k3≤ k4→k4≤ k5→k5≤ k6→k6≤ k7→k7≤ k8→3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→(∑ ℓ∈ L, if ℓ≤ 10*s1^2 then k0 else if ℓ≤ 10*s2^2 then k1 else if ℓ≤ 10*s3^2 then k2 else if ℓ≤ 10*s4^2 then k3 else if ℓ≤ 10*s5^2 then k4 else if ℓ≤ 10*s6^2 then k5 else if ℓ≤ 10*s7^2 then k6 else if ℓ≤ 10*s8^2 then k7 else k8)≤ m*B ∧ k8*L.card≤ m*B+(k1-k0)*F s1+(k2-k1)*F s2+(k3-k2)*F s3+(k4-k3)*F s4+(k5-k4)*F s5+(k6-k5)*F s6+(k7-k6)*F s7+(k8-k7)*F s8 := by
  intro t B L D ht hpl h6t5 hDp hsumm57 htau4 htau5 htau9 htau17 htau39 htau5b htau7 htau35 h43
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
  have hzq: ∀ w: ℕ, 1170320*((8*B+11)/5)^4<(w+2)^17
      ∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 →
      D.card ≤ w := by
    intro w hw
    apply EBWB B w D.card htau4 htau5 htau9 htau17 htau39
    rcases hw with h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hzq5: ∀ w5: ℕ, 1170320*((8*B+11)/25)^4<(w5+2)^17
      ∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39 →
      (D.filter (fun d => 5∣d)).card ≤ w5 := by
    intro w5 hw
    apply WBgen ((8*B+11)/25) w5 (D.filter (fun d => 5∣d)).card
      htau5b.1 htau5b.2.1 htau5b.2.2.1 htau5b.2.2.2.1 htau5b.2.2.2.2
    rcases hw with h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hzq7: ∀ w7: ℕ, 1170320*((8*B+11)/35)^4<(w7+1)^17
      ∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39 →
      (D.filter (fun d => 7∣d)).card ≤ w7 :=
    fun w7 hw => WBn ((8*B+11)/35) w7 (D.filter (fun d => 7∣d)).card
      htau7.1 htau7.2.1 htau7.2.2.1 htau7.2.2.2.1 htau7.2.2.2.2 (Or.inr (Or.inr hw))
  have hzq35: ∀ w35: ℕ, 663*((8*B+11)/175)<50*(w35+1)^4
      ∨1170320*((8*B+11)/175)^4<(w35+1)^17
      ∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39 →
      (D.filter (fun d => 35∣d)).card ≤ w35 :=
    fun w35 hw => WBn ((8*B+11)/175) w35 (D.filter (fun d => 35∣d)).card
      htau35.1 htau35.2.1 htau35.2.2.1 htau35.2.2.2.1 htau35.2.2.2.2
      (by rcases hw with h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h)))
  exact RSP57 B L D hsumm57 hzq hzq5 hzq7 hzq35 hd5 hd7 hd10 hpl h43
theorem Conjectures.ArxivProblems.EvenBandBlockingSetModFiveSevenCapTradeoffBound : (∀ t B: ℕ, ∀ L: Finset ℕ, 0 < t→ 2^(6*t)≤ 2*3^(B+1)+1→ L= (2^(6*t - 1)+1).divisors.filter (fun ℓ => Nat.Prime ℓ∧ ℓ ≠ 3∧ ℓ ≠ 11∧ ℓ≤ 2*3^B+1)→ (∀ ℓ∈ L, 43≤ ℓ∧ (ℓ % 24= 1 ∨ ℓ % 24= 11 ∨ ℓ % 24= 17 ∨ ℓ % 24= 19)∧ ∃ d: ℕ, 7≤ d∧ d ∣ 6*t - 1∧ ¬ 3 ∣ d∧ Odd d∧ ℓ ∣ 2^d+1∧ 2*d ∣ ℓ - 1∧ 2*d+1≤ ℓ)∧ 6*t - 1≤ 2*B+2∧ 5*(6*t - 1)≤ 8*B+11∧ (∏ ℓ∈ L, ℓ)≤ 3^B∧ ∀ Y: ℕ, ∃ D: Finset ℕ, ∃ f: ℕ→ ℕ, D= (6*t - 1).divisors.filter (fun d => 7≤ d∧ ¬ 3 ∣ d∧ Odd d)∧ (∀ ℓ∈ L, f ℓ∈ D∧ ℓ ∣ 2^(f ℓ)+1∧ 2*f ℓ ∣ ℓ - 1)∧ (∀ d∈ D, let m:=((L.filter (fun ℓ => ℓ≤ Y)).filter (fun ℓ => f ℓ= d)).card; m≤ Y/(6*d)+4∧ (¬ 5 ∣ d→ m≤ 2*Y/(15*d)+2)∧ (¬ 7 ∣ d→ m≤ Y/(7*d)+2)∧ (¬ 5 ∣ d→ ¬ 7 ∣ d→ m≤ 4*Y/(35*d)+4)∧ (¬ 5 ∣ d→ ¬ 7 ∣ d→ m≤ Nat.sqrt (4*Y/245)+3)∧ 7*m≤ d+6∧ 15*m≤ 2*d+17∧ 8*m≤ d+13)∧ (Y+1)^(L.filter (fun ℓ => Y < ℓ)).card≤ 3^B∧ (∀ w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ, ∀ F: ℕ→ ℕ, (∀ s: ℕ, F s= (let c:=Nat.min (Nat.sqrt (8*s^2/49)+3) (Nat.min (Nat.max 61 (Nat.sqrt (16*s^2/203)+3)) (Nat.min (Nat.max 71 (Nat.sqrt (16*s^2/231)+3)) (Nat.min (Nat.max 132 (Nat.sqrt (16*s^2/259)+3)) (Nat.min (Nat.max 248 (Nat.sqrt (16*s^2/287)+3)) (Nat.min (Nat.max 470 (Nat.sqrt (16*s^2/315)+3)) (Nat.min (Nat.max 893 (Nat.sqrt (16*s^2/343)+3)) (Nat.min (Nat.max 1707 (Nat.sqrt (16*s^2/371)+3)) (Nat.min (Nat.max 3273 (Nat.sqrt (16*s^2/399)+3)) (Nat.min (Nat.max 6298 (Nat.sqrt (16*s^2/427)+3)) (Nat.min (Nat.max 12149 (Nat.sqrt (16*s^2/455)+3)) (Nat.min (Nat.max 23495 (Nat.sqrt (16*s^2/483)+3)) (Nat.min (Nat.max 45532 (Nat.sqrt (16*s^2/511)+3)) (Nat.max 181337 (Nat.sqrt (16*s^2/567)+3))))))))))))));let c5:=Nat.min (Nat.sqrt (4*s^2/21)+2) (Nat.min (Nat.max 61 (Nat.sqrt (8*s^2/87)+2)) (Nat.min (Nat.max 71 (Nat.sqrt (8*s^2/99)+2)) (Nat.min (Nat.max 132 (Nat.sqrt (8*s^2/111)+2)) (Nat.min (Nat.max 248 (Nat.sqrt (8*s^2/123)+2)) (Nat.min (Nat.max 470 (Nat.sqrt (8*s^2/135)+2)) (Nat.min (Nat.max 893 (Nat.sqrt (8*s^2/147)+2)) (Nat.min (Nat.max 1707 (Nat.sqrt (8*s^2/159)+2)) (Nat.min (Nat.max 3273 (Nat.sqrt (8*s^2/171)+2)) (Nat.min (Nat.max 6298 (Nat.sqrt (8*s^2/183)+2)) (Nat.min (Nat.max 12149 (Nat.sqrt (8*s^2/195)+2)) (Nat.min (Nat.max 23495 (Nat.sqrt (8*s^2/207)+2)) (Nat.min (Nat.max 45532 (Nat.sqrt (8*s^2/219)+2)) (Nat.max 181337 (Nat.sqrt (8*s^2/243)+2))))))))))))));let c7:=Nat.min (Nat.sqrt (10*s^2/49)+2) (Nat.min (Nat.max 61 (Nat.sqrt (20*s^2/203)+2)) (Nat.min (Nat.max 71 (Nat.sqrt (20*s^2/231)+2)) (Nat.min (Nat.max 132 (Nat.sqrt (20*s^2/259)+2)) (Nat.min (Nat.max 248 (Nat.sqrt (20*s^2/287)+2)) (Nat.min (Nat.max 470 (Nat.sqrt (20*s^2/315)+2)) (Nat.min (Nat.max 893 (Nat.sqrt (20*s^2/343)+2)) (Nat.min (Nat.max 1707 (Nat.sqrt (20*s^2/371)+2)) (Nat.min (Nat.max 3273 (Nat.sqrt (20*s^2/399)+2)) (Nat.min (Nat.max 6298 (Nat.sqrt (20*s^2/427)+2)) (Nat.min (Nat.max 12149 (Nat.sqrt (20*s^2/455)+2)) (Nat.min (Nat.max 23495 (Nat.sqrt (20*s^2/483)+2)) (Nat.min (Nat.max 45532 (Nat.sqrt (20*s^2/511)+2)) (Nat.max 181337 (Nat.sqrt (20*s^2/567)+2))))))))))))));let e:=Nat.min (Nat.sqrt (5*s^2/21)+5) (Nat.min (Nat.max 61 (Nat.sqrt (10*s^2/87)+5)) (Nat.min (Nat.max 71 (Nat.sqrt (10*s^2/99)+5)) (Nat.min (Nat.max 132 (Nat.sqrt (10*s^2/111)+5)) (Nat.min (Nat.max 248 (Nat.sqrt (10*s^2/123)+5)) (Nat.min (Nat.max 470 (Nat.sqrt (10*s^2/135)+5)) (Nat.min (Nat.max 893 (Nat.sqrt (10*s^2/147)+5)) (Nat.min (Nat.max 1707 (Nat.sqrt (10*s^2/159)+5)) (Nat.min (Nat.max 3273 (Nat.sqrt (10*s^2/171)+5)) (Nat.min (Nat.max 6298 (Nat.sqrt (10*s^2/183)+5)) (Nat.min (Nat.max 12149 (Nat.sqrt (10*s^2/195)+5)) (Nat.min (Nat.max 23495 (Nat.sqrt (10*s^2/207)+5)) (Nat.min (Nat.max 45532 (Nat.sqrt (10*s^2/219)+5)) (Nat.max 181337 (Nat.sqrt (10*s^2/243)+5))))))))))))));(w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (min (max ((2*(5*s)+1)/65) 12149) (min (max ((2*(5*s)+1)/69) 23495) (min (max ((2*(5*s)+1)/73) 45532) (max ((2*(5*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (min (max ((2*(7*s)+1)/65) 12149) (min (max ((2*(7*s)+1)/69) 23495) (min (max ((2*(7*s)+1)/73) 45532) (max ((2*(7*s)+1)/81) 181337)))))))))))))) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (min (max ((2*(10*s)+1)/65) 12149) (min (max ((2*(10*s)+1)/69) 23495) (min (max ((2*(10*s)+1)/73) 45532) (max ((2*(10*s)+1)/81) 181337)))))))))))))) c+min w ((8*B+11)/(150*s)+1)*c+w5*(c7-c)+w7*(c5-c)+w35*(e+c-c7-c5)))→ 1170320*((8*B+11) / 5)^4 < (w+2)^17 ∨ 110172446671147734642461*((8*B+11) / 5)^8 < (w+2)^39→ 1170320*((8*B+11)/25)^4<(w5+2)^17∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39→ 1170320*((8*B+11)/35)^4<(w7+1)^17∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39→ 663*((8*B+11)/175)<50*(w35+1)^4∨1170320*((8*B+11)/175)^4<(w35+1)^17∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39→ s1≤ s2→ s2≤ s3→ s3≤ s4→ s4≤ s5→ s5≤ s6→ s6≤ s7→ s7≤ s8→ k0≤ k1→ k1≤ k2→ k2≤ k3→ k3≤ k4→ k4≤ k5→ k5≤ k6→ k6≤ k7→ k7≤ k8→ 3^k0≤ 43^m→ 3^k1≤ (10*s1^2+1)^m→ 3^k2≤ (10*s2^2+1)^m→ 3^k3≤ (10*s3^2+1)^m→ 3^k4≤ (10*s4^2+1)^m→ 3^k5≤ (10*s5^2+1)^m→ 3^k6≤ (10*s6^2+1)^m→ 3^k7≤ (10*s7^2+1)^m→ 3^k8≤ (10*s8^2+1)^m→ (∑ ℓ∈ L, if ℓ≤ 10*s1^2 then k0 else if ℓ≤ 10*s2^2 then k1 else if ℓ≤ 10*s3^2 then k2 else if ℓ≤ 10*s4^2 then k3 else if ℓ≤ 10*s5^2 then k4 else if ℓ≤ 10*s6^2 then k5 else if ℓ≤ 10*s7^2 then k6 else if ℓ≤ 10*s8^2 then k7 else k8)≤ m*B∧ k8*L.card≤ m*B+(k1 - k0)*F s1+(k2 - k1)*F s2+(k3 - k2)*F s3+(k4 - k3)*F s4+(k5 - k4)*F s5+(k6 - k5)*F s6+(k7 - k6)*F s7+(k8 - k7)*F s8)) := by
  intro t B L ht hmax hL
  obtain ⟨hst,h6t,h6t5,hpl,hY⟩ :=
    Conjectures.ArxivProblems.EvenBandBlockingSetSharpSevenTauCapTradeoffBound
      t B L ht hmax hL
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
  refine ⟨hst,h6t,h6t5,hpl,?_⟩
  intro Y
  obtain ⟨D,f,hD,hfD,hfiber,hlarge,hcardb,htau4,htau5,htau9,htau17,htau39,
    htau5b,htau7,htau35,hsumold,htradeold⟩ := hY Y
  have hDp: ∀ d ∈ D, 7 ≤ d ∧ d ∣ 6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d := by
    intro d hd
    rw [hD] at hd
    have hd2 := Finset.mem_filter.mp hd
    have hdvd: d ∣ 6*t-1 := by
      have hne: 6*t-1 ≠ 0 := by omega
      exact (Nat.mem_divisors.mp hd2.1).1
    exact ⟨hd2.2.1,hdvd,hd2.2.2.1,hd2.2.2.2⟩
  have hsumm57: ∀ s: ℕ, (L.filter (fun ℓ => ℓ ≤ 10*s^2)).card
      ≤ ∑ d ∈ D, TD57 s d :=
    SummPack57 L D h43 hmod hmod5 hmod7 (fun s => by
      obtain ⟨D',f',hD',hfD',hfiber',hlarge',hcardb',htau4',htau5',htau9',
        htau17',htau39',htau5b',htau7',htau35',hsumold',htradeold'⟩ :=
        hY (10*s^2)
      refine ⟨D',f',by rw [hD',hD],?_,hfD',hfiber'⟩
      intro d hd
      rw [hD'] at hd
      have hd2 := Finset.mem_filter.mp hd
      exact ⟨hd2.2.1,hd2.2.2.1,hd2.2.2.2⟩)
  have htrade := TradePack57 t B L D ht hpl h6t5 hDp hsumm57
    htau4 htau5 htau9 htau17 htau39 htau5b htau7 htau35 h43
  have hdvd: ∀ d: ℕ, ∀ ℓ ∈ L, f ℓ = d → 2*d ∣ ℓ-1 :=
    fun d ℓ hℓ hfeq => by
      have h := (hfD ℓ hℓ).2.2
      rw [hfeq] at h
      exact h
  have hfiber57 := Fiber57Pack L Y D f h43 hmod hmod5 hmod7
    (fun d hd => ⟨(hDp d hd).2.2.1,(hDp d hd).2.2.2⟩) hdvd hfiber
  refine ⟨D,f,hD,hfD,hfiber57,hlarge,?_⟩
  intro w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8
    k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF hw hw5 hw7 hw35
    hs12 hs23 hs34 hs45 hs56 hs67 hs78
    hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
  exact htrade w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8
    k0 k1 k2 k3 k4 k5 k6 k7 k8 F
    (TradeConv57 B F w w5 w7 w35 hF)
    hw hw5 hw7 hw35 hs12 hs23 hs34 hs45 hs56 hs67 hs78
    hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
