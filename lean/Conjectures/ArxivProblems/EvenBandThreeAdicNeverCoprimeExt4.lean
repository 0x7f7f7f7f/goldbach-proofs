import Mathlib

def d96pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | f + 1, a, e, n =>
      if e % 2 = 0 then d96pm f ((a * a) % n) (e / 2) n
      else (a * d96pm f ((a * a) % n) (e / 2) n) % n

theorem d96castmod (x n : ℕ) : ((x % n : ℕ) : ZMod n) = (x : ZMod n) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq x n)

theorem d96pm_spec : ∀ (f a e n : ℕ), e < 2 ^ f →
    ((d96pm f a e n : ℕ) : ZMod n) = (a : ZMod n) ^ e := by
  intro f
  induction f with
  | zero =>
      intro a e n h
      have he : e = 0 := by simpa using h
      simp [d96pm, he]
  | succ f ih =>
      intro a e n h
      have h2 : e / 2 < 2 ^ f := by
        have h' : e < 2 ^ f * 2 := by rwa [pow_succ] at h
        omega
      have hsq : (((a * a) % n : ℕ) : ZMod n) = (a : ZMod n) ^ 2 := by
        rw [d96castmod]; push_cast; ring
      by_cases he : e % 2 = 0
      · have hunf : d96pm (f + 1) a e n = d96pm f ((a * a) % n) (e / 2) n := by
          simp [d96pm, he]
        rw [hunf, ih _ _ _ h2, hsq, ← pow_mul, show 2 * (e / 2) = e by omega]
      · have hunf : d96pm (f + 1) a e n =
            (a * d96pm f ((a * a) % n) (e / 2) n) % n := by
          simp [d96pm, he]
        rw [hunf, d96castmod]
        push_cast
        rw [ih _ _ _ h2, hsq, ← pow_mul]
        conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ']

theorem d96powcast (q e a v f : ℕ) (hf : e < 2 ^ f)
    (hv : d96pm f a e q = v) : ((a : ℕ) : ZMod q) ^ e = (v : ZMod q) := by
  have h := d96pm_spec f a e q hf
  rw [hv] at h
  exact h.symm

theorem d96castsub (q k : ℕ) (h : k ≤ q) :
    ((q - k : ℕ) : ZMod q) = -(k : ZMod q) := by
  have h1 : ((q - k + k : ℕ) : ZMod q) = 0 := by
    simp [Nat.sub_add_cancel h]
  push_cast at h1
  exact eq_neg_of_add_eq_zero_left h1

theorem d96negpow (q e v f : ℕ) (hq : 2 ≤ q) (hf : e < 2 ^ f)
    (hv : d96pm f (q - 2) e q = v) : (-2 : ZMod q) ^ e = (v : ZMod q) := by
  have h := d96powcast q e (q - 2) v f hf hv
  have hbase : ((q - 2 : ℕ) : ZMod q) = (-2 : ZMod q) := by
    have h2 := d96castsub q 2 hq
    simpa using h2
  rw [hbase] at h
  exact h

theorem d96pow_split (q a e0 e1 v0 b v1 v : ℕ)
    (hv0 : d96pm 65 a e0 q = v0)
    (hb : d96pm 65 a (2 ^ 64) q = b)
    (hv1 : d96pm 67 b e1 q = v1)
    (he0 : e0 < 2 ^ 65) (he1 : e1 < 2 ^ 67)
    (hmul : (v0 * v1) % q = v) :
    (a : ZMod q) ^ (e0 + 2 ^ 64 * e1) = (v : ZMod q) := by
  have h0 := d96powcast q e0 a v0 65 he0 hv0
  have hbase := d96powcast q (2 ^ 64) a b 65 (by decide) hb
  have h1 := d96powcast q e1 b v1 67 he1 hv1
  rw [pow_add, pow_mul, hbase, h0, h1]
  have hcast : (((v0 * v1) % q : ℕ) : ZMod q) = (v : ZMod q) := by rw [hmul]
  rw [← hcast, d96castmod]
  push_cast
  ring

theorem d96negpow_split (q e0 E v0 b w v : ℕ) (hq : 2 ≤ q)
    (hv0 : d96pm 65 (q - 2) e0 q = v0)
    (hb : d96pm 65 (q - 2) (2 ^ 64) q = b)
    (hw : (b : ZMod q) ^ E = (w : ZMod q))
    (he0 : e0 < 2 ^ 65)
    (hmul : (v0 * w) % q = v) :
    (-2 : ZMod q) ^ (e0 + 2 ^ 64 * E) = (v : ZMod q) := by
  have h0 := d96negpow q e0 v0 65 hq he0 hv0
  have hbase := d96negpow q (2 ^ 64) b 65 hq (by decide) hb
  rw [pow_add, pow_mul, hbase, h0, hw]
  have hcast : (((v0 * w) % q : ℕ) : ZMod q) = (v : ZMod q) := by rw [hmul]
  rw [← hcast, d96castmod]
  push_cast
  ring
theorem d96key : ∀ A e : ℕ, Odd A → (-2 : ZMod A) ^ e = -1 →
    ∀ t : ℕ, Nat.Coprime A (2 ^ (6 * t) + 2) := by
  intro A e hodd h t
  set d := Nat.gcd A (2 ^ (6 * t) + 2) with hd
  have hdA : d ∣ A := Nat.gcd_dvd_left _ _
  have hdM : d ∣ 2 ^ (6 * t) + 2 := Nat.gcd_dvd_right _ _
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM (by positivity)
  haveI : NeZero d := ⟨by omega⟩
  have h' : (-2 : ZMod d) ^ e = -1 := by
    have h2 := congrArg (ZMod.castHom hdA (ZMod d)) h
    simp only [map_pow, map_neg, map_ofNat, map_one] at h2
    exact h2
  have hM : (-2 : ZMod d) ^ (6 * t) = -2 := by
    have h0 : ((2 ^ (6 * t) + 2 : ℕ) : ZMod d) = 0 := by
      have hmod : 2 ^ (6 * t) + 2 ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdM
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    push_cast at h0
    have h1 : (2 : ZMod d) ^ (6 * t) = -2 := eq_neg_of_add_eq_zero_left h0
    rw [neg_pow, Even.neg_one_pow ⟨3 * t, by ring⟩, one_mul]
    exact h1
  have hcontra : (1 : ZMod d) = -1 := by
    calc (1 : ZMod d) = (-1 : ZMod d) ^ (6 * t) := by
          rw [Even.neg_one_pow ⟨3 * t, by ring⟩]
      _ = ((-2 : ZMod d) ^ e) ^ (6 * t) := by rw [h']
      _ = ((-2 : ZMod d) ^ (6 * t)) ^ e := by
          rw [← pow_mul, ← pow_mul, mul_comm e (6 * t)]
      _ = (-2 : ZMod d) ^ e := by rw [hM]
      _ = -1 := h'
  have h2d : d ∣ 2 := by
    have h2 : (2 : ZMod d) = 0 := by linear_combination hcontra
    have h3 : ((2 : ℕ) : ZMod d) = 0 := by exact_mod_cast h2
    have hmod : 2 ≡ 0 [MOD d] :=
      (ZMod.natCast_eq_natCast_iff 2 0 d).mp (by simpa using h3)
    exact Nat.modEq_zero_iff_dvd.mp hmod
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2d with h1 | h2
  · show Nat.gcd A (2 ^ (6 * t) + 2) = 1
    rw [← hd]; exact h1
  · exfalso
    rw [h2] at hdA
    obtain ⟨j, hj⟩ := hodd
    obtain ⟨k, hk⟩ := hdA
    omega
theorem d96key3 : ∀ A e c : ℕ, Nat.Coprime A (c - 1) → 1 ≤ c →
    (-2 : ZMod A) ^ e = (c : ZMod A) → ((c : ℕ) : ZMod A) ^ 3 = 1 →
    ∀ t : ℕ, Nat.Coprime A (2 ^ (6 * t) + 2) := by
  intro A e c hcop hc1 h hc3 t
  set d := Nat.gcd A (2 ^ (6 * t) + 2) with hd
  have hdA : d ∣ A := Nat.gcd_dvd_left _ _
  have hdM : d ∣ 2 ^ (6 * t) + 2 := Nat.gcd_dvd_right _ _
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM (by positivity)
  haveI : NeZero d := ⟨by omega⟩
  have h' : (-2 : ZMod d) ^ e = (c : ZMod d) := by
    have h2 := congrArg (ZMod.castHom hdA (ZMod d)) h
    simp only [map_pow, map_neg, map_ofNat, map_natCast] at h2
    exact h2
  have hc3' : ((c : ℕ) : ZMod d) ^ 3 = 1 := by
    have h2 := congrArg (ZMod.castHom hdA (ZMod d)) hc3
    simp only [map_pow, map_natCast, map_one] at h2
    exact h2
  have hM : (-2 : ZMod d) ^ (6 * t) = -2 := by
    have h0 : ((2 ^ (6 * t) + 2 : ℕ) : ZMod d) = 0 := by
      have hmod : 2 ^ (6 * t) + 2 ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdM
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    push_cast at h0
    have h1 : (2 : ZMod d) ^ (6 * t) = -2 := eq_neg_of_add_eq_zero_left h0
    rw [neg_pow, Even.neg_one_pow ⟨3 * t, by ring⟩, one_mul]
    exact h1
  have hc1' : ((c : ℕ) : ZMod d) = 1 := by
    calc ((c : ℕ) : ZMod d) = (-2 : ZMod d) ^ e := h'.symm
      _ = ((-2 : ZMod d) ^ (6 * t)) ^ e := by rw [hM]
      _ = ((-2 : ZMod d) ^ e) ^ (6 * t) := by
          rw [← pow_mul, ← pow_mul, mul_comm (6 * t) e]
      _ = ((c : ℕ) : ZMod d) ^ (6 * t) := by rw [h']
      _ = (((c : ℕ) : ZMod d) ^ 3) ^ (2 * t) := by
          rw [show 6 * t = 3 * (2 * t) by ring, pow_mul]
      _ = 1 := by rw [hc3']; simp
  have hmod : c ≡ 1 [MOD d] :=
    (ZMod.natCast_eq_natCast_iff c 1 d).mp (by simpa using hc1')
  have hdvd : d ∣ c - 1 := (Nat.modEq_iff_dvd' hc1).mp hmod.symm
  have hdg : d ∣ Nat.gcd A (c - 1) := Nat.dvd_gcd hdA hdvd
  have hcop' : Nat.gcd A (c - 1) = 1 := hcop
  rw [hcop'] at hdg
  show Nat.gcd A (2 ^ (6 * t) + 2) = 1
  rw [← hd]; exact Nat.dvd_one.mp hdg
theorem d96hB94_0 : (-2 : ZMod 18679699) ^ 3113283 = (16894084 : ZMod 18679699) := by
  have h := d96negpow 18679699 3113283 16894084 23 (by decide) (by decide) (by decide)
  simpa using h
theorem d96cB94_0 : ((16894084 : ℕ) : ZMod 18679699) ^ 3 = 1 := by
  have h := d96powcast 18679699 3 16894084 1 3 (by decide) (by decide)
  simpa using h
theorem d96hB94_1 : (-2 : ZMod 95948312630758001) ^ 23987078157689500 = -1 := by
  have h := d96negpow 95948312630758001 23987078157689500 95948312630758000 56 (by decide) (by decide) (by decide)
  rw [d96castsub 95948312630758001 1 (by decide)] at h
  simpa using h
theorem d96hB94_2 : (-2 : ZMod 788897761843479238961) ^ 39444888092173961948 = -1 := by
  have h := d96negpow 788897761843479238961 39444888092173961948 788897761843479238960 67 (by decide) (by decide) (by decide)
  rw [d96castsub 788897761843479238961 1 (by decide)] at h
  simpa using h
theorem d96hA118_0 : (-2 : ZMod 17) ^ 4 = -1 := by
  have h := d96negpow 17 4 16 4 (by decide) (by decide) (by decide)
  rw [d96castsub 17 1 (by decide)] at h
  simpa using h
theorem d96hA118_1 : (-2 : ZMod 11745165358917851048452155748428791109356049853188569323) ^ 1957527559819641841408692624738131851559341642198094887 = (155503606700885575485323893160323393450447029057723326 : ZMod 11745165358917851048452155748428791109356049853188569323) := by
  rw [show 1957527559819641841408692624738131851559341642198094887 = 2218003495881610279 + 2 ^ 64 * 106117781652835196135080475040903363 by decide]
  have hw : (8083039896670850963968613581760544437149362197824015470 : ZMod 11745165358917851048452155748428791109356049853188569323) ^ 106117781652835196135080475040903363 = (5860084277406185772754906239238462362102801491708281654 : ZMod 11745165358917851048452155748428791109356049853188569323) := by
    rw [show 106117781652835196135080475040903363 = 2884320421859520707 + 2 ^ 64 * 5752656470367316 by decide]
    exact d96pow_split 11745165358917851048452155748428791109356049853188569323 8083039896670850963968613581760544437149362197824015470 2884320421859520707 5752656470367316 5291474220607312678826522276241532493167794723240613222 4319089324072112113254300685901798298888918397708071959 10537374365016190203567768309710281504085704855943176695 5860084277406185772754906239238462362102801491708281654 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := d96negpow_split 11745165358917851048452155748428791109356049853188569323 2218003495881610279 106117781652835196135080475040903363 11642017141475086161173602764514358298206835708864542730 8083039896670850963968613581760544437149362197824015470 5860084277406185772754906239238462362102801491708281654 155503606700885575485323893160323393450447029057723326 (by decide) (by decide) (by decide) hw (by decide) (by decide)
  simpa using h
theorem d96cA118_1 : ((155503606700885575485323893160323393450447029057723326 : ℕ) : ZMod 11745165358917851048452155748428791109356049853188569323) ^ 3 = 1 := by
  have h := d96powcast 11745165358917851048452155748428791109356049853188569323 3 155503606700885575485323893160323393450447029057723326 1 3 (by decide) (by decide)
  simpa using h
theorem d96hA123_0 : (-2 : ZMod 48519278097689642681155855396759336072749841943521979872829) ^ 24259639048844821340577927698379668036374920971760989936414 = -1 := by
  rw [show 24259639048844821340577927698379668036374920971760989936414 = 2068654633564281630 + 2 ^ 64 * 1315117668023586585702052327181915379149 by decide]
  have hw : (23267234971916505335409866388650851953069254419317712982871 : ZMod 48519278097689642681155855396759336072749841943521979872829) ^ 1315117668023586585702052327181915379149 = (30199277847420088033553673755418289564419290586661116604907 : ZMod 48519278097689642681155855396759336072749841943521979872829) := by
    rw [show 1315117668023586585702052327181915379149 = 14039717329638643149 + 2 ^ 64 * 71292671637262149125 by decide]
    exact d96pow_split 48519278097689642681155855396759336072749841943521979872829 23267234971916505335409866388650851953069254419317712982871 14039717329638643149 71292671637262149125 19321830511426606814612960971024336694999303637034881575959 8949173305865227145732838013423401520328634479971084087402 35612993823135800976328757111745940913553698991864906227466 30199277847420088033553673755418289564419290586661116604907 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := d96negpow_split 48519278097689642681155855396759336072749841943521979872829 2068654633564281630 1315117668023586585702052327181915379149 41890185084217036153456153089921293957197124354615423494925 23267234971916505335409866388650851953069254419317712982871 30199277847420088033553673755418289564419290586661116604907 48519278097689642681155855396759336072749841943521979872828 (by decide) (by decide) (by decide) hw (by decide) (by decide)
  rw [d96castsub 48519278097689642681155855396759336072749841943521979872829 1 (by decide)] at h
  simpa using h
theorem d96caseB94 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 94 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 18679699 (2 ^ (6 * t) + 2) :=
    d96key3 18679699 3113283 16894084 (by decide) (by decide)
      (by simpa using d96hB94_0) d96cB94_0 t
  have b1 : Nat.Coprime 95948312630758001 (2 ^ (6 * t) + 2) :=
    d96key 95948312630758001 23987078157689500 ⟨47974156315379000, by decide⟩ d96hB94_1 t
  have b2 : Nat.Coprime 788897761843479238961 (2 ^ (6 * t) + 2) :=
    d96key 788897761843479238961 39444888092173961948 ⟨394448880921739619480, by decide⟩ d96hB94_2 t
  rw [show (2 * 3 ^ 94 + 1 : ℕ) = 18679699 * 95948312630758001 * 788897761843479238961 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2
theorem d96caseA118 : ∀ t : ℕ, Nat.Coprime (3 ^ 118 + 2) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 17 (2 ^ (6 * t) + 2) :=
    d96key 17 4 ⟨8, by decide⟩ d96hA118_0 t
  have b1 : Nat.Coprime 11745165358917851048452155748428791109356049853188569323 (2 ^ (6 * t) + 2) :=
    d96key3 11745165358917851048452155748428791109356049853188569323 1957527559819641841408692624738131851559341642198094887 155503606700885575485323893160323393450447029057723326 (by decide) (by decide)
      (by simpa using d96hA118_1) d96cA118_1 t
  rw [show (3 ^ 118 + 2 : ℕ) = 17 * 11745165358917851048452155748428791109356049853188569323 by decide]
  exact Nat.Coprime.mul_left (b0) b1
theorem d96caseA123 : ∀ t : ℕ, Nat.Coprime (3 ^ 123 + 2) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 48519278097689642681155855396759336072749841943521979872829 (2 ^ (6 * t) + 2) :=
    d96key 48519278097689642681155855396759336072749841943521979872829 24259639048844821340577927698379668036374920971760989936414 ⟨24259639048844821340577927698379668036374920971760989936414, by decide⟩ d96hA123_0 t
  rw [show (3 ^ 123 + 2 : ℕ) = 48519278097689642681155855396759336072749841943521979872829 by decide]
  exact b0
theorem Conjectures.ArxivProblems.EvenBandThreeAdicNeverCoprimeExt4 : (∀ t : ℕ, Nat.Coprime (2 * 3 ^ 94 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 118 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 123 + 2) (2 ^ (6 * t) + 2)) := by
  intro t
  exact ⟨d96caseB94 t, d96caseA118 t, d96caseA123 t⟩
