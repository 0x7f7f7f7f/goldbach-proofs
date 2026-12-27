import Mathlib

def d95pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | f + 1, a, e, n =>
      if e % 2 = 0 then d95pm f ((a * a) % n) (e / 2) n
      else (a * d95pm f ((a * a) % n) (e / 2) n) % n

theorem d95castmod (x n : ℕ) : ((x % n : ℕ) : ZMod n) = (x : ZMod n) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq x n)

theorem d95pm_spec : ∀ (f a e n : ℕ), e < 2 ^ f →
    ((d95pm f a e n : ℕ) : ZMod n) = (a : ZMod n) ^ e := by
  intro f
  induction f with
  | zero =>
      intro a e n h
      have he : e = 0 := by simpa using h
      simp [d95pm, he]
  | succ f ih =>
      intro a e n h
      have h2 : e / 2 < 2 ^ f := by
        have h' : e < 2 ^ f * 2 := by rwa [pow_succ] at h
        omega
      have hsq : (((a * a) % n : ℕ) : ZMod n) = (a : ZMod n) ^ 2 := by
        rw [d95castmod]; push_cast; ring
      by_cases he : e % 2 = 0
      · have hunf : d95pm (f + 1) a e n = d95pm f ((a * a) % n) (e / 2) n := by
          simp [d95pm, he]
        rw [hunf, ih _ _ _ h2, hsq, ← pow_mul, show 2 * (e / 2) = e by omega]
      · have hunf : d95pm (f + 1) a e n =
            (a * d95pm f ((a * a) % n) (e / 2) n) % n := by
          simp [d95pm, he]
        rw [hunf, d95castmod]
        push_cast
        rw [ih _ _ _ h2, hsq, ← pow_mul]
        conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ']

theorem d95powcast (q e a v f : ℕ) (hf : e < 2 ^ f)
    (hv : d95pm f a e q = v) : ((a : ℕ) : ZMod q) ^ e = (v : ZMod q) := by
  have h := d95pm_spec f a e q hf
  rw [hv] at h
  exact h.symm

theorem d95castsub (q k : ℕ) (h : k ≤ q) :
    ((q - k : ℕ) : ZMod q) = -(k : ZMod q) := by
  have h1 : ((q - k + k : ℕ) : ZMod q) = 0 := by
    simp [Nat.sub_add_cancel h]
  push_cast at h1
  exact eq_neg_of_add_eq_zero_left h1

theorem d95negpow (q e v f : ℕ) (hq : 2 ≤ q) (hf : e < 2 ^ f)
    (hv : d95pm f (q - 2) e q = v) : (-2 : ZMod q) ^ e = (v : ZMod q) := by
  have h := d95powcast q e (q - 2) v f hf hv
  have hbase : ((q - 2 : ℕ) : ZMod q) = (-2 : ZMod q) := by
    have h2 := d95castsub q 2 hq
    simpa using h2
  rw [hbase] at h
  exact h

theorem d95pow_split (q a e0 e1 v0 b v1 v : ℕ)
    (hv0 : d95pm 65 a e0 q = v0)
    (hb : d95pm 65 a (2 ^ 64) q = b)
    (hv1 : d95pm 65 b e1 q = v1)
    (he0 : e0 < 2 ^ 65) (he1 : e1 < 2 ^ 65)
    (hmul : (v0 * v1) % q = v) :
    (a : ZMod q) ^ (e0 + 2 ^ 64 * e1) = (v : ZMod q) := by
  have h0 := d95powcast q e0 a v0 65 he0 hv0
  have hbase := d95powcast q (2 ^ 64) a b 65 (by decide) hb
  have h1 := d95powcast q e1 b v1 65 he1 hv1
  rw [pow_add, pow_mul, hbase, h0, h1]
  have hcast : (((v0 * v1) % q : ℕ) : ZMod q) = (v : ZMod q) := by rw [hmul]
  rw [← hcast, d95castmod]
  push_cast
  ring

theorem d95negpow_split (q e0 E v0 b w v : ℕ) (hq : 2 ≤ q)
    (hv0 : d95pm 65 (q - 2) e0 q = v0)
    (hb : d95pm 65 (q - 2) (2 ^ 64) q = b)
    (hw : (b : ZMod q) ^ E = (w : ZMod q))
    (he0 : e0 < 2 ^ 65)
    (hmul : (v0 * w) % q = v) :
    (-2 : ZMod q) ^ (e0 + 2 ^ 64 * E) = (v : ZMod q) := by
  have h0 := d95negpow q e0 v0 65 hq he0 hv0
  have hbase := d95negpow q (2 ^ 64) b 65 hq (by decide) hb
  rw [pow_add, pow_mul, hbase, h0, hw]
  have hcast : (((v0 * w) % q : ℕ) : ZMod q) = (v : ZMod q) := by rw [hmul]
  rw [← hcast, d95castmod]
  push_cast
  ring
theorem d95key : ∀ A e : ℕ, Odd A → (-2 : ZMod A) ^ e = -1 →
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
theorem d95key3 : ∀ A e c : ℕ, Nat.Coprime A (c - 1) → 1 ≤ c →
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
theorem d95hA100_0 : (-2 : ZMod 31721) ^ 793 = -1 := by
  have h := d95negpow 31721 793 31720 11 (by decide) (by decide) (by decide)
  rw [d95castsub 31721 1 (by decide)] at h
  simpa using h
theorem d95hA100_1 : (-2 : ZMod 246451584544723) ^ 41075264090787 = (204046638904683 : ZMod 246451584544723) := by
  have h := d95negpow 246451584544723 41075264090787 204046638904683 47 (by decide) (by decide) (by decide)
  simpa using h
theorem d95cA100_1 : ((204046638904683 : ℕ) : ZMod 246451584544723) ^ 3 = 1 := by
  have h := d95powcast 246451584544723 3 204046638904683 1 3 (by decide) (by decide)
  simpa using h
theorem d95hA100_2 : (-2 : ZMod 65924521656039679831393482841) ^ 549371013800330665261612357 = (14886635729366477945437089859 : ZMod 65924521656039679831393482841) := by
  rw [show 549371013800330665261612357 = 6145424454772669765 + 2 ^ 64 * 29781462 by decide]
  have hw : (48138756031091821581517246744 : ZMod 65924521656039679831393482841) ^ 29781462 = (60841946910921499333750878275 : ZMod 65924521656039679831393482841) :=
    d95powcast 65924521656039679831393482841 29781462 48138756031091821581517246744 60841946910921499333750878275 65 (by decide) (by decide)
  have h := d95negpow_split 65924521656039679831393482841 6145424454772669765 29781462 47077511516655431404406899354 48138756031091821581517246744 60841946910921499333750878275 14886635729366477945437089859 (by decide) (by decide) (by decide) hw (by decide) (by decide)
  simpa using h
theorem d95cA100_2 : ((14886635729366477945437089859 : ℕ) : ZMod 65924521656039679831393482841) ^ 3 = 1 := by
  have h := d95powcast 65924521656039679831393482841 3 14886635729366477945437089859 1 3 (by decide) (by decide)
  simpa using h
theorem d95hA103_0 : (-2 : ZMod 42101) ^ 21050 = -1 := by
  have h := d95negpow 42101 21050 42100 16 (by decide) (by decide) (by decide)
  rw [d95castsub 42101 1 (by decide)] at h
  simpa using h
theorem d95hA103_1 : (-2 : ZMod 212563891927) ^ 35427315321 = -1 := by
  have h := d95negpow 212563891927 35427315321 212563891926 37 (by decide) (by decide) (by decide)
  rw [d95castsub 212563891927 1 (by decide)] at h
  simpa using h
theorem d95hA103_2 : (-2 : ZMod 8623429290919) ^ 1437238215153 = -1 := by
  have h := d95negpow 8623429290919 1437238215153 8623429290918 42 (by decide) (by decide) (by decide)
  rw [d95castsub 8623429290919 1 (by decide)] at h
  simpa using h
theorem d95hA103_3 : (-2 : ZMod 180313118614937431033) ^ 45078279653734357758 = -1 := by
  have h := d95negpow 180313118614937431033 45078279653734357758 180313118614937431032 67 (by decide) (by decide) (by decide)
  rw [d95castsub 180313118614937431033 1 (by decide)] at h
  simpa using h
theorem d95hA106_0 : (-2 : ZMod 19) ^ 3 = (11 : ZMod 19) := by
  have h := d95negpow 19 3 11 3 (by decide) (by decide) (by decide)
  simpa using h
theorem d95cA106_0 : ((11 : ℕ) : ZMod 19) ^ 3 = 1 := by
  have h := d95powcast 19 3 11 1 3 (by decide) (by decide)
  simpa using h
theorem d95hA106_1 : (-2 : ZMod 63486257) ^ 15871564 = -1 := by
  have h := d95negpow 63486257 15871564 63486256 25 (by decide) (by decide) (by decide)
  rw [d95castsub 63486257 1 (by decide)] at h
  simpa using h
theorem d95hA106_2 : (-2 : ZMod 311472476893812964845024120814332850352857) ^ 734604898334464539728830473618709552719 = -1 := by
  rw [show 734604898334464539728830473618709552719 = 14715801168433651279 + 2 ^ 64 * 39823011334635978590 by decide]
  have hw : (79860319067879581900634418299654813635221 : ZMod 311472476893812964845024120814332850352857) ^ 39823011334635978590 = (186038745882418910996521043136803627701771 : ZMod 311472476893812964845024120814332850352857) := by
    rw [show 39823011334635978590 = 2929523187216875358 + 2 ^ 64 * 2 by decide]
    exact d95pow_split 311472476893812964845024120814332850352857 79860319067879581900634418299654813635221 2929523187216875358 2 268931844391307242018900015775562697144898 110065630066886778042553901274612072201663 259594780801664115655964142907717215702809 186038745882418910996521043136803627701771 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := d95negpow_split 311472476893812964845024120814332850352857 14715801168433651279 39823011334635978590 105982982151520390552479367936928080492852 79860319067879581900634418299654813635221 186038745882418910996521043136803627701771 311472476893812964845024120814332850352856 (by decide) (by decide) (by decide) hw (by decide) (by decide)
  rw [d95castsub 311472476893812964845024120814332850352857 1 (by decide)] at h
  simpa using h
theorem d95hB91_0 : (-2 : ZMod 5) ^ 2 = -1 := by
  have h := d95negpow 5 2 4 3 (by decide) (by decide) (by decide)
  rw [d95castsub 5 1 (by decide)] at h
  simpa using h
theorem d95hB91_1 : (-2 : ZMod 7) ^ 3 = -1 := by
  have h := d95negpow 7 3 6 3 (by decide) (by decide) (by decide)
  rw [d95castsub 7 1 (by decide)] at h
  simpa using h
theorem d95hB91_2 : (-2 : ZMod 149) ^ 74 = -1 := by
  have h := d95negpow 149 74 148 8 (by decide) (by decide) (by decide)
  rw [d95castsub 149 1 (by decide)] at h
  simpa using h
theorem d95hB91_3 : (-2 : ZMod 5981) ^ 230 = -1 := by
  have h := d95negpow 5981 230 5980 9 (by decide) (by decide) (by decide)
  rw [d95castsub 5981 1 (by decide)] at h
  simpa using h
theorem d95hB91_4 : (-2 : ZMod 1678943416970174634355817547412775933) ^ 119924529783583902453986967672341138 = -1 := by
  rw [show 119924529783583902453986967672341138 = 7324314431964070546 + 2 ^ 64 * 6501121786283212 by decide]
  have hw : (1403915633316804579262432969834055668 : ZMod 1678943416970174634355817547412775933) ^ 6501121786283212 = (341578518859434478143828952634486154 : ZMod 1678943416970174634355817547412775933) :=
    d95powcast 1678943416970174634355817547412775933 6501121786283212 1403915633316804579262432969834055668 341578518859434478143828952634486154 65 (by decide) (by decide)
  have h := d95negpow_split 1678943416970174634355817547412775933 7324314431964070546 6501121786283212 1304556724772574572652202160540105799 1403915633316804579262432969834055668 341578518859434478143828952634486154 1678943416970174634355817547412775932 (by decide) (by decide) (by decide) hw (by decide) (by decide)
  rw [d95castsub 1678943416970174634355817547412775933 1 (by decide)] at h
  simpa using h
theorem d95hB92_0 : (-2 : ZMod 19) ^ 3 = (11 : ZMod 19) := by
  have h := d95negpow 19 3 11 3 (by decide) (by decide) (by decide)
  simpa using h
theorem d95cB92_0 : ((11 : ℕ) : ZMod 19) ^ 3 = 1 := by
  have h := d95powcast 19 3 11 1 3 (by decide) (by decide)
  simpa using h
theorem d95hB92_1 : (-2 : ZMod 8268597064504148614002376559504268006355057) ^ 13250956834141263804490988076128634625569 = -1 := by
  rw [show 13250956834141263804490988076128634625569 = 10196925361765703201 + 2 ^ 64 * 718335809354380013473 by decide]
  have hw : (291996828686591966872919746455538838241721 : ZMod 8268597064504148614002376559504268006355057) ^ 718335809354380013473 = (4749883321868797093238715519925205958554485 : ZMod 8268597064504148614002376559504268006355057) := by
    rw [show 718335809354380013473 = 17359534553417052065 + 2 ^ 64 * 38 by decide]
    exact d95pow_split 8268597064504148614002376559504268006355057 291996828686591966872919746455538838241721 17359534553417052065 38 4867437373414863175865777606284768942355615 3038600011271968788155969623429500952953329 3500886776614550149823380389638067479377329 4749883321868797093238715519925205958554485 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := d95negpow_split 8268597064504148614002376559504268006355057 10196925361765703201 718335809354380013473 4961519889165251029740001070221340142283247 291996828686591966872919746455538838241721 4749883321868797093238715519925205958554485 8268597064504148614002376559504268006355056 (by decide) (by decide) (by decide) hw (by decide) (by decide)
  rw [d95castsub 8268597064504148614002376559504268006355057 1 (by decide)] at h
  simpa using h
theorem d95hB95_0 : (-2 : ZMod 5) ^ 2 = -1 := by
  have h := d95negpow 5 2 4 3 (by decide) (by decide) (by decide)
  rw [d95castsub 5 1 (by decide)] at h
  simpa using h
theorem d95hB95_1 : (-2 : ZMod 439) ^ 73 = -1 := by
  have h := d95negpow 439 73 438 8 (by decide) (by decide) (by decide)
  rw [d95castsub 439 1 (by decide)] at h
  simpa using h
theorem d95hB95_2 : (-2 : ZMod 1932478493890946805914906230080040768683437) ^ 966239246945473402957453115040020384341718 = -1 := by
  rw [show 966239246945473402957453115040020384341718 = 10489722271211085526 + 2 ^ 64 * 52379934533952003387937 by decide]
  have hw : (132202967568666572801496624892571534593385 : ZMod 1932478493890946805914906230080040768683437) ^ 52379934533952003387937 = (621418748753494592827576688781018448596177 : ZMod 1932478493890946805914906230080040768683437) := by
    rw [show 52379934533952003387937 = 9628108690586350113 + 2 ^ 64 * 2839 by decide]
    exact d95pow_split 1932478493890946805914906230080040768683437 132202967568666572801496624892571534593385 9628108690586350113 2839 1796921118527964550579767995992370849331345 646794271529200622443026257625829940708002 1519551054029157612426482722009029184410541 621418748753494592827576688781018448596177 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := d95negpow_split 1932478493890946805914906230080040768683437 10489722271211085526 52379934533952003387937 421857344824833629066691941741737726877992 132202967568666572801496624892571534593385 621418748753494592827576688781018448596177 1932478493890946805914906230080040768683436 (by decide) (by decide) (by decide) hw (by decide) (by decide)
  rw [d95castsub 1932478493890946805914906230080040768683437 1 (by decide)] at h
  simpa using h
theorem d95hB105_0 : (-2 : ZMod 1765779838201) ^ 2102118855 = -1 := by
  have h := d95negpow 1765779838201 2102118855 1765779838200 32 (by decide) (by decide) (by decide)
  rw [d95castsub 1765779838201 1 (by decide)] at h
  simpa using h
theorem d95hB105_1 : (-2 : ZMod 141848643674028590593319687885593969087) ^ 23641440612338098432219947980932328181 = -1 := by
  rw [show 23641440612338098432219947980932328181 = 2007632232277682933 + 2 ^ 64 * 1281605063629200028 by decide]
  have hw : (2643580040742579940926380922243110786 : ZMod 141848643674028590593319687885593969087) ^ 1281605063629200028 = (98539915856123451336829872900509722140 : ZMod 141848643674028590593319687885593969087) :=
    d95powcast 141848643674028590593319687885593969087 1281605063629200028 2643580040742579940926380922243110786 98539915856123451336829872900509722140 65 (by decide) (by decide)
  have h := d95negpow_split 141848643674028590593319687885593969087 2007632232277682933 1281605063629200028 114107577007879151053675316083057485015 2643580040742579940926380922243110786 98539915856123451336829872900509722140 141848643674028590593319687885593969086 (by decide) (by decide) (by decide) hw (by decide) (by decide)
  rw [d95castsub 141848643674028590593319687885593969087 1 (by decide)] at h
  simpa using h
theorem d95hB109_0 : (-2 : ZMod 7) ^ 3 = -1 := by
  have h := d95negpow 7 3 6 3 (by decide) (by decide) (by decide)
  rw [d95castsub 7 1 (by decide)] at h
  simpa using h
theorem d95hB109_1 : (-2 : ZMod 29) ^ 14 = -1 := by
  have h := d95negpow 29 14 28 5 (by decide) (by decide) (by decide)
  rw [d95castsub 29 1 (by decide)] at h
  simpa using h
theorem d95hB109_2 : (-2 : ZMod 937) ^ 117 = -1 := by
  have h := d95negpow 937 117 936 8 (by decide) (by decide) (by decide)
  rw [d95castsub 937 1 (by decide)] at h
  simpa using h
theorem d95hB109_3 : (-2 : ZMod 106662345927082860915411457982732055565614841997) ^ 53331172963541430457705728991366027782807420998 = -1 := by
  rw [show 53331172963541430457705728991366027782807420998 = 10568961403698610246 + 2 ^ 64 * 2891088679413590832942462847 by decide]
  have hw : (47899904037203726220656295315731182664284558088 : ZMod 106662345927082860915411457982732055565614841997) ^ 2891088679413590832942462847 = (71562572250479230122525177558986437028327130016 : ZMod 106662345927082860915411457982732055565614841997) := by
    rw [show 2891088679413590832942462847 = 6519506619466823551 + 2 ^ 64 * 156726231 by decide]
    exact d95pow_split 106662345927082860915411457982732055565614841997 47899904037203726220656295315731182664284558088 6519506619466823551 156726231 1404788757111055718375667702334714500149865938 75280169975738230996992015371700870156039894772 27760095230460953425091441414987918370733336467 71562572250479230122525177558986437028327130016 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := d95negpow_split 106662345927082860915411457982732055565614841997 10568961403698610246 2891088679413590832942462847 51029695794004141875287251451456058941060664722 47899904037203726220656295315731182664284558088 71562572250479230122525177558986437028327130016 106662345927082860915411457982732055565614841996 (by decide) (by decide) (by decide) hw (by decide) (by decide)
  rw [d95castsub 106662345927082860915411457982732055565614841997 1 (by decide)] at h
  simpa using h
theorem d95caseA100 : ∀ t : ℕ, Nat.Coprime (3 ^ 100 + 2) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 31721 (2 ^ (6 * t) + 2) :=
    d95key 31721 793 ⟨15860, by decide⟩ d95hA100_0 t
  have b1 : Nat.Coprime 246451584544723 (2 ^ (6 * t) + 2) :=
    d95key3 246451584544723 41075264090787 204046638904683 (by decide) (by decide)
      (by simpa using d95hA100_1) d95cA100_1 t
  have b2 : Nat.Coprime 65924521656039679831393482841 (2 ^ (6 * t) + 2) :=
    d95key3 65924521656039679831393482841 549371013800330665261612357 14886635729366477945437089859 (by decide) (by decide)
      (by simpa using d95hA100_2) d95cA100_2 t
  rw [show (3 ^ 100 + 2 : ℕ) = 31721 * 246451584544723 * 65924521656039679831393482841 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2
theorem d95caseA103 : ∀ t : ℕ, Nat.Coprime (3 ^ 103 + 2) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 42101 (2 ^ (6 * t) + 2) :=
    d95key 42101 21050 ⟨21050, by decide⟩ d95hA103_0 t
  have b1 : Nat.Coprime 212563891927 (2 ^ (6 * t) + 2) :=
    d95key 212563891927 35427315321 ⟨106281945963, by decide⟩ d95hA103_1 t
  have b2 : Nat.Coprime 8623429290919 (2 ^ (6 * t) + 2) :=
    d95key 8623429290919 1437238215153 ⟨4311714645459, by decide⟩ d95hA103_2 t
  have b3 : Nat.Coprime 180313118614937431033 (2 ^ (6 * t) + 2) :=
    d95key 180313118614937431033 45078279653734357758 ⟨90156559307468715516, by decide⟩ d95hA103_3 t
  rw [show (3 ^ 103 + 2 : ℕ) = 42101 * 212563891927 * 8623429290919 * 180313118614937431033 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2) b3
theorem d95caseA106 : ∀ t : ℕ, Nat.Coprime (3 ^ 106 + 2) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 19 (2 ^ (6 * t) + 2) :=
    d95key3 19 3 11 (by decide) (by decide)
      (by simpa using d95hA106_0) d95cA106_0 t
  have b1 : Nat.Coprime 63486257 (2 ^ (6 * t) + 2) :=
    d95key 63486257 15871564 ⟨31743128, by decide⟩ d95hA106_1 t
  have b2 : Nat.Coprime 311472476893812964845024120814332850352857 (2 ^ (6 * t) + 2) :=
    d95key 311472476893812964845024120814332850352857 734604898334464539728830473618709552719 ⟨155736238446906482422512060407166425176428, by decide⟩ d95hA106_2 t
  rw [show (3 ^ 106 + 2 : ℕ) = 19 * 63486257 * 311472476893812964845024120814332850352857 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2
theorem d95caseB91 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 91 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 5 (2 ^ (6 * t) + 2) :=
    d95key 5 2 ⟨2, by decide⟩ d95hB91_0 t
  have b1 : Nat.Coprime 7 (2 ^ (6 * t) + 2) :=
    d95key 7 3 ⟨3, by decide⟩ d95hB91_1 t
  have b2 : Nat.Coprime 149 (2 ^ (6 * t) + 2) :=
    d95key 149 74 ⟨74, by decide⟩ d95hB91_2 t
  have b3 : Nat.Coprime 5981 (2 ^ (6 * t) + 2) :=
    d95key 5981 230 ⟨2990, by decide⟩ d95hB91_3 t
  have b4 : Nat.Coprime 1678943416970174634355817547412775933 (2 ^ (6 * t) + 2) :=
    d95key 1678943416970174634355817547412775933 119924529783583902453986967672341138 ⟨839471708485087317177908773706387966, by decide⟩ d95hB91_4 t
  rw [show (2 * 3 ^ 91 + 1 : ℕ) = 5 * 7 * 149 * 5981 * 1678943416970174634355817547412775933 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2) b3) b4
theorem d95caseB92 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 92 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 19 (2 ^ (6 * t) + 2) :=
    d95key3 19 3 11 (by decide) (by decide)
      (by simpa using d95hB92_0) d95cB92_0 t
  have b1 : Nat.Coprime 8268597064504148614002376559504268006355057 (2 ^ (6 * t) + 2) :=
    d95key 8268597064504148614002376559504268006355057 13250956834141263804490988076128634625569 ⟨4134298532252074307001188279752134003177528, by decide⟩ d95hB92_1 t
  rw [show (2 * 3 ^ 92 + 1 : ℕ) = 19 * 8268597064504148614002376559504268006355057 by decide]
  exact Nat.Coprime.mul_left (b0) b1
theorem d95caseB95 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 95 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 5 (2 ^ (6 * t) + 2) :=
    d95key 5 2 ⟨2, by decide⟩ d95hB95_0 t
  have b1 : Nat.Coprime 439 (2 ^ (6 * t) + 2) :=
    d95key 439 73 ⟨219, by decide⟩ d95hB95_1 t
  have b2 : Nat.Coprime 1932478493890946805914906230080040768683437 (2 ^ (6 * t) + 2) :=
    d95key 1932478493890946805914906230080040768683437 966239246945473402957453115040020384341718 ⟨966239246945473402957453115040020384341718, by decide⟩ d95hB95_2 t
  rw [show (2 * 3 ^ 95 + 1 : ℕ) = 5 * 439 * 1932478493890946805914906230080040768683437 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2
theorem d95caseB105 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 105 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 1765779838201 (2 ^ (6 * t) + 2) :=
    d95key 1765779838201 2102118855 ⟨882889919100, by decide⟩ d95hB105_0 t
  have b1 : Nat.Coprime 141848643674028590593319687885593969087 (2 ^ (6 * t) + 2) :=
    d95key 141848643674028590593319687885593969087 23641440612338098432219947980932328181 ⟨70924321837014295296659843942796984543, by decide⟩ d95hB105_1 t
  rw [show (2 * 3 ^ 105 + 1 : ℕ) = 1765779838201 * 141848643674028590593319687885593969087 by decide]
  exact Nat.Coprime.mul_left (b0) b1
theorem d95caseB109 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 109 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 7 (2 ^ (6 * t) + 2) :=
    d95key 7 3 ⟨3, by decide⟩ d95hB109_0 t
  have b1 : Nat.Coprime 29 (2 ^ (6 * t) + 2) :=
    d95key 29 14 ⟨14, by decide⟩ d95hB109_1 t
  have b2 : Nat.Coprime 937 (2 ^ (6 * t) + 2) :=
    d95key 937 117 ⟨468, by decide⟩ d95hB109_2 t
  have b3 : Nat.Coprime 106662345927082860915411457982732055565614841997 (2 ^ (6 * t) + 2) :=
    d95key 106662345927082860915411457982732055565614841997 53331172963541430457705728991366027782807420998 ⟨53331172963541430457705728991366027782807420998, by decide⟩ d95hB109_3 t
  rw [show (2 * 3 ^ 109 + 1 : ℕ) = 7 * 29 * 937 * 106662345927082860915411457982732055565614841997 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2) b3
theorem Conjectures.ArxivProblems.EvenBandThreeAdicNeverCoprimeExt3 : (∀ t : ℕ, Nat.Coprime (3 ^ 100 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 103 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 106 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 91 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 92 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 95 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 105 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 109 + 1) (2 ^ (6 * t) + 2)) := by
  intro t
  exact ⟨d95caseA100 t, d95caseA103 t, d95caseA106 t, d95caseB91 t, d95caseB92 t, d95caseB95 t, d95caseB105 t, d95caseB109 t⟩
