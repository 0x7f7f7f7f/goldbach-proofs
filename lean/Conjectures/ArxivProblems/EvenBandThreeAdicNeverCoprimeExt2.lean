import Mathlib

def d94pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | f + 1, a, e, n =>
      if e % 2 = 0 then d94pm f ((a * a) % n) (e / 2) n
      else (a * d94pm f ((a * a) % n) (e / 2) n) % n

theorem d94castmod (x n : ℕ) : ((x % n : ℕ) : ZMod n) = (x : ZMod n) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq x n)

theorem d94pm_spec : ∀ (f a e n : ℕ), e < 2 ^ f →
    ((d94pm f a e n : ℕ) : ZMod n) = (a : ZMod n) ^ e := by
  intro f
  induction f with
  | zero =>
      intro a e n h
      have he : e = 0 := by simpa using h
      simp [d94pm, he]
  | succ f ih =>
      intro a e n h
      have h2 : e / 2 < 2 ^ f := by
        have h' : e < 2 ^ f * 2 := by rwa [pow_succ] at h
        omega
      have hsq : (((a * a) % n : ℕ) : ZMod n) = (a : ZMod n) ^ 2 := by
        rw [d94castmod]; push_cast; ring
      by_cases he : e % 2 = 0
      · have hunf : d94pm (f + 1) a e n = d94pm f ((a * a) % n) (e / 2) n := by
          simp [d94pm, he]
        rw [hunf, ih _ _ _ h2, hsq, ← pow_mul, show 2 * (e / 2) = e by omega]
      · have hunf : d94pm (f + 1) a e n =
            (a * d94pm f ((a * a) % n) (e / 2) n) % n := by
          simp [d94pm, he]
        rw [hunf, d94castmod]
        push_cast
        rw [ih _ _ _ h2, hsq, ← pow_mul]
        conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ']

theorem d94powcast (q e a v f : ℕ) (hf : e < 2 ^ f)
    (hv : d94pm f a e q = v) : ((a : ℕ) : ZMod q) ^ e = (v : ZMod q) := by
  have h := d94pm_spec f a e q hf
  rw [hv] at h
  exact h.symm

theorem d94castsub (q k : ℕ) (h : k ≤ q) :
    ((q - k : ℕ) : ZMod q) = -(k : ZMod q) := by
  have h1 : ((q - k + k : ℕ) : ZMod q) = 0 := by
    simp [Nat.sub_add_cancel h]
  push_cast at h1
  exact eq_neg_of_add_eq_zero_left h1

theorem d94negpow (q e v f : ℕ) (hq : 2 ≤ q) (hf : e < 2 ^ f)
    (hv : d94pm f (q - 2) e q = v) : (-2 : ZMod q) ^ e = (v : ZMod q) := by
  have h := d94powcast q e (q - 2) v f hf hv
  have hbase : ((q - 2 : ℕ) : ZMod q) = (-2 : ZMod q) := by
    have h2 := d94castsub q 2 hq
    simpa using h2
  rw [hbase] at h
  exact h
theorem d94negpow_split (q e0 e1 v0 b v1 v : ℕ) (hq : 2 ≤ q)
    (hv0 : d94pm 65 (q - 2) e0 q = v0)
    (hb : d94pm 65 (q - 2) (2 ^ 64) q = b)
    (hv1 : d94pm 65 b e1 q = v1)
    (he0 : e0 < 2 ^ 65) (he1 : e1 < 2 ^ 65)
    (hmul : (v0 * v1) % q = v) :
    (-2 : ZMod q) ^ (e0 + 2 ^ 64 * e1) = (v : ZMod q) := by
  have h0 := d94negpow q e0 v0 65 hq he0 hv0
  have hbase := d94negpow q (2 ^ 64) b 65 hq (by decide) hb
  have h1 := d94powcast q e1 b v1 65 he1 hv1
  rw [pow_add, pow_mul, hbase, h0, h1]
  have hcast : (((v0 * v1) % q : ℕ) : ZMod q) = (v : ZMod q) := by rw [hmul]
  rw [← hcast, d94castmod]
  push_cast
  ring
theorem d94key : ∀ A e : ℕ, Odd A → (-2 : ZMod A) ^ e = -1 →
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
theorem d94key3 : ∀ A e c : ℕ, Nat.Coprime A (c - 1) → 1 ≤ c →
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
theorem d94hA74_0 : (-2 : ZMod 4507) ^ 751 = (791 : ZMod 4507) := by
  have h := d94negpow 4507 751 791 11 (by decide) (by decide) (by decide)
  simpa using h
theorem d94cA74_0 : ((791 : ℕ) : ZMod 4507) ^ 3 = 1 := by
  have h := d94powcast 4507 3 791 1 3 (by decide) (by decide)
  simpa using h
theorem d94hA74_1 : (-2 : ZMod 9607643414857) ^ 133439491873 = (1319856351439 : ZMod 9607643414857) := by
  have h := d94negpow 9607643414857 133439491873 1319856351439 38 (by decide) (by decide) (by decide)
  simpa using h
theorem d94cA74_1 : ((1319856351439 : ℕ) : ZMod 9607643414857) ^ 3 = 1 := by
  have h := d94powcast 9607643414857 3 1319856351439 1 3 (by decide) (by decide)
  simpa using h
theorem d94hA74_2 : (-2 : ZMod 4682398966136450729) ^ 1170599741534112682 = -1 := by
  have h := d94negpow 4682398966136450729 1170599741534112682 4682398966136450728 62 (by decide) (by decide) (by decide)
  rw [d94castsub 4682398966136450729 1 (by decide)] at h
  simpa using h
theorem d94hA89_0 : (-2 : ZMod 5) ^ 2 = -1 := by
  have h := d94negpow 5 2 4 3 (by decide) (by decide) (by decide)
  rw [d94castsub 5 1 (by decide)] at h
  simpa using h
theorem d94hA89_1 : (-2 : ZMod 49) ^ 14 = (18 : ZMod 49) := by
  have h := d94negpow 49 14 18 5 (by decide) (by decide) (by decide)
  simpa using h
theorem d94cA89_1 : ((18 : ℕ) : ZMod 49) ^ 3 = 1 := by
  have h := d94powcast 49 3 18 1 3 (by decide) (by decide)
  simpa using h
theorem d94hA89_2 : (-2 : ZMod 22993) ^ 5748 = -1 := by
  have h := d94negpow 22993 5748 22992 14 (by decide) (by decide) (by decide)
  rw [d94castsub 22993 1 (by decide)] at h
  simpa using h
theorem d94hA89_3 : (-2 : ZMod 516451979504422518766663825191205921) ^ 64556497438052814845832978148900740 = -1 := by
  rw [show 64556497438052814845832978148900740 = 2819337063035846532 + 2 ^ 64 * 3499614738519588 by decide]
  have h := d94negpow_split 516451979504422518766663825191205921 2819337063035846532 3499614738519588 458828983110792099727545275041916588 349531836028655009852824390028372593 176600608939337246242763039607496677 516451979504422518766663825191205920 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [d94castsub 516451979504422518766663825191205921 1 (by decide)] at h
  simpa using h
theorem d94hB75_0 : (-2 : ZMod 5) ^ 2 = -1 := by
  have h := d94negpow 5 2 4 3 (by decide) (by decide) (by decide)
  rw [d94castsub 5 1 (by decide)] at h
  simpa using h
theorem d94hB75_1 : (-2 : ZMod 33245780357) ^ 16622890178 = -1 := by
  have h := d94negpow 33245780357 16622890178 33245780356 35 (by decide) (by decide) (by decide)
  rw [d94castsub 33245780357 1 (by decide)] at h
  simpa using h
theorem d94hB75_2 : (-2 : ZMod 2074393519399) ^ 345732253233 = -1 := by
  have h := d94negpow 2074393519399 345732253233 2074393519398 40 (by decide) (by decide) (by decide)
  rw [d94castsub 2074393519399 1 (by decide)] at h
  simpa using h
theorem d94hB75_3 : (-2 : ZMod 3527982457561) ^ 29399853813 = -1 := by
  have h := d94negpow 3527982457561 29399853813 3527982457560 36 (by decide) (by decide) (by decide)
  rw [d94castsub 3527982457561 1 (by decide)] at h
  simpa using h
theorem d94hB77_0 : (-2 : ZMod 97) ^ 24 = -1 := by
  have h := d94negpow 97 24 96 6 (by decide) (by decide) (by decide)
  rw [d94castsub 97 1 (by decide)] at h
  simpa using h
theorem d94hB77_1 : (-2 : ZMod 2383) ^ 397 = -1 := by
  have h := d94negpow 2383 397 2382 10 (by decide) (by decide) (by decide)
  rw [d94castsub 2383 1 (by decide)] at h
  simpa using h
theorem d94hB77_2 : (-2 : ZMod 2296873) ^ 574218 = -1 := by
  have h := d94negpow 2296873 574218 2296872 21 (by decide) (by decide) (by decide)
  rw [d94castsub 2296873 1 (by decide)] at h
  simpa using h
theorem d94hB77_3 : (-2 : ZMod 430921) ^ 2565 = (171548 : ZMod 430921) := by
  have h := d94negpow 430921 2565 171548 13 (by decide) (by decide) (by decide)
  simpa using h
theorem d94cB77_3 : ((171548 : ℕ) : ZMod 430921) ^ 3 = 1 := by
  have h := d94powcast 430921 3 171548 1 3 (by decide) (by decide)
  simpa using h
theorem d94hB77_4 : (-2 : ZMod 47855977429459906969) ^ 11963994357364976742 = -1 := by
  have h := d94negpow 47855977429459906969 11963994357364976742 47855977429459906968 65 (by decide) (by decide) (by decide)
  rw [d94castsub 47855977429459906969 1 (by decide)] at h
  simpa using h
theorem d94hB82_0 : (-2 : ZMod 2371) ^ 395 = (1906 : ZMod 2371) := by
  have h := d94negpow 2371 395 1906 10 (by decide) (by decide) (by decide)
  simpa using h
theorem d94cB82_0 : ((1906 : ℕ) : ZMod 2371) ^ 3 = 1 := by
  have h := d94powcast 2371 3 1906 1 3 (by decide) (by decide)
  simpa using h
theorem d94hB82_1 : (-2 : ZMod 1122125233849947962753900372718219889) ^ 140265654231243495344237546589777486 = -1 := by
  rw [show 140265654231243495344237546589777486 = 4594456008689053262 + 2 ^ 64 * 7603816352130739 by decide]
  have h := d94negpow_split 1122125233849947962753900372718219889 4594456008689053262 7603816352130739 713994119613567317181253038010903374 179109479009737074664118167504989074 454159312991112262761541177209656283 1122125233849947962753900372718219888 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [d94castsub 1122125233849947962753900372718219889 1 (by decide)] at h
  simpa using h
theorem d94hB85_0 : (-2 : ZMod 7) ^ 3 = -1 := by
  have h := d94negpow 7 3 6 3 (by decide) (by decide) (by decide)
  rw [d94castsub 7 1 (by decide)] at h
  simpa using h
theorem d94hB85_1 : (-2 : ZMod 197) ^ 98 = -1 := by
  have h := d94negpow 197 98 196 8 (by decide) (by decide) (by decide)
  rw [d94castsub 197 1 (by decide)] at h
  simpa using h
theorem d94hB85_2 : (-2 : ZMod 52092161780545408797401334416462859053) ^ 26046080890272704398700667208231429526 = -1 := by
  rw [show 26046080890272704398700667208231429526 = 1964023987509798294 + 2 ^ 64 * 1411960874298342377 by decide]
  have h := d94negpow_split 52092161780545408797401334416462859053 1964023987509798294 1411960874298342377 38354112468620461079510640865150916853 27902419414345947938712552056608978747 659266044914542128063543534668091030 52092161780545408797401334416462859052 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [d94castsub 52092161780545408797401334416462859053 1 (by decide)] at h
  simpa using h
theorem d94hB86_0 : (-2 : ZMod 46549891) ^ 7758315 = (8338450 : ZMod 46549891) := by
  have h := d94negpow 46549891 7758315 8338450 24 (by decide) (by decide) (by decide)
  simpa using h
theorem d94cB86_0 : ((8338450 : ℕ) : ZMod 46549891) ^ 3 = 1 := by
  have h := d94powcast 46549891 3 8338450 1 3 (by decide) (by decide)
  simpa using h
theorem d94hB86_1 : (-2 : ZMod 2665433) ^ 666358 = -1 := by
  have h := d94negpow 2665433 666358 2665432 21 (by decide) (by decide) (by decide)
  rw [d94castsub 2665433 1 (by decide)] at h
  simpa using h
theorem d94hB86_2 : (-2 : ZMod 1736886593010742750483512953) ^ 434221648252685687620878238 = -1 := by
  rw [show 434221648252685687620878238 = 13259333662802427806 + 2 ^ 64 * 23539202 by decide]
  have h := d94negpow_split 1736886593010742750483512953 13259333662802427806 23539202 1366105963008258929060287800 1709210574392365632001527165 884823813022132328778544858 1736886593010742750483512952 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [d94castsub 1736886593010742750483512953 1 (by decide)] at h
  simpa using h
theorem d94hB87_0 : (-2 : ZMod 25) ^ 10 = -1 := by
  have h := d94negpow 25 10 24 5 (by decide) (by decide) (by decide)
  rw [d94castsub 25 1 (by decide)] at h
  simpa using h
theorem d94hB87_1 : (-2 : ZMod 359137) ^ 516 = -1 := by
  have h := d94negpow 359137 516 359136 11 (by decide) (by decide) (by decide)
  rw [d94castsub 359137 1 (by decide)] at h
  simpa using h
theorem d94hB87_2 : (-2 : ZMod 740487271) ^ 123414545 = -1 := by
  have h := d94negpow 740487271 123414545 740487270 28 (by decide) (by decide) (by decide)
  rw [d94castsub 740487271 1 (by decide)] at h
  simpa using h
theorem d94hB87_3 : (-2 : ZMod 97243683175941165253602073) ^ 1350606710776960628522251 = -1 := by
  rw [show 1350606710776960628522251 = 9896676242097405195 + 2 ^ 64 * 73216 by decide]
  have h := d94negpow_split 97243683175941165253602073 9896676242097405195 73216 45427149888048694529284262 24607931121245236313228996 17062200995431494760447136 97243683175941165253602072 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [d94castsub 97243683175941165253602073 1 (by decide)] at h
  simpa using h
theorem d94caseA74 : ∀ t : ℕ, Nat.Coprime (3 ^ 74 + 2) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 4507 (2 ^ (6 * t) + 2) :=
    d94key3 4507 751 791 (by decide) (by decide)
      (by simpa using d94hA74_0) d94cA74_0 t
  have b1 : Nat.Coprime 9607643414857 (2 ^ (6 * t) + 2) :=
    d94key3 9607643414857 133439491873 1319856351439 (by decide) (by decide)
      (by simpa using d94hA74_1) d94cA74_1 t
  have b2 : Nat.Coprime 4682398966136450729 (2 ^ (6 * t) + 2) :=
    d94key 4682398966136450729 1170599741534112682 ⟨2341199483068225364, by decide⟩ d94hA74_2 t
  rw [show (3 ^ 74 + 2 : ℕ) = 4507 * 9607643414857 * 4682398966136450729 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2
theorem d94caseA89 : ∀ t : ℕ, Nat.Coprime (3 ^ 89 + 2) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 5 (2 ^ (6 * t) + 2) :=
    d94key 5 2 ⟨2, by decide⟩ d94hA89_0 t
  have b1 : Nat.Coprime 49 (2 ^ (6 * t) + 2) :=
    d94key3 49 14 18 (by decide) (by decide)
      (by simpa using d94hA89_1) d94cA89_1 t
  have b2 : Nat.Coprime 22993 (2 ^ (6 * t) + 2) :=
    d94key 22993 5748 ⟨11496, by decide⟩ d94hA89_2 t
  have b3 : Nat.Coprime 516451979504422518766663825191205921 (2 ^ (6 * t) + 2) :=
    d94key 516451979504422518766663825191205921 64556497438052814845832978148900740 ⟨258225989752211259383331912595602960, by decide⟩ d94hA89_3 t
  rw [show (3 ^ 89 + 2 : ℕ) = 5 * 49 * 22993 * 516451979504422518766663825191205921 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2) b3
theorem d94caseB75 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 75 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 5 (2 ^ (6 * t) + 2) :=
    d94key 5 2 ⟨2, by decide⟩ d94hB75_0 t
  have b1 : Nat.Coprime 33245780357 (2 ^ (6 * t) + 2) :=
    d94key 33245780357 16622890178 ⟨16622890178, by decide⟩ d94hB75_1 t
  have b2 : Nat.Coprime 2074393519399 (2 ^ (6 * t) + 2) :=
    d94key 2074393519399 345732253233 ⟨1037196759699, by decide⟩ d94hB75_2 t
  have b3 : Nat.Coprime 3527982457561 (2 ^ (6 * t) + 2) :=
    d94key 3527982457561 29399853813 ⟨1763991228780, by decide⟩ d94hB75_3 t
  rw [show (2 * 3 ^ 75 + 1 : ℕ) = 5 * 33245780357 * 2074393519399 * 3527982457561 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2) b3
theorem d94caseB77 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 77 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 97 (2 ^ (6 * t) + 2) :=
    d94key 97 24 ⟨48, by decide⟩ d94hB77_0 t
  have b1 : Nat.Coprime 2383 (2 ^ (6 * t) + 2) :=
    d94key 2383 397 ⟨1191, by decide⟩ d94hB77_1 t
  have b2 : Nat.Coprime 2296873 (2 ^ (6 * t) + 2) :=
    d94key 2296873 574218 ⟨1148436, by decide⟩ d94hB77_2 t
  have b3 : Nat.Coprime 430921 (2 ^ (6 * t) + 2) :=
    d94key3 430921 2565 171548 (by decide) (by decide)
      (by simpa using d94hB77_3) d94cB77_3 t
  have b4 : Nat.Coprime 47855977429459906969 (2 ^ (6 * t) + 2) :=
    d94key 47855977429459906969 11963994357364976742 ⟨23927988714729953484, by decide⟩ d94hB77_4 t
  rw [show (2 * 3 ^ 77 + 1 : ℕ) = 97 * 2383 * 2296873 * 430921 * 47855977429459906969 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2) b3) b4
theorem d94caseB82 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 82 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 2371 (2 ^ (6 * t) + 2) :=
    d94key3 2371 395 1906 (by decide) (by decide)
      (by simpa using d94hB82_0) d94cB82_0 t
  have b1 : Nat.Coprime 1122125233849947962753900372718219889 (2 ^ (6 * t) + 2) :=
    d94key 1122125233849947962753900372718219889 140265654231243495344237546589777486 ⟨561062616924973981376950186359109944, by decide⟩ d94hB82_1 t
  rw [show (2 * 3 ^ 82 + 1 : ℕ) = 2371 * 1122125233849947962753900372718219889 by decide]
  exact Nat.Coprime.mul_left (b0) b1
theorem d94caseB85 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 85 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 7 (2 ^ (6 * t) + 2) :=
    d94key 7 3 ⟨3, by decide⟩ d94hB85_0 t
  have b1 : Nat.Coprime 197 (2 ^ (6 * t) + 2) :=
    d94key 197 98 ⟨98, by decide⟩ d94hB85_1 t
  have b2 : Nat.Coprime 52092161780545408797401334416462859053 (2 ^ (6 * t) + 2) :=
    d94key 52092161780545408797401334416462859053 26046080890272704398700667208231429526 ⟨26046080890272704398700667208231429526, by decide⟩ d94hB85_2 t
  rw [show (2 * 3 ^ 85 + 1 : ℕ) = 7 * 197 * 52092161780545408797401334416462859053 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2
theorem d94caseB86 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 86 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 46549891 (2 ^ (6 * t) + 2) :=
    d94key3 46549891 7758315 8338450 (by decide) (by decide)
      (by simpa using d94hB86_0) d94cB86_0 t
  have b1 : Nat.Coprime 2665433 (2 ^ (6 * t) + 2) :=
    d94key 2665433 666358 ⟨1332716, by decide⟩ d94hB86_1 t
  have b2 : Nat.Coprime 1736886593010742750483512953 (2 ^ (6 * t) + 2) :=
    d94key 1736886593010742750483512953 434221648252685687620878238 ⟨868443296505371375241756476, by decide⟩ d94hB86_2 t
  rw [show (2 * 3 ^ 86 + 1 : ℕ) = 46549891 * 2665433 * 1736886593010742750483512953 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2
theorem d94caseB87 : ∀ t : ℕ, Nat.Coprime (2 * 3 ^ 87 + 1) (2 ^ (6 * t) + 2) := by
  intro t
  have b0 : Nat.Coprime 25 (2 ^ (6 * t) + 2) :=
    d94key 25 10 ⟨12, by decide⟩ d94hB87_0 t
  have b1 : Nat.Coprime 359137 (2 ^ (6 * t) + 2) :=
    d94key 359137 516 ⟨179568, by decide⟩ d94hB87_1 t
  have b2 : Nat.Coprime 740487271 (2 ^ (6 * t) + 2) :=
    d94key 740487271 123414545 ⟨370243635, by decide⟩ d94hB87_2 t
  have b3 : Nat.Coprime 97243683175941165253602073 (2 ^ (6 * t) + 2) :=
    d94key 97243683175941165253602073 1350606710776960628522251 ⟨48621841587970582626801036, by decide⟩ d94hB87_3 t
  rw [show (2 * 3 ^ 87 + 1 : ℕ) = 25 * 359137 * 740487271 * 97243683175941165253602073 by decide]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (b0) b1) b2) b3
theorem Conjectures.ArxivProblems.EvenBandThreeAdicNeverCoprimeExt2 : (∀ t : ℕ, Nat.Coprime (3 ^ 74 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 89 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 75 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 77 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 82 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 85 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 86 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 87 + 1) (2 ^ (6 * t) + 2)) := by
  intro t
  exact ⟨d94caseA74 t, d94caseA89 t, d94caseB75 t, d94caseB77 t, d94caseB82 t, d94caseB85 t, d94caseB86 t, d94caseB87 t⟩
