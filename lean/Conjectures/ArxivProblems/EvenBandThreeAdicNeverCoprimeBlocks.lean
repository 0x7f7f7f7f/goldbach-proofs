import Mathlib

private def ebPow (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, e =>
    let u := ebPow a m n (e/2)
    (u * u * (if e % 2 = 1 then a else 1)) % m

private theorem ebPow_spec (a m n e : ℕ) (h : e < 2^n) :
    a^e ≡ ebPow a m n e [MOD m] := by
  induction n generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, ebPow, Nat.ModEq]
  | succ n ih =>
    rw [pow_succ] at h
    have hu := ih (e/2) (by omega)
    have he : a^e = a^(e/2)*a^(e/2)*(if e % 2 = 1 then a else 1) := by
      rw [← pow_add]
      split
      · rw [← pow_succ]
        congr 1
        omega
      · rw [mul_one]
        congr 1
        omega
    rw [he, ebPow]
    exact ((hu.mul hu).mul_right _).trans (Nat.mod_modEq _ _).symm

private theorem ebCert (m n e t : ℕ) (h : e < 2^n) (hm : 2 ≤ m)
    (hp : ebPow 64 m n e = 1) (hc : Nat.Coprime m (ebPow (m-2) m n e - 1)) :
    Nat.Coprime m (64^t + 2) := by
  let g := m.gcd (64^t+2)
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgn : g ∣ 64^t+2 := Nat.gcd_dvd_right _ _
  have he : 64^t ≡ m-2 [MOD g] := by
    apply Nat.ModEq.add_right_cancel' 2
    rw [Nat.sub_add_cancel hm]
    exact hgn.modEq_zero_nat.trans hgm.zero_modEq_nat
  have hp' : 64^e ≡ 1 [MOD g] := by
    rw [← hp]
    exact Nat.ModEq.of_dvd hgm (ebPow_spec 64 m n e h)
  have hh : 1 ≡ ebPow (m-2) m n e [MOD g] := by
    calc
      1 = 1^t := (one_pow t).symm
      _ ≡ (64^e)^t [MOD g] := hp'.symm.pow _
      _ = (64^t)^e := by rw [←pow_mul, ←pow_mul, Nat.mul_comm e t]
      _ ≡ (m-2)^e [MOD g] := he.pow e
      _ ≡ ebPow (m-2) m n e [MOD g] := Nat.ModEq.of_dvd hgm (ebPow_spec _ _ _ _ h)
  exact Nat.eq_one_of_dvd_coprimes hc hgm hh.dvd'

private theorem eb97 (t : ℕ) : Nat.Coprime 97 (64^t + 2) :=
  ebCert 97 4 8 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb1129 (t : ℕ) : Nat.Coprime 1129 (64^t + 2) :=
  ebCert 1129 7 94 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb10613 (t : ℕ) : Nat.Coprime 10613 (64^t + 2) :=
  ebCert 10613 13 5306 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb60089 (t : ℕ) : Nat.Coprime 60089 (64^t + 2) :=
  ebCert 60089 13 7511 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb58027 (t : ℕ) : Nat.Coprime 58027 (64^t + 2) :=
  ebCert 58027 14 9671 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb5 (t : ℕ) : Nat.Coprime 5 (64^t + 2) :=
  ebCert 5 2 2 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb7 (t : ℕ) : Nat.Coprime 7 (64^t + 2) :=
  ebCert 7 1 1 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb1960867924711 (t : ℕ) : Nat.Coprime 1960867924711 (64^t + 2) :=
  ebCert 1960867924711 36 65362264157 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb19 (t : ℕ) : Nat.Coprime 19 (64^t + 2) :=
  ebCert 19 2 3 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb7300529 (t : ℕ) : Nat.Coprime 7300529 (64^t + 2) :=
  ebCert 7300529 21 1825132 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb120230521 (t : ℕ) : Nat.Coprime 120230521 (64^t + 2) :=
  ebCert 120230521 23 5009605 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb17 (t : ℕ) : Nat.Coprime 17 (64^t + 2) :=
  ebCert 17 3 4 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb40771 (t : ℕ) : Nat.Coprime 40771 (64^t + 2) :=
  ebCert 40771 11 1359 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb18960241 (t : ℕ) : Nat.Coprime 18960241 (64^t + 2) :=
  ebCert 18960241 19 395005 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb102793 (t : ℕ) : Nat.Coprime 102793 (64^t + 2) :=
  ebCert 102793 13 4283 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb10387538177 (t : ℕ) : Nat.Coprime 10387538177 (64^t + 2) :=
  ebCert 10387538177 30 649221136 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb1170408739 (t : ℕ) : Nat.Coprime 1170408739 (64^t + 2) :=
  ebCert 1170408739 28 195068123 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb751 (t : ℕ) : Nat.Coprime 751 (64^t + 2) :=
  ebCert 751 7 125 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb1387597351233433 (t : ℕ) : Nat.Coprime 1387597351233433 (64^t + 2) :=
  ebCert 1387597351233433 47 115633112602786 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb31 (t : ℕ) : Nat.Coprime 31 (64^t + 2) :=
  ebCert 31 3 5 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb101 (t : ℕ) : Nat.Coprime 101 (64^t + 2) :=
  ebCert 101 6 50 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb457 (t : ℕ) : Nat.Coprime 457 (64^t + 2) :=
  ebCert 457 6 38 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb14621 (t : ℕ) : Nat.Coprime 14621 (64^t + 2) :=
  ebCert 14621 13 7310 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb29 (t : ℕ) : Nat.Coprime 29 (64^t + 2) :=
  ebCert 29 4 14 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb4057 (t : ℕ) : Nat.Coprime 4057 (64^t + 2) :=
  ebCert 4057 8 169 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb2057597 (t : ℕ) : Nat.Coprime 2057597 (64^t + 2) :=
  ebCert 2057597 20 1028798 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb79 (t : ℕ) : Nat.Coprime 79 (64^t + 2) :=
  ebCert 79 4 13 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb173 (t : ℕ) : Nat.Coprime 173 (64^t + 2) :=
  ebCert 173 7 86 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb1464302190649 (t : ℕ) : Nat.Coprime 1464302190649 (64^t + 2) :=
  ebCert 1464302190649 37 122025182554 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb653 (t : ℕ) : Nat.Coprime 653 (64^t + 2) :=
  ebCert 653 9 326 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb5209 (t : ℕ) : Nat.Coprime 5209 (64^t + 2) :=
  ebCert 5209 8 217 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb476564169391 (t : ℕ) : Nat.Coprime 476564169391 (64^t + 2) :=
  ebCert 476564169391 37 79427361565 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb113 (t : ℕ) : Nat.Coprime 113 (64^t + 2) :=
  ebCert 113 4 14 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb233 (t : ℕ) : Nat.Coprime 233 (64^t + 2) :=
  ebCert 233 5 29 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb331 (t : ℕ) : Nat.Coprime 331 (64^t + 2) :=
  ebCert 331 3 5 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb225997088935537 (t : ℕ) : Nat.Coprime 225997088935537 (64^t + 2) :=
  ebCert 225997088935537 43 4708272686157 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb16339 (t : ℕ) : Nat.Coprime 16339 (64^t + 2) :=
  ebCert 16339 12 2723 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb1084881341532835681 (t : ℕ) : Nat.Coprime 1084881341532835681 (64^t + 2) :=
  ebCert 1084881341532835681 54 9040677846106964 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb25 (t : ℕ) : Nat.Coprime 25 (64^t + 2) :=
  ebCert 25 4 10 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb823 (t : ℕ) : Nat.Coprime 823 (64^t + 2) :=
  ebCert 823 8 137 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb3142157 (t : ℕ) : Nat.Coprime 3142157 (64^t + 2) :=
  ebCert 3142157 21 1571078 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb850417 (t : ℕ) : Nat.Coprime 850417 (64^t + 2) :=
  ebCert 850417 15 17717 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb967229 (t : ℕ) : Nat.Coprime 967229 (64^t + 2) :=
  ebCert 967229 19 483614 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb2900813 (t : ℕ) : Nat.Coprime 2900813 (64^t + 2) :=
  ebCert 2900813 16 50014 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb23569680956005637 (t : ℕ) : Nat.Coprime 23569680956005637 (64^t + 2) :=
  ebCert 23569680956005637 54 11784840478002818 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)



theorem Conjectures.ArxivProblems.EvenBandThreeAdicNeverCoprimeBlocks : (∀ t : ℕ, Nat.Coprime (3 ^ 19 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 20 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 29 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 34 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 38 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 40 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 41 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 21 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 25 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 35 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 39 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 44 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 46 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 47 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 49 + 1) (2 ^ (6 * t) + 2)) := by
  intro t
  rw [pow_mul]
  exact ⟨(Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb97 t) (eb1129 t)) (eb10613 t)),
    (Nat.Coprime.mul_left (eb60089 t) (eb58027 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb5 t) (eb7 t)) (eb1960867924711 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb19 t) (eb7300529 t)) (eb120230521 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb17 t) (eb40771 t)) (eb18960241 t)) (eb102793 t)),
    (Nat.Coprime.mul_left (eb10387538177 t) (eb1170408739 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb5 t) (eb7 t)) (eb751 t)) (eb1387597351233433 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb31 t) (eb101 t)) (eb457 t)) (eb14621 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb7 t) (eb29 t)) (eb4057 t)) (eb2057597 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb5 t) (eb79 t)) (eb173 t)) (eb1464302190649 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb5 t) (eb653 t)) (eb5209 t)) (eb476564169391 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb113 t) (eb233 t)) (eb331 t)) (eb225997088935537 t)),
    (Nat.Coprime.mul_left (eb16339 t) (eb1084881341532835681 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb25 t) (eb823 t)) (eb3142157 t)) (eb850417 t)) (eb967229 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb7 t) (eb2900813 t)) (eb23569680956005637 t))⟩
