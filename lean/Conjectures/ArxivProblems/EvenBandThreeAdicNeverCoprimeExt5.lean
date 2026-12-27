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

private theorem eb337 (t : ℕ) : Nat.Coprime 337 (64^t + 2) :=
  ebCert 337 3 7 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb72935803 (t : ℕ) : Nat.Coprime 72935803 (64^t + 2) :=
  ebCert 72935803 24 12155967 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb643994761 (t : ℕ) : Nat.Coprime 643994761 (64^t + 2) :=
  ebCert 643994761 25 26833115 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb1401562740326190020326156614646080113 (t : ℕ) : Nat.Coprime 1401562740326190020326156614646080113 (64^t + 2) :=
  ebCert 1401562740326190020326156614646080113 118 175195342540773752540769576830760014 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb5 (t : ℕ) : Nat.Coprime 5 (64^t + 2) :=
  ebCert 5 2 2 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb7 (t : ℕ) : Nat.Coprime 7 (64^t + 2) :=
  ebCert 7 1 1 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb937 (t : ℕ) : Nat.Coprime 937 (64^t + 2) :=
  ebCert 937 6 39 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb20021 (t : ℕ) : Nat.Coprime 20021 (64^t + 2) :=
  ebCert 20021 14 10010 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb87201817 (t : ℕ) : Nat.Coprime 87201817 (64^t + 2) :=
  ebCert 87201817 22 3633409 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb23049000890334686503 (t : ℕ) : Nat.Coprime 23049000890334686503 (64^t + 2) :=
  ebCert 23049000890334686503 61 1280500049463038139 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb330891644026528862916701 (t : ℕ) : Nat.Coprime 330891644026528862916701 (64^t + 2) :=
  ebCert 330891644026528862916701 78 165445822013264431458350 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb31 (t : ℕ) : Nat.Coprime 31 (64^t + 2) :=
  ebCert 31 3 5 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb6622541 (t : ℕ) : Nat.Coprime 6622541 (64^t + 2) :=
  ebCert 6622541 22 3311270 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb95961424157 (t : ℕ) : Nat.Coprime 95961424157 (64^t + 2) :=
  ebCert 95961424157 36 47980712078 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb359078018790765035100745778979956528360791 (t : ℕ) : Nat.Coprime 359078018790765035100745778979956528360791 (64^t + 2) :=
  ebCert 359078018790765035100745778979956528360791 134 19948778821709168616708098832219807131155 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb303064059623449 (t : ℕ) : Nat.Coprime 303064059623449 (64^t + 2) :=
  ebCert 303064059623449 45 25255338301954 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb3887076921201412884091461720654409661 (t : ℕ) : Nat.Coprime 3887076921201412884091461720654409661 (64^t + 2) :=
  ebCert 3887076921201412884091461720654409661 121 1943538460600706442045730860327204830 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb6413863 (t : ℕ) : Nat.Coprime 6413863 (64^t + 2) :=
  ebCert 6413863 21 1068977 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb23023886209 (t : ℕ) : Nat.Coprime 23023886209 (64^t + 2) :=
  ebCert 23023886209 31 1918657184 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb8364451160216465797039 (t : ℕ) : Nat.Coprime 8364451160216465797039 (64^t + 2) :=
  ebCert 8364451160216465797039 71 1394075193369410966173 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb57271175276760133450159 (t : ℕ) : Nat.Coprime 57271175276760133450159 (64^t + 2) :=
  ebCert 57271175276760133450159 74 9545195879460022241693 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem Conjectures.ArxivProblems.EvenBandThreeAdicNeverCoprimeExt5 : (∀ t : ℕ, Nat.Coprime (3 ^ 116 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 125 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 129 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 111 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 129 + 1) (2 ^ (6 * t) + 2)) := by
  intro t
  rw [pow_mul]
  exact ⟨(Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb337 t) (eb72935803 t)) (eb643994761 t)) (eb1401562740326190020326156614646080113 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb5 t) (eb7 t)) (eb937 t)) (eb20021 t)) (eb87201817 t)) (eb23049000890334686503 t)) (eb330891644026528862916701 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb5 t) (eb31 t)) (eb6622541 t)) (eb95961424157 t)) (eb359078018790765035100745778979956528360791 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb5 t) (eb31 t)) (eb303064059623449 t)) (eb3887076921201412884091461720654409661 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb6413863 t) (eb23023886209 t)) (eb8364451160216465797039 t)) (eb57271175276760133450159 t))⟩
