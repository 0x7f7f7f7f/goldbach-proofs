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

private theorem eb439 (t : ℕ) : Nat.Coprime 439 (64^t + 2) :=
  ebCert 439 7 73 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb463882087 (t : ℕ) : Nat.Coprime 463882087 (64^t + 2) :=
  ebCert 463882087 25 25771227 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb10575766853693 (t : ℕ) : Nat.Coprime 10575766853693 (64^t + 2) :=
  ebCert 10575766853693 43 5287883426846 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb1144561273430837494885949696429 (t : ℕ) : Nat.Coprime 1144561273430837494885949696429 (64^t + 2) :=
  ebCert 1144561273430837494885949696429 97 81754376673631249634710692602 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb5 (t : ℕ) : Nat.Coprime 5 (64^t + 2) :=
  ebCert 5 2 2 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb31 (t : ℕ) : Nat.Coprime 31 (64^t + 2) :=
  ebCert 31 3 5 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb223 (t : ℕ) : Nat.Coprime 223 (64^t + 2) :=
  ebCert 223 6 37 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb1399 (t : ℕ) : Nat.Coprime 1399 (64^t + 2) :=
  ebCert 1399 8 233 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb4194666919 (t : ℕ) : Nat.Coprime 4194666919 (64^t + 2) :=
  ebCert 4194666919 28 233037051 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb4113531420378769 (t : ℕ) : Nat.Coprime 4113531420378769 (64^t + 2) :=
  ebCert 4113531420378769 45 28566190419297 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb1373 (t : ℕ) : Nat.Coprime 1373 (64^t + 2) :=
  ebCert 1373 10 686 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb20240057919559784473 (t : ℕ) : Nat.Coprime 20240057919559784473 (64^t + 2) :=
  ebCert 20240057919559784473 58 187407943699627634 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb116299474006080119380780339 (t : ℕ) : Nat.Coprime 116299474006080119380780339 (64^t + 2) :=
  ebCert 116299474006080119380780339 80 717897987691852588770249 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb19 (t : ℕ) : Nat.Coprime 19 (64^t + 2) :=
  ebCert 19 2 3 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb55089224529195846022474897 (t : ℕ) : Nat.Coprime 55089224529195846022474897 (64^t + 2) :=
  ebCert 55089224529195846022474897 78 163956025384511446495461 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb3140085798164163223281069127 (t : ℕ) : Nat.Coprime 3140085798164163223281069127 (64^t + 2) :=
  ebCert 3140085798164163223281069127 88 174449211009120179071170507 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb84782316550432407028588866403 (t : ℕ) : Nat.Coprime 84782316550432407028588866403 (64^t + 2) :=
  ebCert 84782316550432407028588866403 92 4710128697246244834921603689 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb6793 (t : ℕ) : Nat.Coprime 6793 (64^t + 2) :=
  ebCert 6793 9 283 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb112327520823478825740806683 (t : ℕ) : Nat.Coprime 112327520823478825740806683 (64^t + 2) :=
  ebCert 112327520823478825740806683 84 18721253470579804290134447 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem eb20602102921755074907947094535687 (t : ℕ) : Nat.Coprime 20602102921755074907947094535687 (64^t + 2) :=
  ebCert 20602102921755074907947094535687 102 3433683820292512484657849089281 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem Conjectures.ArxivProblems.EvenBandThreeAdicNeverCoprimeExt : (∀ t : ℕ, Nat.Coprime (3 ^ 51 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 63 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (3 ^ 69 + 2) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 51 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 54 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 56 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 57 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 60 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 62 + 1) (2 ^ (6 * t) + 2) ∧ Nat.Coprime (2 * 3 ^ 65 + 1) (2 ^ (6 * t) + 2)) := by
  intro t
  rw [pow_mul]
  exact ⟨(Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb439 t) (eb463882087 t)) (eb10575766853693 t)),
    (eb1144561273430837494885949696429 t),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb5 t) (eb31 t)) (eb223 t)) (eb1399 t)) (eb4194666919 t)) (eb4113531420378769 t)),
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (eb5 t) (eb31 t)) (eb1373 t)) (eb20240057919559784473 t)),
    (eb116299474006080119380780339 t),
    (Nat.Coprime.mul_left (eb19 t) (eb55089224529195846022474897 t)),
    (eb3140085798164163223281069127 t),
    (eb84782316550432407028588866403 t),
    (Nat.Coprime.mul_left (eb6793 t) (eb112327520823478825740806683 t)),
    (eb20602102921755074907947094535687 t)⟩
