import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

section
open Finset ArithmeticFunction

namespace RoughParity.Exact

theorem exposed {d t j : ℕ} (ht : t.Prime) :
    j ∣ d*t ↔ j ∣ d ∨ ∃ a, a ∣ d ∧ j = a*t := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp h
    rcases (Nat.dvd_prime ht).mp hb with rfl|rfl
    · exact Or.inl (by simpa only [mul_one] using ha)
    · exact Or.inr ⟨a,ha,rfl⟩
  · rintro (h|⟨a,ha,rfl⟩)
    · exact dvd_mul_of_dvd_left h _
    · exact Nat.mul_dvd_mul_right ha _

theorem pair_iff {d u v : ℕ} (hu : u.Prime) (hv : v.Prime) :
    d ∣ u*v ↔ d = 1 ∨ d = u ∨ d = v ∨ d = u*v := by
  rw [exposed hv,Nat.dvd_prime hu]
  simp only [Nat.dvd_prime hu, or_and_right, exists_or, exists_eq_left, one_mul]
  tauto

theorem triple_iff {d u v w : ℕ} (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (h : d < u*v) (k : d < u*w) (l : d < v*w) :
    d ∣ u*v*w ↔ d = 1 ∨ d = u ∨ d = v ∨ d = w := by
  have z : d < u*v*w := lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ hw.pos)
  rw [exposed hw]
  simp only [pair_iff hu hv, or_and_right, exists_or, exists_eq_left,one_mul]
  omega

def divCol (d q : ℕ) : ℤ := if d ∣ q then 1 else 0
def diff (d : ℕ) : ℤ :=
  divCol d 94963 + divCol d 56641 - divCol d 112229 - divCol d 57563

theorem first_difference : diff 979 = 1 := by decide +kernel

theorem equal_until {d : ℕ} (hu : d < 979) : diff d = 0 := by
  have a : d ∣ 94963 ↔ d = 1 ∨ d = 11 ∨ d = 89 ∨ d = 97 :=
    triple_iff (d := d) (u := 11) (v := 89) (w := 97) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have b : d ∣ 112229 ↔ d = 1 ∨ d = 13 ∨ d = 89 ∨ d = 97 :=
    triple_iff (d := d) (u := 13) (v := 89) (w := 97) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have c : d ∣ 56641 ↔ d = 1 ∨ d = 13 := by
    change d ∣ 13*4357 ↔ _
    rw [pair_iff (u := 13) (v := 4357) (by norm_num) (by norm_num)]
    omega
  have f : d ∣ 57563 ↔ d = 1 ∨ d = 11 := by
    change d ∣ 11*5233 ↔ _
    rw [pair_iff (u := 11) (v := 5233) (by norm_num) (by norm_num)]
    omega
  simp only [diff,divCol,a,b,c,f]
  split_ifs <;> omega

theorem positions :
    Nat.Prime 57163 ∧ Nat.Prime 111829 ∧ ¬Nat.Prime 74429 ∧ ¬Nat.Prime 112751 ∧
    Nat.minFac 74429 = 263 ∧ Nat.minFac 112751 = 137 ∧
    169392^2 < (263 : ℕ)^5 ∧ 169392^2 < (137 : ℕ)^5 ∧
    Nat.minFac 112229 = 13 ∧ Nat.minFac 56641 = 13 ∧
    Nat.minFac 94963 = 11 ∧ Nat.minFac 57563 = 11 ∧
    169392 < (13 : ℕ)^5 ∧ (11 : ℕ)^5 ≤ 169392 := by norm_num

theorem central :
    [57163,111829,74429,112751].all
      (fun m => decide (169392 < 3*m ∧ 3*m < 2*169392)) = true ∧
    [57163,111829,74429,112751].map (fun m => 169392-m) =
      [112229,57563,94963,56641] := by decide +kernel

theorem signed_rows : liouville 112229 = -1 ∧ liouville 56641 = 1 := by
  have h₁ := (Nat.primeFactorsList_unique (n := 112229) (l := [13,89,97])
    (by decide +kernel) (by simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const];norm_num)).length_eq
  have h₂ := (Nat.primeFactorsList_unique (n := 56641) (l := [13,4357])
    (by decide +kernel) (by simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const];norm_num)).length_eq
  rw [liouville_apply (by decide : 112229 ≠ 0),liouville_apply (by decide : 56641 ≠ 0),
    cardFactors_apply,cardFactors_apply,← h₁,← h₂]
  decide +kernel

theorem pure_positions :
    Nat.Prime 56167 ∧ Nat.Prime 112153 ∧ Nat.Prime 73433 ∧ Nat.Prime 110923 ∧
    Nat.minFac 112229 = 13 ∧ Nat.minFac 57473 = 13 ∧
    Nat.minFac 94963 = 11 ∧ Nat.minFac 56243 = 11 ∧
    168396 < (13 : ℕ)^5 ∧ (11 : ℕ)^5 ≤ 168396 := by norm_num

theorem pure_central :
    [56167,112153,73433,110923].all
      (fun m => decide (168396 < 3*m ∧ 3*m < 2*168396)) = true ∧
    [56167,112153,73433,110923].map (fun m => 168396-m) =
      [112229,56243,94963,57473] := by decide +kernel

theorem pure_sign : liouville 57473 = 1 := by
  have h := (Nat.primeFactorsList_unique (n := 57473) (l := [13,4421])
    (by decide +kernel) (by simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const];norm_num)).length_eq
  rw [liouville_apply (by decide : 57473 ≠ 0),cardFactors_apply,← h]
  decide +kernel

def pureDiff (d : ℕ) : ℤ :=
  divCol d 94963 + divCol d 57473 - divCol d 112229 - divCol d 56243

theorem pure_pair (d : ℕ) (h : d < 979) : pureDiff d = 0 := by
  have c : d ∣ 57473 ↔ d ∣ 56641 := by
    change d ∣ 13*4421 ↔ d ∣ 13*4357
    rw [pair_iff (u := 13) (v := 4421) (by norm_num) (by norm_num),
        pair_iff (u := 13) (v := 4357) (by norm_num) (by norm_num)]
    omega
  have f : d ∣ 56243 ↔ d ∣ 57563 := by
    change d ∣ 11*5113 ↔ d ∣ 11*5233
    rw [pair_iff (u := 11) (v := 5113) (by norm_num) (by norm_num),
        pair_iff (u := 11) (v := 5233) (by norm_num) (by norm_num)]
    omega
  simpa only [pureDiff,diff,divCol,c,f] using equal_until h

theorem pure_first : pureDiff 979 = 1 := by decide +kernel

end RoughParity.Exact
end

theorem Conjectures.Goldbach.PrimeWindowDivisorCollision :
  (by
  classical
  exact let N : ℕ := 168396
    let inside := fun p : ℕ => p.Prime ∧ N < 3*p ∧ 3*p < 2*N
    let survive := fun p : ℕ => N < (N-p).minFac^5
    let col := fun d p : ℕ => if d ∣ N-p then (1:ℤ) else 0
    ∃ a b c e : ℕ, [a,b,c,e].Nodup ∧ inside a ∧ inside b ∧ inside c ∧ inside e ∧
      survive a ∧ ¬survive b ∧ ¬survive c ∧ survive e ∧
      ArithmeticFunction.liouville (N-a) = -1 ∧ ArithmeticFunction.liouville (N-e) = 1 ∧
      (∀ d : ℕ, d < 979 → col d c + col d e - col d a - col d b = 0) ∧
      col 979 c + col 979 e - col 979 a - col 979 b = 1) := by
  dsimp only
  obtain ⟨ha,hb,hc,he,f,g,i,j,u,v⟩ := RoughParity.Exact.pure_positions
  refine ⟨56167,112153,73433,110923,by decide,⟨ha,by decide,by decide⟩,
    ⟨hb,by decide,by decide⟩,⟨hc,by decide,by decide⟩,⟨he,by decide,by decide⟩,
    ?_,?_,?_,?_,RoughParity.Exact.signed_rows.1,RoughParity.Exact.pure_sign,
    RoughParity.Exact.pure_pair,RoughParity.Exact.pure_first⟩
  · change 168396 < Nat.minFac 112229 ^ 5
    rwa [f]
  · change ¬168396 < Nat.minFac 56243 ^ 5
    rw [j]
    exact not_lt.mpr v
  · change ¬168396 < Nat.minFac 94963 ^ 5
    rw [i]
    exact not_lt.mpr v
  · change 168396 < Nat.minFac 57473 ^ 5
    rwa [g]
