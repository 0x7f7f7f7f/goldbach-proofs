import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base

open Finset
namespace Heads

private theorem reduce_step (a r j b d : ℕ) (hd : d ∣ 96) (hr : r ≡ b [MOD d]) :
    poly a r j ≡ a^4 + yy a b ^ 2 [MOD d] := by
  have h : step r j ≡ b [MOD d] := by
    have hz : 96 * (j + 1) ≡ 0 [MOD d] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)
    simpa only [step, add_zero] using hr.add hz
  exact ((h.mul ((h.mul_left 6).add_left a)).pow 2).add_left (a^4)

private theorem choose_residue (n a b : ℕ) (ha : a = 1 ∨ a = 2) :
    ∃ r ∈ range 96, (¬ n ≡ poly a r 0 [MOD 3]) ∧
      ∀ j, poly a r j ≡ a^4 + yy a b ^ 2 [MOD 32] := by
  let t := if n % 3 = 1 then 1 else 0
  have co : Nat.Coprime 32 3 := by decide
  let r := Nat.chineseRemainder co b t
  refine ⟨r.val, mem_range.mpr (Nat.chineseRemainder_lt_mul co b t (by decide) (by decide)),
    ?_, fun j => reduce_step a r.val j b 32 (by decide) r.property.1⟩
  intro e
  have h := e.trans (reduce_step a r.val 0 t 3 (by decide) r.property.2)
  unfold Nat.ModEq at h
  unfold t at h
  split at h <;> rcases ha with rfl|rfl <;> norm_num [yy] at h <;> omega

theorem residues (n : ℕ) (h : ¬16 ∣ n) :
    head n ∈ Icc 1 2 ∧ ∃ r ∈ range 96, ∃ v ∈ Icc 1 8, (∃ e : ℕ, v = 2^e) ∧
      (¬ n ≡ poly (head n) r 0 [MOD 3]) ∧
      ∀ j : ℕ, poly (head n) r j ≤ n →
        v ∣ n-poly (head n) r j ∧ ((n-poly (head n) r j)/v) % 4 = 1 := by
  have ha : head n = 1 ∨ head n = 2 := by unfold head; split <;> simp
  refine ⟨mem_Icc.mpr (by omega), ?_⟩
  have cases_n : (n % 4 = 1 ∧ head n = 2) ∨ (n % 4 = 2 ∧ head n = 1) ∨
      (n % 8 = 3 ∧ head n = 1) ∨ (n % 8 = 7 ∧ head n = 1) ∨
      (n % 8 = 4 ∧ head n = 1) ∨ (n % 32 = 8 ∧ head n = 2) ∨
      (n % 32 = 24 ∧ head n = 2) := by
    unfold head
    split <;> omega
  have build (b v e : ℕ) (hv : v ∈ Icc 1 8) (he : v = 2^e)
      (ht : ∀ m : ℕ, m ≡ (head n)^4 + yy (head n) b ^ 2 [MOD 32] → m ≤ n →
        v ∣ n-m ∧ ((n-m)/v) % 4 = 1) :
      ∃ r ∈ range 96, ∃ w ∈ Icc 1 8, (∃ i : ℕ, w = 2^i) ∧
        (¬ n ≡ poly (head n) r 0 [MOD 3]) ∧
        ∀ j : ℕ, poly (head n) r j ≤ n →
          w ∣ n-poly (head n) r j ∧ ((n-poly (head n) r j)/w) % 4 = 1 := by
    obtain ⟨r,hr,hn,hj⟩ := choose_residue n (head n) b ha
    exact ⟨r,hr,v,hv,⟨e,he⟩,hn,fun j => ht _ (hj j)⟩
  rcases cases_n with ⟨hn,hb⟩|⟨hn,hb⟩|⟨hn,hb⟩|⟨hn,hb⟩|⟨hn,hb⟩|⟨hn,hb⟩|⟨hn,hb⟩
  · apply build 0 1 0 (by decide) rfl
    rw [hb]; intro m hm hle; norm_num [Nat.ModEq, yy] at hm; omega
  · apply build 0 1 0 (by decide) rfl
    rw [hb]; intro m hm hle; norm_num [Nat.ModEq, yy] at hm; omega
  · apply build 0 2 1 (by decide) rfl
    rw [hb]; intro m hm hle; norm_num [Nat.ModEq, yy] at hm; omega
  · apply build 1 1 0 (by decide) rfl
    rw [hb]; intro m hm hle; norm_num [Nat.ModEq, yy] at hm; omega
  · apply build 1 2 1 (by decide) rfl
    rw [hb]; intro m hm hle; norm_num [Nat.ModEq, yy] at hm; omega
  · apply build 2 8 3 (by decide) rfl
    rw [hb]; intro m hm hle; norm_num [Nat.ModEq, yy] at hm; omega
  · apply build 0 8 3 (by decide) rfl
    rw [hb]; intro m hm hle; norm_num [Nat.ModEq, yy] at hm; omega

end Heads
