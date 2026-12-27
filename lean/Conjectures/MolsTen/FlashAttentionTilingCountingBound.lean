import Mathlib

theorem Conjectures.MolsTen.FlashAttentionTilingCountingBound : ∀ (q kv bq bkv d blocks flops : ℕ), 0 < kv → 0 < bq → 0 < bkv → bq ≤ q → bkv ≤ kv → blocks = q * kv → flops = blocks * bq * bkv * d → q ≤ blocks ∧ bq * bkv ≤ blocks ∧ flops = q * kv * bq * bkv * d ∧ blocks * d ≤ flops := by
  intro q kv bq bkv d blocks flops hkv hbq0 hbkv0 hbq hbkv hblocks hflops
  refine ⟨?_, ?_, by rw [hflops, hblocks], ?_⟩
  · rw [hblocks]; exact Nat.le_mul_of_pos_right q hkv
  · rw [hblocks]; exact Nat.mul_le_mul hbq hbkv
  · have hbb : 1 ≤ bq * bkv := Nat.mul_pos hbq0 hbkv0
    calc blocks * d = (blocks * d) * 1 := by ring
      _ ≤ (blocks * d) * (bq * bkv) := Nat.mul_le_mul_left _ hbb
      _ = flops := by rw [hflops]; ring
