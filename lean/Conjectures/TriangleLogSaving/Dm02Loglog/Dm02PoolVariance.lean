import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Dilate

/-! 只保留模数池中每个模数实际拥有的余类。将方差碰撞判据用于膨胀前的整段样本。 -/

open Finset Real
namespace DM02
noncomputable section

abbrev PoolIndex (S : Finset ℕ) := Σ q : ↥S, Fin q.val

variable {S : Finset ℕ} {D N M k m q r : ℕ}

def poolEntry (S : Finset ℕ) (i : Fin k) (t : Fin m) (j : PoolIndex S) : ℕ :=
  if locate m i t % j.1.val = j.2.val then 1 else 0

theorem pool_index_size (S : Finset ℕ) : Fintype.card (PoolIndex S) = ∑ q ∈ S, q := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach S id

theorem pool_entry_bound (hu : S ⊆ Icc 1 D) (i : Fin k) (t : Fin m) :
    (∑ j, (poolEntry S i t j:ℝ)^2) ≤ D := by
  have h (q : ↥S) :
      (∑ j : Fin q.val, (poolEntry S i t ⟨q,j⟩:ℝ)^2) = 1 := by
    let j0 : Fin q.val := ⟨_,Nat.mod_lt (locate m i t) (mem_Icc.mp (hu q.property)).1⟩
    rw [sum_eq_single j0]
    · simp [poolEntry,j0]
    · intro j _ hj
      have he : locate m i t % q.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [poolEntry,he]
    · simp
  rw [Fintype.sum_sigma]
  simp only [h,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,Nat.cast_le]
  exact (card_le_card hu).trans (by simp)

theorem pool_entry_total (f : Fin k → Fin m) (j : PoolIndex S) :
    (∑ i, poolEntry S i (f i) j) = (fibre (sample f) j.1.val j.2.val).card := by
  have h : (fibre (sample f) j.1.val j.2.val).card =
      ∑ x ∈ sample f, if x % j.1.val = j.2.val then (1:ℕ) else 0 := by simp [fibre]
  rw [h,sample,sum_image]
  · rfl
  · exact fun _ _ _ _ he => (locate_inj he).1

theorem empty_fibre (A : Finset ℕ) (hq : 0 < q) (hr : q ≤ r) : fibre A q r = ∅ := by
  ext x
  have h : x % q ≠ r := (lt_of_lt_of_le (Nat.mod_lt _ hq) hr).ne
  simp [fibre,h]

theorem weighted_pool_collision (hd : 1 ≤ D) (hM : 0 < M) (hm : 0 < m)
    (hs : ∀ q ∈ Icc 1 D, reduceMod M q ∈ S) (hu : S ⊆ Icc 1 D)
    (hlog : (k:ℝ) + (↑(∑ q ∈ S, q):ℝ)*(log 12 + log D/2) < (k:ℝ)*log m)
    (hle : M*(m*k) ≤ N) :
    ∃ A B, Pair D N A B ∧ A.card = B.card ∧ A.card ≤ k := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hp : 0 < (D:ℝ) := by positivity
  have h : exp (Fintype.card (Fin k)) * (12*√(D:ℝ))^Fintype.card (PoolIndex S) <
      (Fintype.card (Fin m) : ℝ)^Fintype.card (Fin k) := by
    rw [Fintype.card_fin,Fintype.card_fin,pool_index_size]
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),log_mul (exp_pos _).ne'
      (by positivity),log_exp,log_pow,log_mul (by norm_num) (by positivity),
      log_sqrt hp.le,log_pow]
    exact hlog
  obtain ⟨f,g,hfg,he⟩ := exists_collision (poolEntry S (k:=k) (m:=m)) (D:=D)
    (by exact_mod_cast hd) (pool_entry_bound hu) h
  have ht : Same D (stretch M (sample f)) (stretch M (sample g)) := by
    apply stretch_same hM hs
    intro q hq r _
    by_cases hr : r < q
    · have hj := he ⟨⟨q,hq⟩,⟨r,hr⟩⟩
      rwa [pool_entry_total,pool_entry_total] at hj
    · have hq' : 0 < q := (mem_Icc.mp (hu hq)).1
      rw [empty_fibre _ hq' (le_of_not_gt hr),empty_fibre _ hq' (le_of_not_gt hr)]
  have hpair := cancel_common hd (stretch_subset (sample_interval f) hle)
    (stretch_subset (sample_interval g) hle) ((stretch_injective hM).ne (sample_inj.ne hfg)) ht
  exact ⟨_,_,hpair,hpair.2.2.2.2.2.card hd,
    (card_le_card sdiff_subset).trans (card_image_le.trans (sample_size f).le)⟩

end
end DM02
