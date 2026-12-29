import Conjectures.Collatz.InverseUniformGrowth.G060
import Conjectures.Collatz.InverseUniformGrowth.G093
section
 



noncomputable section

namespace Ternary.IntegerTree

open Finset Filter

theorem cast_iterate (k x : ℕ) : T^[k] (↑x : ℤ) = (Shortcut.T^[k] x : ℤ) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h : T (↑x : ℤ) = (Shortcut.T x : ℤ) := by
      unfold T Shortcut.T
      split <;> split <;> omega
    rw [Function.iterate_succ_apply,h,ih,Function.iterate_succ_apply]

theorem nonneg_source {x : ℤ} {k : ℕ} (h : 0 ≤ T^[k] x) : 0 ≤ x := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    have he := ih h
    unfold T at he
    split at he <;> omega

theorem cast_count (k t : ℕ) :
    (Shortcut.pre k t).card = (pre k (↑t : ℤ)).card ∧
    (Shortcut.pruned k t).card = (pruned k (↑t : ℤ)).card := by
  constructor
  · refine card_bij (fun x _ => (↑x : ℤ)) ?_ (fun _ _ _ _ h => Int.natCast_inj.mp h) ?_
    · intro x hx
      rw [mem_pre,cast_iterate,Shortcut.mem_pre.mp hx]
    · intro x hx
      have he := mem_pre.mp hx
      have hn : 0 ≤ x := nonneg_source (k := k) (by rw [he]; omega)
      refine ⟨x.toNat,Shortcut.mem_pre.mpr (Int.natCast_inj.mp ?_),Int.toNat_of_nonneg hn⟩
      rw [← cast_iterate, Int.toNat_of_nonneg hn,he]
  · refine card_bij (fun x _ => (↑x : ℤ)) ?_ (fun _ _ _ _ h => Int.natCast_inj.mp h) ?_
    · intro x hx
      obtain ⟨he,hu⟩ := mem_filter.mp hx
      rw [mem_pruned,cast_iterate,Shortcut.mem_pre.mp he]
      exact ⟨rfl,by omega⟩
    · intro x hx
      obtain ⟨he,hu⟩ := mem_pruned.mp hx
      have hn : 0 ≤ x := nonneg_source (k := k) (by rw [he]; omega)
      refine ⟨x.toNat,mem_filter.mpr ⟨Shortcut.mem_pre.mpr (Int.natCast_inj.mp ?_),
        by omega⟩,Int.toNat_of_nonneg hn⟩
      rw [← cast_iterate,Int.toNat_of_nonneg hn,he]

theorem representative (k : ℕ) (t : ℤ) :
    ∃ n : ℕ, n < 3^(k+1) ∧ ((3:ℕ) ∣ n ↔ (3:ℤ) ∣ t) ∧
      (Shortcut.pre k n).card = (pre k t).card ∧
      (Shortcut.pruned k n).card = (pruned k t).card := by
  let M := (3:ℤ)^(k+1)
  have hp : 0 < M := by unfold M; positivity
  let n := (t % M).toNat
  have he : (↑n : ℤ) = t % M := Int.toNat_of_nonneg (Int.emod_nonneg t hp.ne')
  have ht : (↑n : ℤ) + M * (t/M) = t := by rw [he,Int.emod_add_mul_ediv]
  have hd : (3:ℤ) ∣ M := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hn : (↑n : ℤ) < (3:ℤ)^(k+1) := he.trans_lt (Int.emod_lt_of_pos t hp)
  have hu : (3 : ℤ) ∣ (n : ℤ) ↔ (3 : ℤ) ∣ t :=
    (Int.dvd_add_left (dvd_mul_of_dvd_left hd (t/M))).symm.trans (by rw [ht])
  obtain ⟨ha,hb⟩ := periodic k (↑n : ℤ) (t/M)
  change (↑n : ℤ) + 3^(k+1) * (t/M) = t at ht
  rw [ht] at ha hb
  exact ⟨n,by exact_mod_cast hn,by omega,(cast_count k n).1.trans ha,
    (cast_count k n).2.trans hb⟩

theorem uniform_lower (b : ℝ) (hb : 0 < b) (h : b < 4/3) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℤ, ¬3 ∣ t → b^k ≤ ((pruned k t).card : ℝ) := by
  filter_upwards [Shortcut.uniform_pruned_lower b hb h] with k hk
  intro t ht
  obtain ⟨n,_,hu,_,he⟩ := representative k t
  rw [← he]
  exact hk _ (mt hu.mp ht)

theorem pruned_le (k : ℕ) (t : ℤ) : (pruned k t).card ≤ (pre k t).card :=
  card_le_card (filter_subset _ _)

end Ternary.IntegerTree
end
end

section
 



noncomputable section

namespace Ternary.IntegerTree

open Finset Filter
open scoped Topology

 
def sizes (k : ℕ) : Set ℕ := {n | ∃ t : ℤ, ¬3 ∣ t ∧ (pruned k t).card = n}

private def roots (k : ℕ) : Finset ℕ :=
  (range (3^(k+1))).filter fun t => ¬3 ∣ t

private theorem roots_nonempty (k : ℕ) : (roots k).Nonempty :=
  ⟨1,mem_filter.mpr ⟨mem_range.mpr (one_lt_pow₀ (by decide : 1 < (3:ℕ))
    (Nat.succ_ne_zero k)),by decide⟩⟩

private theorem sizes_eq (k : ℕ) (n : ℕ) :
    n ∈ sizes k ↔ ∃ t ∈ roots k, (Shortcut.pruned k t).card = n := by
  constructor
  · rintro ⟨t,hu,rfl⟩
    obtain ⟨a,ha,he,_,hh⟩ := representative k t
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,mt he.mp hu⟩,hh⟩
  · rintro ⟨t,ht,rfl⟩
    have hu := (mem_filter.mp ht).2
    exact ⟨t,by omega,(cast_count k t).2.symm⟩

theorem attained (k : ℕ) :
    (∃ n, IsLeast (sizes k) n) ∧ (∃ n, IsGreatest (sizes k) n) := by
  let f := fun t => (Shortcut.pruned k t).card
  obtain ⟨u,hu,hmin⟩ := exists_min_image (roots k) f (roots_nonempty k)
  obtain ⟨v,hv,hmax⟩ := exists_max_image (roots k) f (roots_nonempty k)
  constructor
  · refine ⟨f u,(sizes_eq _ _).mpr ⟨u,hu,rfl⟩,?_⟩
    intro m hm
    obtain ⟨a,ha,rfl⟩ := (sizes_eq _ _).mp hm
    exact hmin a ha
  · refine ⟨f v,(sizes_eq _ _).mpr ⟨v,hv,rfl⟩,?_⟩
    intro m hm
    obtain ⟨a,ha,rfl⟩ := (sizes_eq _ _).mp hm
    exact hmax a ha

def Nminus (k : ℕ) : ℕ := (attained k).1.choose

def Nplus (k : ℕ) : ℕ := (attained k).2.choose

theorem least (k : ℕ) : IsLeast (sizes k) (Nminus k) := (attained k).1.choose_spec

theorem greatest (k : ℕ) : IsGreatest (sizes k) (Nplus k) := (attained k).2.choose_spec

 
theorem root_limit {f : ℕ → ℕ}
    (lo : ∀ b : ℝ, 0 < b → b < 4/3 → ∀ᶠ k : ℕ in atTop, b^k ≤ (f k : ℝ))
    (hi : ∀ b : ℝ, 4/3 < b → ∀ᶠ k : ℕ in atTop, (f k : ℝ) ≤ b^k) :
    Tendsto (fun k : ℕ => (f k : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 (4/3 : ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha (show (0:ℝ) < 4/3 by norm_num))
    obtain ⟨hab,hb⟩ := max_lt_iff.mp hb
    filter_upwards [lo b hb hb',eventually_gt_atTop 0] with k hk h0
    have h := Real.rpow_le_rpow (pow_nonneg hb.le k) hk
      (inv_nonneg.mpr (Nat.cast_nonneg k : 0 ≤ (k:ℝ)))
    rw [Real.pow_rpow_inv_natCast hb.le h0.ne'] at h
    exact hab.trans_le h
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    have hp : 0 < b := by linarith
    filter_upwards [hi b hb,eventually_gt_atTop 0] with k hk h0
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hk
      (inv_nonneg.mpr (Nat.cast_nonneg k : 0 ≤ (k:ℝ)))
    rw [Real.pow_rpow_inv_natCast hp.le h0.ne'] at h
    exact h.trans_lt hb'

 
def Upper : Prop := ∀ b : ℝ, 4/3 < b → ∀ᶠ k : ℕ in atTop,
  ∀ t : ℕ, (Shortcut.pre k t).card ≤ b^k

theorem Upper.signed (H : Upper) (b : ℝ) (hb : 4/3 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℤ, (pre k t).card ≤ b^k := by
  filter_upwards [H b hb] with k hk
  intro t
  obtain ⟨a,_,_,he,_⟩ := representative k t
  rw [← he]
  exact hk a

theorem Upper.squeeze (H : Upper) (f : ℕ → ℕ)
    (hlo : ∀ k, Nminus k ≤ f k)
    (hhi : ∀ k, ∃ t : ℤ, f k ≤ (pre k t).card) :
    Tendsto (fun k : ℕ => (f k : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 (4/3 : ℝ)) := by
  apply root_limit
  · intro b hb hb'
    filter_upwards [uniform_lower b hb hb'] with k hk
    obtain ⟨t,ht,he⟩ := (least k).1
    exact (hk t ht).trans (Nat.cast_le.mpr (he.trans_le (hlo k)))
  · intro b hb
    filter_upwards [H.signed b hb] with k hk
    obtain ⟨t,ht⟩ := hhi k
    exact (Nat.cast_le.mpr ht).trans (hk t)

end Ternary.IntegerTree
end
end
