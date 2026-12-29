import Mathlib

namespace Aux49
theorem near49 {K : Type} [NormedField K] (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) (s : Set Kˣ) (hs : ∀ a ∈ s, ‖(a:K) - 1‖ ≤ t) :
    ∀ a ∈ Subgroup.closure s, ‖(a:K)-1‖ ≤ t := by
  have hn (x : K) (h : ‖x-1‖ ≤ t) : ‖x‖ = 1 := by
    have h1 := hu (x-1) 1
    rw [sub_add_cancel,norm_one] at h1
    have h2 := hu (x-1) (-x)
    rw [show x - 1 + -x = -1 by ring,norm_neg,norm_one,norm_neg] at h2
    exact le_antisymm (h1.trans (max_le (h.trans ht'.le) le_rfl))
      ((le_max_iff.mp h2).resolve_left (not_le.mpr (lt_of_le_of_lt h ht')))
  let U : Subgroup Kˣ := {
    carrier := {a | ‖(a:K)-1‖ ≤ t}
    one_mem' := by simp [ht.le]
    mul_mem' := by
      intro a b ha hb
      change ‖(a : K) - 1‖ ≤ t at ha
      change ‖(b : K) - 1‖ ≤ t at hb
      change ‖(a : K)*(b : K) - 1‖ ≤ t
      rw [show (a : K)*(b : K)-1 = (a : K)*((b : K)-1)+((a : K)-1) by ring]
      exact (hu _ _).trans (max_le (by rwa [norm_mul, hn _ ha, one_mul]) ha)
    inv_mem' := by
      intro a ha
      change ‖(a : K)-1‖ ≤ t at ha
      change ‖(a⁻¹ : Kˣ).val - 1‖ ≤ t
      have he : (a : K) * ((a⁻¹ : Kˣ).val - 1) = -((a : K)-1) := by
        rw [mul_sub,Units.mul_inv,mul_one,neg_sub]
      have hn' := congrArg (fun z : K => ‖z‖) he
      simp only [norm_mul,hn _ ha,one_mul,norm_neg] at hn'
      rwa [hn'] }
  exact fun _ ha => Subgroup.mem_closure.mp ha U (fun _ => hs _)
end Aux49


namespace Aux49

theorem tors49 {K : Type} [NormedField K] [CharZero K] (p : ℕ) [Fact p.Prime]
    (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (hp : ‖(p:K)‖ < 1)
    (hr : ∀ r : ℕ, ¬p ∣ r → ‖(r : K)‖ = 1) (a : Kˣ)
    (ha : ‖(a:K)-1‖ ≤ ‖(p:K)‖^2) (r : ℕ) (hpos : 0<r) (h : a^r=1) : a=1 := by
  have hprime : p.Prime := Fact.out
  have hpn : 0 < ‖(p:K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hprime.ne_zero)
  have hs : ‖(p:K)‖ ^ 2 < ‖(p:K)‖ := by nlinarith
  have hpow (x : K) (hx : ‖x - 1‖ ≤ ‖(p:K)‖^2) (n : ℕ) :
      ‖x ^ n - 1‖ ≤ ‖(p:K)‖^2 := by
    have hx1 : ‖x‖ ≤ 1 := by
      have ht := hu (x - 1) 1
      rw [sub_add_cancel, norm_one] at ht
      exact ht.trans (max_le (hx.trans (hs.trans hp).le) le_rfl)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, show x ^ n * x - 1 = (x ^ n - 1) * x + (x - 1) by ring]
      apply (hu _ _).trans
      apply max_le _ hx
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hx1).trans ih
  have hbase (x : K) (hx : ‖x - 1‖ ≤ ‖(p:K)‖^2) (n : ℕ)
      (hn : ‖(p:K)‖^2 < ‖(n:K)‖) (he : x^n = 1) : x = 1 := by
    have ht (l : ℕ) : ‖(∑ i ∈ Finset.range l, x^i) - (l:K)‖ ≤ ‖(p:K)‖^2 := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
        exact (hu _ _).trans (max_le ih (hpow x hx l))
    have hsum := geom_sum_mul x n
    rw [he, sub_self] at hsum
    rcases mul_eq_zero.mp hsum with hz | hz
    · have ht' := ht n
      rw [hz, zero_sub, norm_neg] at ht'
      exact (hn.not_ge ht').elim
    exact sub_eq_zero.mp hz
  apply Units.ext
  change (a : K) = 1
  have he : (a : K) ^ r = 1 := by simpa using congrArg (fun u : Kˣ => (u : K)) h
  clear h
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hd : p ∣ r
    · obtain ⟨k, rfl⟩ := hd
      have hk : 0 < k := Nat.pos_of_mul_pos_left hpos
      have hlt : k < p * k := by simpa using Nat.mul_lt_mul_of_pos_right hprime.one_lt hk
      rw [mul_comm, pow_mul] at he
      exact ih k hlt hk (hbase _ (hpow _ ha k) p hs he)
    · exact hbase _ ha r (by rw [hr r hd]; exact hs.trans hp) he

end Aux49

namespace Aux49

theorem eigen49 {K : Type} [NormedField K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K)
    (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (t : ℝ) (ht : 0 < t)
    (hm : ∀ i j, ‖M i j - (1 : Matrix (Fin n) (Fin n) K) i j‖ < t)
    (a : Kˣ) (w : Fin n → K) (hw : w ≠ 0)
    (he : ∀ i, (∑ j, M i j * w j) = (a : K)*w i) :
    ‖(a:K)-1‖ ≤ t := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hw
  change w k ≠ 0 at hk
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖)
    ⟨k,Finset.mem_univ k⟩
  have hpos : 0 < ‖w i‖ := (norm_pos_iff.mpr hk).trans_le (hi k (Finset.mem_univ k))
  let f := fun j => (M i j - (1 : Matrix (Fin n) (Fin n) K) i j) * w j
  have hf (s : Finset (Fin n)) : ‖∑ j ∈ s, f j‖ ≤ t * ‖w i‖ := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,norm_zero]
      exact (mul_pos ht hpos).le
    | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs]
      refine (hu _ _).trans (max_le ?_ ih)
      dsimp only [f]
      rw [norm_mul]
      exact mul_le_mul (hm i j).le (hi j (Finset.mem_univ j)) (norm_nonneg _) ht.le
  have hid : ∑ j, f j = ((a : K) - 1) * w i := by
    simp only [f,sub_mul,Finset.sum_sub_distrib,he]
    simp [Matrix.one_apply]
  have hb := hf Finset.univ
  rw [hid,norm_mul] at hb
  exact le_of_mul_le_mul_right hb hpos

end Aux49


namespace Aux49

theorem smallSum49 {K : Type} [NormedField K] {ι : Type}
    (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {t : ℝ} (ht : 0 < t) (s : Finset ι) (f : ι → K) (hf : ∀ i, ‖f i‖ < t) :
    ‖∑ i ∈ s, f i‖ < t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu _ _).trans_lt (max_lt (hf i) ih)

theorem conj49 {K : Type} [NormedField K] {Γ : Type} [Group Γ] {n : ℕ}
    (ρ : Γ →* Matrix (Fin n) (Fin n) K)
    (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hρ : ∀ g i j, ‖ρ g i j‖ ≤ 1) (t : ℝ) (ht : 0 < t) (g x : Γ)
    (hx : ∀ i j, ‖ρ x i j - (1 : Matrix (Fin n) (Fin n) K) i j‖ < t) :
    ∀ i j, ‖ρ (g*x*g⁻¹) i j - (1 : Matrix (Fin n) (Fin n) K) i j‖ < t := by
  have hid : ρ (g * x * g⁻¹) - 1 = ρ g * (ρ x - 1) * ρ (g⁻¹) := by
    rw [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  intro i j
  rw [← Matrix.sub_apply, hid, Matrix.mul_apply]
  apply smallSum49 hu ht
  intro a
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hρ _ _ _)).trans_lt ?_
  rw [Matrix.mul_apply]
  apply smallSum49 hu ht
  intro b
  rw [norm_mul, Matrix.sub_apply]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hρ _ _ _)).trans_lt (hx b a)

end Aux49


theorem Conjectures.LanglandsBridges.SplitAuxiliaryPlacesAndTorsionFreeEigenvalues : (by
  classical
  exact
    ∀ (K : Type) [NormedField K] [CharZero K] (p : ℕ) [Fact p.Prime]
      (Γ Δ : Type) [Group Γ] [TopologicalSpace Γ] [Group Δ]
      (X : Type) (q n : ℕ) (deg : X → ℕ) (fr : X → Γ)
      (pin : Γ →* Δ) (ρ : Γ →* Matrix (Fin n) (Fin n) K),
      2 ≤ q →
      (∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) →
      ‖(p : K)‖ < 1 →
      (∀ r : ℕ, (¬ p ∣ r → ‖(r : K)‖ = 1)) →
      IsOpen {g : Γ | pin g = 1} →
      (∀ i j, Continuous (fun g : Γ => ρ g i j)) →
      (∀ g i j, ‖ρ g i j‖ ≤ 1) →
      (∀ U : Set Γ, (IsOpen U → 1 ∈ U →
        (∀ g x : Γ, (x ∈ U → g * x * g⁻¹ ∈ U)) →
        ∀ b : ℕ, ∃ v : X, b < deg v ∧ fr v ∈ U)) →
      let I : Matrix (Fin n) (Fin n) K := 1
      let ev := fun g : Γ => {a : Kˣ | ∃ w : Fin n → K,
        w ≠ 0 ∧ ∀ i : Fin n, (∑ j : Fin n, ρ g i j * w j) = (a : K) * w i}
      ∀ b : ℕ, ∃ v : X, b < deg v ∧ 5 < q ^ deg v ∧ pin (fr v) = 1 ∧
        (∀ i j, ‖ρ (fr v) i j - I i j‖ ≤ ‖(p : K)‖ ^ 2) ∧
        (∀ a : Kˣ, (a ∈ Subgroup.closure (ev (fr v)) →
          ‖(a : K) - 1‖ ≤ ‖(p : K)‖ ^ 2 ∧
          ∀ r : ℕ, (0 < r → a ^ r = 1 → a = 1)))) := by
  intro K _ _ p hp Γ Δ _ _ _ X q n deg fr pin ρ hq hu hsmall hval hopen hcont hnorm hchev I ev b
  let t := ‖(p : K)‖ ^ 2
  have hpn : p ≠ 0 := hp.out.ne_zero
  have hn : (p:K) ≠ 0 := by exact_mod_cast hpn
  have ht : 0 < t := pow_pos (norm_pos_iff.mpr hn) _
  have ht' : t < 1 := pow_lt_one₀ (norm_nonneg _) hsmall (by decide)
  let U : Set Γ := {x | pin x = 1} ∩
    {x | ∀ i j, ‖ρ x i j - I i j‖ < t}
  have hU : IsOpen U := by
    refine hopen.inter ?_
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((hcont i j).sub continuous_const).norm continuous_const
  have ho : (1 : Γ) ∈ U := by
    refine ⟨map_one pin, fun i j => ?_⟩
    simp [I, ht]
  have hc : ∀ g x : Γ, x ∈ U → g * x * g⁻¹ ∈ U := by
    intro g x hx
    exact ⟨by change pin (g*x*g⁻¹) = 1; rw [map_mul,map_mul,show pin x = 1 from hx.1,map_inv,mul_one,mul_inv_cancel],
      Aux49.conj49 ρ hu hnorm t ht g x hx.2⟩
  obtain ⟨v,hv,hfr⟩ := hchev U hU ho hc (max b 5)
  obtain ⟨hb,h5⟩ := max_lt_iff.mp hv
  refine ⟨v,hb,h5.trans (Nat.lt_pow_self hq),hfr.1,fun i j => (hfr.2 i j).le,?_⟩
  have hs : ∀ a ∈ ev (fr v), ‖(a:K) - 1‖ ≤ t := by
    rintro a ⟨w,hw,he⟩
    exact Aux49.eigen49 (ρ (fr v)) hu t ht hfr.2 a w hw he
  intro a ha
  have hh := Aux49.near49 hu t ht ht' _ hs a ha
  exact ⟨hh,Aux49.tors49 p hu hsmall hval a hh⟩
