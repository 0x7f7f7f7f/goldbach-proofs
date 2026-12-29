import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothStationaryMixingOrder.KernelL1
import Conjectures.EdgePublic.TothStationaryMixingOrder.PermCycles
import Conjectures.EdgePublic.TothStationaryMixingOrder.StickCoupling
import Conjectures.EdgePublic.TothStationaryMixingOrder.SemigroupAndLower
import Conjectures.EdgePublic.TothStationaryMixingOrder.RewiringMartingale
import Conjectures.EdgePublic.TothStationaryMixingOrder.BigCircleGeom

open scoped BigOperators
open Filter RefreshPath

noncomputable section

namespace TothMixing

/-! ### Exact combinatorial inequalities: rearrangement, rank shift, `E[U²]`, and tail moments -/

lemma rearrangement_mul_le : ∀ (k : ℕ) (a b : Fin k → ℝ), Monotone a → Monotone b → ∀ σ : G k,
    ∑ i : Fin k, a i * b (σ i) ≤ ∑ i : Fin k, a i * b i := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; simp
  | succ k ih =>
    intro a b ha hb σ
    let l : Fin (k + 1) := Fin.last k
    let m : Fin (k + 1) := σ⁻¹ l
    let σ' : G (k + 1) := σ * Equiv.swap m l
    have hσ'l : σ' l = l := by simp [σ', m, Equiv.Perm.mul_apply]
    have hstep : ∑ i : Fin (k + 1), a i * b (σ i) ≤ ∑ i : Fin (k + 1), a i * b (σ' i) := by
      by_cases hml : m = l
      · have : σ' = σ := by dsimp only [σ']; rw [hml, Equiv.swap_self]; exact mul_one σ
        rw [this]
      · have hdiff : ∑ i : Fin (k + 1), a i * b (σ' i) - ∑ i : Fin (k + 1), a i * b (σ i) =
            (a l - a m) * (b l - b (σ l)) := by
          rw [← Finset.sum_sub_distrib]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hml, Finset.mem_univ m⟩)]
          have hrest : ∑ x ∈ (Finset.univ.erase l).erase m, (a x * b (σ' x) - a x * b (σ x)) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
            have hxl : x ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxm hxl]
          have hσ'm : σ' m = σ l := by simp [σ', Equiv.Perm.mul_apply]
          have hσm : σ m = l := by simp [m]
          rw [hrest, add_zero, hσ'l, hσ'm, hσm]; ring
        have h1 : a m ≤ a l := ha (Fin.le_last m)
        have h2 : b (σ l) ≤ b l := hb (Fin.le_last (σ l))
        nlinarith
    -- Restrict `σ'` (which fixes `Fin.last k`) to `ρ : G k`
    have hlt : ∀ i : Fin k, (σ' i.castSucc).val < k := fun i => by
      have hne : σ' i.castSucc ≠ l := fun h => by
        have := σ'.injective (h.trans hσ'l.symm)
        have := congrArg Fin.val this; simp [l] at this; omega
      have h1 := (σ' i.castSucc).isLt
      have h2 : (σ' i.castSucc).val ≠ k := fun h => hne (Fin.ext h)
      omega
    have hlt_inv : ∀ i : Fin k, (σ'⁻¹ i.castSucc).val < k := fun i => by
      have hne : σ'⁻¹ i.castSucc ≠ l := fun h => by
        have := congrArg (⇑σ') h; simp [hσ'l] at this
        have := congrArg Fin.val this; simp [l] at this; omega
      have h1 := (σ'⁻¹ i.castSucc).isLt
      have h2 : (σ'⁻¹ i.castSucc).val ≠ k := fun h => hne (Fin.ext h)
      omega
    let ρ : G k :=
      { toFun := fun i => ⟨(σ' i.castSucc).val, hlt i⟩
        invFun := fun i => ⟨(σ'⁻¹ i.castSucc).val, hlt_inv i⟩
        left_inv := fun i => Fin.ext (by
          have h1 : Fin.castSucc ⟨(σ' i.castSucc).val, hlt i⟩ = σ' i.castSucc := Fin.ext rfl
          change (σ'⁻¹ (Fin.castSucc ⟨(σ' i.castSucc).val, hlt i⟩)).val = i.val
          rw [h1]; simp)
        right_inv := fun i => Fin.ext (by
          have h1 : Fin.castSucc ⟨(σ'⁻¹ i.castSucc).val, hlt_inv i⟩ = σ'⁻¹ i.castSucc := Fin.ext rfl
          change (σ' (Fin.castSucc ⟨(σ'⁻¹ i.castSucc).val, hlt_inv i⟩)).val = i.val
          rw [h1]; simp) }
    have hcast : ∀ i : Fin k, (ρ i).castSucc = σ' i.castSucc := fun i => Fin.ext rfl
    have ha' : Monotone (fun i : Fin k => a i.castSucc) := fun i j hij => ha (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hb' : Monotone (fun i : Fin k => b i.castSucc) := fun i j hij => hb (Fin.castSucc_le_castSucc_iff.mpr hij)
    refine hstep.trans ?_
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hσ'l]
    refine add_le_add ?_ le_rfl
    have hrew : ∑ i : Fin k, a i.castSucc * b (σ' i.castSucc) =
        ∑ i : Fin k, a i.castSucc * b (ρ i).castSucc :=
      Finset.sum_congr rfl fun i _ => by rw [hcast i]
    rw [hrew]; exact ih _ _ ha' hb' ρ

lemma rearrangement_sq_le {k : ℕ} (p q : Fin k → ℝ) :
    ∑ i : Fin k, (p (Tuple.sort p i) - q (Tuple.sort q i)) ^ 2 ≤ ∑ i : Fin k, (p i - q i) ^ 2 := by
  let τp := Tuple.sort p; let τq := Tuple.sort q
  have h1 : ∑ i : Fin k, (p (τp i)) ^ 2 = ∑ i : Fin k, (p i) ^ 2 := Fintype.sum_equiv τp _ _ fun _ => rfl
  have h2 : ∑ i : Fin k, (q (τq i)) ^ 2 = ∑ i : Fin k, (q i) ^ 2 := Fintype.sum_equiv τq _ _ fun _ => rfl
  have h3 : ∑ i : Fin k, p i * q i ≤ ∑ i : Fin k, p (τp i) * q (τq i) := by
    have hrew : ∑ i : Fin k, p i * q i = ∑ i : Fin k, p (τp i) * q (τq ((τq⁻¹ * τp) i)) := by
      refine (Fintype.sum_equiv τp (fun i => p (τp i) * q (τq ((τq⁻¹ * τp) i))) (fun j => p j * q j) fun i => ?_).symm
      simp [Equiv.Perm.mul_apply]
    rw [hrew]
    exact rearrangement_mul_le k (p ∘ τp) (q ∘ τq) (Tuple.monotone_sort p) (Tuple.monotone_sort q) (τq⁻¹ * τp)
  have hexpL : ∑ i : Fin k, (p (τp i) - q (τq i)) ^ 2 =
      ∑ i : Fin k, (p (τp i)) ^ 2 - 2 * ∑ i : Fin k, p (τp i) * q (τq i) + ∑ i : Fin k, (q (τq i)) ^ 2 := by
    have : ∀ i, (p (τp i) - q (τq i)) ^ 2 = (p (τp i)) ^ 2 - 2 * (p (τp i) * q (τq i)) + (q (τq i)) ^ 2 := fun _ => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hexpR : ∑ i : Fin k, (p i - q i) ^ 2 =
      ∑ i : Fin k, (p i) ^ 2 - 2 * ∑ i : Fin k, p i * q i + ∑ i : Fin k, (q i) ^ 2 := by
    have : ∀ i, (p i - q i) ^ 2 = (p i) ^ 2 - 2 * (p i * q i) + (q i) ^ 2 := fun _ => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

lemma sort_comp_monotone {k : ℕ} {f : ℝ → ℝ} (hf : Monotone f) (x : Fin k → ℝ) (i : Fin k) :
    f (x (Tuple.sort x i)) = (f ∘ x) (Tuple.sort (f ∘ x) i) := by
  let l1 : List ℝ := List.ofFn (fun j => f (x (Tuple.sort x j)))
  let l2 : List ℝ := List.ofFn (fun j => (f ∘ x) (Tuple.sort (f ∘ x) j))
  have hperm : l1.Perm l2 := by
    have hp1 : l1.Perm (List.ofFn (f ∘ x)) := Equiv.Perm.ofFn_comp_perm (Tuple.sort x) (f ∘ x)
    have hp2 : l2.Perm (List.ofFn (f ∘ x)) := Equiv.Perm.ofFn_comp_perm (Tuple.sort (f ∘ x)) (f ∘ x)
    exact hp1.trans hp2.symm
  have hpw1 : l1.Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
    simp only [l1, List.getElem_ofFn]; exact hf (Tuple.monotone_sort x (Fin.mk_le_mk.mpr hab.le))
  have hpw2 : l2.Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
    simp only [l2, List.getElem_ofFn]; exact Tuple.monotone_sort (f ∘ x) (Fin.mk_le_mk.mpr hab.le)
  have heq := hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2
  have hi := congrArg (fun l : List ℝ => l[i.val]?) heq
  simpa [l1, l2, i.isLt] using hi

lemma rank_shift_trunc_bound {k : ℕ} (hk : 1 ≤ k) {R δ : ℝ} (_hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (a b : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ R) (_hb : ∀ i, 0 ≤ b i ∧ b i ≤ R)
    {m : ℕ} (hm : (Finset.univ.filter fun i : Fin k => a i ≠ b i).card ≤ m)
    (hgap0 : b (Tuple.sort b ⟨0, hk⟩) ≤ δ)
    (hgap_mid : ∀ i : Fin k, ∀ hi : i.val + 1 < k,
      b (Tuple.sort b ⟨i.val + 1, hi⟩) - b (Tuple.sort b i) ≤ δ)
    (hgap_end : R - b (Tuple.sort b ⟨k - 1, by omega⟩) ≤ δ) :
    ∑ i : Fin k, (a (Tuple.sort a i) - b (Tuple.sort b i)) ^ 2 ≤
      (k : ℝ) * (((m : ℝ) + 1) * δ) ^ 2 := by
  let aS : Fin k → ℝ := fun i => a (Tuple.sort a i)
  let bS : Fin k → ℝ := fun i => b (Tuple.sort b i)
  have haS_mono : Monotone aS := Tuple.monotone_sort a
  have hbS_mono : Monotone bS := Tuple.monotone_sort b
  have hbS_step : ∀ (p q : Fin k), p.val ≤ q.val → bS q - bS p ≤ ((q.val - p.val : ℕ) : ℝ) * δ := by
    intro p q hpq
    have htele : ∀ d : ℕ, ∀ hpd : p.val + d < k,
        bS ⟨p.val + d, hpd⟩ - bS p ≤ (d : ℝ) * δ := fun d => by
      induction d with
      | zero => intro _; simp
      | succ d ihd =>
        intro hpd
        have h1 := ihd (by omega)
        have h2 := hgap_mid ⟨p.val + d, by omega⟩ hpd
        dsimp only [bS] at h1 ⊢
        change b (Tuple.sort b ⟨p.val + (d + 1), hpd⟩) - b (Tuple.sort b ⟨p.val + d, by omega⟩) ≤ δ at h2
        push_cast; linarith
    have h := htele (q.val - p.val) (by omega)
    have hq_eq : (⟨p.val + (q.val - p.val), by omega⟩ : Fin k) = q := Fin.ext (by dsimp only; omega)
    rwa [hq_eq] at h
  have hpt : ∀ i : Fin k, |aS i - bS i| ≤ ((m : ℝ) + 1) * δ := fun i => by
    rw [abs_le]; constructor
    · -- Lower bound: `bS i - aS i ≤ (m + 1) * δ`
      by_cases him : m ≤ i.val
      · have hle : bS ⟨i.val - m, by omega⟩ ≤ aS i := by
          by_contra hgt; push Not at hgt
          let S1 : Finset (Fin k) := (Finset.univ.filter fun r : Fin k => r.val ≤ i.val).image (Tuple.sort a)
          let S2 : Finset (Fin k) := (Finset.univ.filter fun r : Fin k => i.val - m ≤ r.val).image (Tuple.sort b)
          have hc1 : S1.card = i.val + 1 := by
            rw [Finset.card_image_of_injective _ (Tuple.sort a).injective]
            have : (Finset.univ.filter fun r : Fin k => r.val ≤ i.val).card = (Finset.range (i.val + 1)).card := by
              refine Finset.card_bij (fun r _ => r.val) (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
                (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hn; omega⟩, rfl⟩)
            rw [this, Finset.card_range]
          have hc2 : S2.card = k - (i.val - m) := by
            rw [Finset.card_image_of_injective _ (Tuple.sort b).injective]
            have : (Finset.univ.filter fun r : Fin k => i.val - m ≤ r.val).card = (Finset.Ico (i.val - m) k).card := by
              refine Finset.card_bij (fun r _ => r.val)
                (fun r hr => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩)
                (fun _ _ _ _ h => Fin.ext h)
                (fun n hn => ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1⟩, rfl⟩)
            rw [this, Nat.card_Ico]
          have hinter : m + 1 ≤ (S1 ∩ S2).card := by
            have hu := Finset.card_union_add_card_inter S1 S2
            have hule : (S1 ∪ S2).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
            omega
          have hsub : S1 ∩ S2 ⊆ Finset.univ.filter fun j : Fin k => a j ≠ b j := fun j hj => by
            obtain ⟨hj1, hj2⟩ := Finset.mem_inter.mp hj
            obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hj1
            obtain ⟨r2, hr2, heq⟩ := Finset.mem_image.mp hj2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hab => ?_⟩
            have h1 : a (Tuple.sort a r1) ≤ aS i := haS_mono (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hr1).2)
            have h2 : bS ⟨i.val - m, by omega⟩ ≤ b (Tuple.sort b r2) :=
              hbS_mono (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hr2).2)
            rw [heq] at h2; linarith
          have := (Finset.card_le_card hsub).trans hm; omega
        have hd := hbS_step ⟨i.val - m, by omega⟩ i (by dsimp only; omega)
        have hm' : ((i.val - (i.val - m) : ℕ) : ℝ) = (m : ℝ) := by norm_cast; omega
        rw [hm'] at hd; linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1) hδ]
      · push Not at him
        have hd := hbS_step ⟨0, hk⟩ i (Nat.zero_le _)
        have h0 : 0 ≤ aS i := (ha _).1
        have hi_le : (i.val : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr him.le
        have hdiff : bS i ≤ ((i.val : ℝ) + 1) * δ := by
          simp only [Nat.sub_zero] at hd; linarith
        nlinarith
    · -- Upper bound: `aS i - bS i ≤ (m + 1) * δ`
      by_cases him : i.val + m < k
      · have hle : aS i ≤ bS ⟨i.val + m, him⟩ := by
          by_contra hgt; push Not at hgt
          let S1 : Finset (Fin k) := (Finset.univ.filter fun r : Fin k => i.val ≤ r.val).image (Tuple.sort a)
          let S2 : Finset (Fin k) := (Finset.univ.filter fun r : Fin k => r.val ≤ i.val + m).image (Tuple.sort b)
          have hc1 : S1.card = k - i.val := by
            rw [Finset.card_image_of_injective _ (Tuple.sort a).injective]
            have : (Finset.univ.filter fun r : Fin k => i.val ≤ r.val).card = (Finset.Ico i.val k).card := by
              refine Finset.card_bij (fun r _ => r.val)
                (fun r hr => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩)
                (fun _ _ _ _ h => Fin.ext h)
                (fun n hn => ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1⟩, rfl⟩)
            rw [this, Nat.card_Ico]
          have hc2 : S2.card = i.val + m + 1 := by
            rw [Finset.card_image_of_injective _ (Tuple.sort b).injective]
            have : (Finset.univ.filter fun r : Fin k => r.val ≤ i.val + m).card = (Finset.range (i.val + m + 1)).card := by
              refine Finset.card_bij (fun r _ => r.val)
                (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
                (fun _ _ _ _ h => Fin.ext h)
                (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hn; omega⟩, rfl⟩)
            rw [this, Finset.card_range]
          have hinter : m + 1 ≤ (S1 ∩ S2).card := by
            have hu := Finset.card_union_add_card_inter S1 S2
            have hule : (S1 ∪ S2).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
            omega
          have hsub : S1 ∩ S2 ⊆ Finset.univ.filter fun j : Fin k => a j ≠ b j := fun j hj => by
            obtain ⟨hj1, hj2⟩ := Finset.mem_inter.mp hj
            obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hj1
            obtain ⟨r2, hr2, heq⟩ := Finset.mem_image.mp hj2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hab => ?_⟩
            have h1 : aS i ≤ a (Tuple.sort a r1) := haS_mono (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hr1).2)
            have h2 : b (Tuple.sort b r2) ≤ bS ⟨i.val + m, him⟩ :=
              hbS_mono (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hr2).2)
            rw [heq] at h2; linarith
          have := (Finset.card_le_card hsub).trans hm; omega
        have hd := hbS_step i ⟨i.val + m, him⟩ (by dsimp only; omega)
        have hm' : ((i.val + m - i.val : ℕ) : ℝ) = (m : ℝ) := by norm_cast; omega
        rw [hm'] at hd; linarith
      · push Not at him
        have hd := hbS_step i ⟨k - 1, by omega⟩ (by dsimp only; omega)
        have hR' : aS i ≤ R := (ha _).2
        have hk_le : ((k - 1 - i.val : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith
  have hsq : ∀ i : Fin k, (aS i - bS i) ^ 2 ≤ (((m : ℝ) + 1) * δ) ^ 2 := fun i => by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (aS i - bS i), mul_nonneg (by positivity : 0 ≤ (m : ℝ) + 1) hδ]) (hpt i)
  exact (Finset.sum_le_sum fun i _ => hsq i).trans_eq (by simp)

/-! ### Elementary geometric/exponential sum helpers -/

lemma sum_nat_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, (s : ℝ) * r ^ s ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have htele : (1 - r) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) * r ^ s ≤ ∑ s ∈ Finset.Icc 1 N, r ^ s := by
    have h1 : ∀ n : ℕ, (1 - r) * ∑ s ∈ Finset.Icc 1 n, (s : ℝ) * r ^ s =
        ∑ s ∈ Finset.Icc 1 n, r ^ s - (n : ℝ) * r ^ (n + 1) := fun n => by
      induction n with
      | zero => simp
      | succ m ihm =>
        have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hI, Finset.sum_insert hn, Finset.sum_insert hn, mul_add, ihm]
        push_cast; ring
    rw [h1 N]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (pow_nonneg hr0 (N + 1))]
  have hgeom : ∑ s ∈ Finset.Icc 1 N, r ^ s ≤ r / (1 - r) := by
    have h1 : (1 - r) * ∑ s ∈ Finset.Icc 1 N, r ^ s = r - r ^ (N + 1) := by
      clear htele
      induction N with
      | zero => simp
      | succ n ih =>
        have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [hI, Finset.sum_insert hn, mul_add, ih]; ring
    rw [le_div_iff₀ h1r, mul_comm, h1]
    linarith [pow_nonneg hr0 (N + 1)]
  rw [le_div_iff₀ (sq_pos_of_pos h1r)]
  have h2 := mul_le_mul_of_nonneg_left (htele.trans hgeom) h1r.le
  rw [← mul_assoc, ← sq, mul_div_cancel₀ _ h1r.ne'] at h2
  linarith

lemma exp_neg_div_one_sub_sq_le {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 ≤ (1 + u) / u ^ 2 := by
  let y := Real.exp u
  have hy_pos : 0 < y := Real.exp_pos u
  have hy_ge : 1 + u ≤ y := by simpa [y, add_comm] using Real.add_one_le_exp u
  have hy_gt1 : 1 < y := by linarith
  have h1 : Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 = y / (y - 1) ^ 2 := by
    have hinv : Real.exp (-u) = y⁻¹ := Real.exp_neg u
    rw [hinv]; field_simp [hy_pos.ne', (sub_pos.mpr hy_gt1).ne']
  rw [h1, div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hy_gt1)) (sq_pos_of_pos hu)]
  let d := y - (1 + u)
  have hd : 0 ≤ d := sub_nonneg.mpr hy_ge
  have hy_eq : y = 1 + u + d := by dsimp [d]; ring
  rw [hy_eq]
  have hdu : 0 ≤ d * u := mul_nonneg hd hu.le
  have hdu2 : 0 ≤ d * u ^ 2 := mul_nonneg hd (sq_nonneg u)
  have hd2u : 0 ≤ d ^ 2 * u := mul_nonneg (sq_nonneg d) hu.le
  nlinarith

lemma descFactorial_div_le_pow {N L k : ℕ} (hkN : k ≤ N) (hLN : L ≤ N) :
    (((N - L).descFactorial k : ℕ) : ℝ) / ((N.descFactorial k : ℕ) : ℝ) ≤
      (1 - (L : ℝ) / (N : ℝ)) ^ k := by
  by_cases hN0 : N = 0
  · subst hN0
    have hk0 : k = 0 := by omega
    subst hk0; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    induction k with
    | zero => simp
    | succ k ih =>
      have hkN' : k ≤ N := by omega
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, pow_succ']
      have hratio : ((N - L - k : ℕ) : ℝ) / ((N - k : ℕ) : ℝ) ≤ 1 - (L : ℝ) / (N : ℝ) := by
        have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hNk_pos]
        by_cases hle : L + k ≤ N
        · rw [Nat.cast_sub (by omega : k ≤ N - L), Nat.cast_sub hLN, Nat.cast_sub (by omega : k ≤ N)]
          have h1 : (1 - (L : ℝ) / (N : ℝ)) * ((N : ℝ) - (k : ℝ)) =
              ((N : ℝ) - (L : ℝ) - (k : ℝ)) + (L : ℝ) * (k : ℝ) / (N : ℝ) := by field_simp [hNpos.ne']; ring
          rw [h1]; linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg k)) hNpos.le]
        · have h0 : N - L - k = 0 := by omega
          rw [h0, Nat.cast_zero]
          exact mul_nonneg (sub_nonneg.mpr ((div_le_one hNpos).mpr (Nat.cast_le.mpr hLN))) hNk_pos.le
      have hnn2 : 0 ≤ 1 - (L : ℝ) / (N : ℝ) := sub_nonneg.mpr ((div_le_one hNpos).mpr (Nat.cast_le.mpr hLN))
      exact mul_le_mul hratio (ih hkN') (by positivity) hnn2

lemma card_emb_avoid {k N : ℕ} (S : Finset (Fin N)) :
    (Finset.univ.filter fun y : Fin k ↪ Fin N => Disjoint S (Finset.univ.image y)).card =
      (N - S.card).descFactorial k := by
  let T : Finset (Fin N) := Finset.univ \ S
  have hTcard : T.card = N - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hbij : (Finset.univ.filter fun y : Fin k ↪ Fin N => Disjoint S (Finset.univ.image y)).card =
      Fintype.card (Fin k ↪ {a : Fin N // a ∈ T}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun y hy =>
      ⟨fun i => ⟨y i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp hy).2 hS (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩⟩,
       fun i j h => y.injective (congrArg Subtype.val h)⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ _ y₂ _ h
      exact DFunLike.ext y₁ y₂ fun i => congrArg (fun f : Fin k ↪ {a : Fin N // a ∈ T} => (f i).val) h
    · intro z _
      let y : Fin k ↪ Fin N := ⟨fun i => (z i).val, fun i j h => z.injective (Subtype.ext h)⟩
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr fun a haS haImg => ?_⟩, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haImg
        exact (Finset.mem_sdiff.mp (z i).2).2 haS
      · ext i; rfl
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hTcard]

lemma harmonic_tail_le_log {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∑ L ∈ Finset.Icc (d + 1) N, ((L : ℝ)⁻¹) ≤ Real.log ((N : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  induction N, hdN using Nat.le_induction with
  | base => simp [div_self hd_pos.ne']
  | succ m hm ih =>
    have hI : Finset.Icc (d + 1) (m + 1) = insert (m + 1) (Finset.Icc (d + 1) m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc (d + 1) m := by simp
    rw [hI, Finset.sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hstep : (((m + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      rw [Real.log_div hm1_pos.ne' hm_pos.ne']
      have h1 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (((m + 1 : ℕ) : ℝ)⁻¹) := by
        rw [Nat.cast_succ]; field_simp [hm1_pos.ne']; ring
      linarith
    have hlog_add : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) + Real.log ((m : ℝ) / (d : ℝ)) =
        Real.log (((m + 1 : ℕ) : ℝ) / (d : ℝ)) := by
      rw [← Real.log_mul (div_pos hm1_pos hm_pos).ne' (div_pos hm_pos hd_pos).ne']
      congr 1; field_simp [hm_pos.ne', hd_pos.ne']
    linarith

/-! ### Exact `E[U²] ≤ 4 / k²` bound -/

lemma E_untouched_sq_le {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
      ∑ y : Fin k ↪ Fin N, (((untouchedMultiset (layoutPerm π) y).sum : ℝ) / (N : ℝ)) ^ 2) ≤
      4 / (k : ℝ) ^ 2 := by
  have hN : 0 < N := lt_of_lt_of_le hk hkN
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin N) : ℝ) := Nat.cast_pos.mpr (card_emb_pos hkN)
  -- Conjugating `layoutPerm π` back to `π` preserves the average over `y`
  have hconj_avg : ∀ π : G N,
      ∑ y : Fin k ↪ Fin N, (((untouchedMultiset (layoutPerm π) y).sum : ℝ) / (N : ℝ)) ^ 2 =
      ∑ x : Fin k ↪ Fin N, (((untouchedMultiset π x).sum : ℝ) / (N : ℝ)) ^ 2 := fun π => by
    let e : (Fin k ↪ Fin N) ≃ (Fin k ↪ Fin N) :=
      { toFun := fun y => y.trans (layout π).toEmbedding
        invFun := fun x => x.trans (layout π).symm.toEmbedding
        left_inv := fun y => by ext i; simp
        right_inv := fun x => by ext i; simp }
    refine Fintype.sum_equiv e _ _ fun y => ?_
    congr 3; unfold untouchedMultiset untouchedCycles
    have hcyc : cycles (layoutPerm π) = (cycles π).image (fun C => C.image (layout π).symm) := by
      let σL : G N := (layout π)⁻¹
      have hσL : σL⁻¹ = layout π := inv_inv (layout π)
      change cycles (σL * π * layout π) = _
      rw [← hσL, cycles_conj]; rfl
    rw [hcyc]
    have hfilt : ((cycles π).image (fun C => C.image (layout π).symm)).filter (fun C => Disjoint C (Finset.univ.image y)) =
        ((cycles π).filter (fun C => Disjoint C (Finset.univ.image (e y)))).image (fun C => C.image (layout π).symm) := by
      ext D; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨C, hC, rfl⟩, hdj⟩
        refine ⟨C, ⟨hC, Finset.disjoint_left.mpr fun a haC hax => ?_⟩, rfl⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hax
        exact Finset.disjoint_left.mp hdj (Finset.mem_image_of_mem _ haC)
          (by have : (layout π).symm (e y i) = y i := by simp [e]
              rw [this]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · rintro ⟨C, ⟨hC, hdj⟩, rfl⟩
        refine ⟨⟨C, hC, rfl⟩, Finset.disjoint_left.mpr fun b hb1 hb2 => ?_⟩
        obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp hb1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb2
        have h1 : a = e y i := by
          have := congrArg (⇑(layout π)) hi; simpa [e] using this.symm
        exact Finset.disjoint_left.mp hdj haC (h1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hfilt]
    have hinj : Set.InjOn (fun C : Finset (Fin N) => C.image (layout π).symm)
        ((cycles π).filter (fun C => Disjoint C (Finset.univ.image (e y)))) := fun C₁ _ C₂ _ h => by
      dsimp only at h
      ext a; constructor <;> intro ha
      · have : (layout π).symm a ∈ C₂.image (layout π).symm := h ▸ Finset.mem_image_of_mem _ ha
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← (layout π).symm.injective hba]
      · have : (layout π).symm a ∈ C₁.image (layout π).symm := h.symm ▸ Finset.mem_image_of_mem _ ha
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← (layout π).symm.injective hba]
    rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun C _ => Finset.card_image_of_injective C (layout π).symm.injective
  simp_rw [hconj_avg]
  -- Expand `(untouchedMultiset π x).sum^2` for each `π` and average over `x`
  have hper_π : ∀ π : G N,
      ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ x : Fin k ↪ Fin N, (((untouchedMultiset π x).sum : ℝ) / (N : ℝ)) ^ 2 ≤
      ((N : ℝ) ^ 2)⁻¹ * (∑ C ∈ cycles π, (C.card : ℝ) ^ 2 * (1 - (C.card : ℝ) / (N : ℝ)) ^ k +
        ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
          (C₁.card : ℝ) * (C₂.card : ℝ) * (1 - ((C₁.card + C₂.card : ℕ) : ℝ) / (N : ℝ)) ^ k) := fun π => by
    have hexp : ∀ x : Fin k ↪ Fin N, (((untouchedMultiset π x).sum : ℝ) / (N : ℝ)) ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * (∑ C ∈ cycles π, (if Disjoint C (Finset.univ.image x) then (C.card : ℝ) ^ 2 else 0) +
          ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
            if Disjoint (C₁ ∪ C₂) (Finset.univ.image x) then (C₁.card : ℝ) * (C₂.card : ℝ) else 0) := fun x => by
      have hsum : ((untouchedMultiset π x).sum : ℝ) =
          ∑ C ∈ cycles π, if Disjoint C (Finset.univ.image x) then (C.card : ℝ) else 0 := by
        change ((∑ C ∈ untouchedCycles π x, C.card : ℕ) : ℝ) = _
        rw [Nat.cast_sum, untouchedCycles, Finset.sum_filter]
      rw [div_pow, div_eq_inv_mul, hsum]
      congr 1
      rw [sq, Finset.sum_mul]
      have h1 : ∀ C₁ ∈ cycles π,
          (if Disjoint C₁ (Finset.univ.image x) then (C₁.card : ℝ) else 0) *
            (∑ C₂ ∈ cycles π, if Disjoint C₂ (Finset.univ.image x) then (C₂.card : ℝ) else 0) =
          (if Disjoint C₁ (Finset.univ.image x) then (C₁.card : ℝ) ^ 2 else 0) +
            ∑ C₂ ∈ (cycles π).erase C₁,
              if Disjoint (C₁ ∪ C₂) (Finset.univ.image x) then (C₁.card : ℝ) * (C₂.card : ℝ) else 0 := fun C₁ hC₁ => by
        rw [Finset.mul_sum, ← Finset.add_sum_erase (cycles π) _ hC₁]
        congr 1
        · split_ifs <;> ring
        · refine Finset.sum_congr rfl fun C₂ _ => by
            by_cases h1 : Disjoint C₁ (Finset.univ.image x) <;> by_cases h2 : Disjoint C₂ (Finset.univ.image x) <;>
              simp [h1, h2]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp_rw [hexp, ← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
    rw [Finset.sum_add_distrib, mul_add]
    have hA : ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ x : Fin k ↪ Fin N, ∑ C ∈ cycles π,
          (if Disjoint C (Finset.univ.image x) then (C.card : ℝ) ^ 2 else 0) ≤
        ∑ C ∈ cycles π, (C.card : ℝ) ^ 2 * (1 - (C.card : ℝ) / (N : ℝ)) ^ k := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun C _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_emb_avoid C]
      have hle : C.card ≤ N := (Finset.card_le_univ C).trans_eq (Fintype.card_fin N)
      have hcard_eq : Fintype.card (Fin k ↪ Fin N) = N.descFactorial k := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      rw [hcard_eq, show ((N.descFactorial k : ℝ)⁻¹) * (((N - C.card).descFactorial k : ℝ) * (C.card : ℝ) ^ 2) =
        (C.card : ℝ) ^ 2 * (((N - C.card).descFactorial k : ℝ) / (N.descFactorial k : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (descFactorial_div_le_pow hkN hle) (sq_nonneg _)
    have hB : ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ x : Fin k ↪ Fin N, ∑ C₁ ∈ cycles π,
          ∑ C₂ ∈ (cycles π).erase C₁,
            (if Disjoint (C₁ ∪ C₂) (Finset.univ.image x) then (C₁.card : ℝ) * (C₂.card : ℝ) else 0) ≤
        ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
          (C₁.card : ℝ) * (C₂.card : ℝ) * (1 - ((C₁.card + C₂.card : ℕ) : ℝ) / (N : ℝ)) ^ k := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun C₁ hC₁ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun C₂ hC₂ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_emb_avoid (C₁ ∪ C₂)]
      have hdj := cyc_disjoint_of_ne π hC₁ (Finset.mem_of_mem_erase hC₂) (Ne.symm (Finset.mem_erase.mp hC₂).1)
      rw [Finset.card_union_of_disjoint hdj]
      have hle : C₁.card + C₂.card ≤ N := by
        rw [← Finset.card_union_of_disjoint hdj]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      have hcard_eq : Fintype.card (Fin k ↪ Fin N) = N.descFactorial k := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      rw [hcard_eq, show ((N.descFactorial k : ℝ)⁻¹) *
        (((N - (C₁.card + C₂.card)).descFactorial k : ℝ) * ((C₁.card : ℝ) * (C₂.card : ℝ))) =
        (C₁.card : ℝ) * (C₂.card : ℝ) *
          (((N - (C₁.card + C₂.card)).descFactorial k : ℝ) / (N.descFactorial k : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (descFactorial_div_le_pow hkN hle) (by positivity)
    exact (add_le_add hA hB).trans_eq (by
      congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  refine (EN_mono hper_π).trans ?_
  rw [EN_smul, EN_add,
    EN_sum_cycles N (fun L => (L : ℝ) ^ 2 * (1 - (L : ℝ) / (N : ℝ)) ^ k),
    EN_sum_pair_cycles N (fun L₁ L₂ => (L₁ : ℝ) * (L₂ : ℝ) * (1 - ((L₁ + L₂ : ℕ) : ℝ) / (N : ℝ)) ^ k)]
  have hsum1 : ∑ L ∈ Finset.Icc 1 N, (L : ℝ) ^ 2 * (1 - (L : ℝ) / (N : ℝ)) ^ k / (L : ℝ) =
      ∑ L ∈ Finset.Icc 1 N, (L : ℝ) * (1 - (L : ℝ) / (N : ℝ)) ^ k :=
    Finset.sum_congr rfl fun L hL => by
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hL).1; omega)
      field_simp [hL0]
  have hsum2 : ∑ L₁ ∈ Finset.Icc 1 N, ∑ L₂ ∈ Finset.Icc 1 (N - L₁),
        (L₁ : ℝ) * (L₂ : ℝ) * (1 - ((L₁ + L₂ : ℕ) : ℝ) / (N : ℝ)) ^ k / ((L₁ : ℝ) * (L₂ : ℝ)) ≤
      ∑ s ∈ Finset.Icc 1 N, (s : ℝ) * (1 - (s : ℝ) / (N : ℝ)) ^ k := by
    have hpw : ∀ L₁ ∈ Finset.Icc 1 N, ∀ L₂ ∈ Finset.Icc 1 (N - L₁),
        (L₁ : ℝ) * (L₂ : ℝ) * (1 - ((L₁ + L₂ : ℕ) : ℝ) / (N : ℝ)) ^ k / ((L₁ : ℝ) * (L₂ : ℝ)) =
        (1 - ((L₁ + L₂ : ℕ) : ℝ) / (N : ℝ)) ^ k := fun L₁ h1 L₂ h2 => by
      have h10 : (L₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp h1).1; omega)
      have h20 : (L₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp h2).1; omega)
      field_simp [h10, h20]
    rw [Finset.sum_congr rfl fun L₁ h1 => Finset.sum_congr rfl fun L₂ h2 => hpw L₁ h1 L₂ h2]
    have hgroup : ∑ L₁ ∈ Finset.Icc 1 N, ∑ L₂ ∈ Finset.Icc 1 (N - L₁), (1 - ((L₁ + L₂ : ℕ) : ℝ) / (N : ℝ)) ^ k =
        ∑ s ∈ Finset.Icc 1 N, ∑ L₁ ∈ Finset.Icc 1 N,
          if L₁ < s then (1 - (s : ℝ) / (N : ℝ)) ^ k else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L₁ h1 => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun L₂ _ => L₁ + L₂) ?_ ?_ ?_ ?_
      · intro L₂ h2
        have h1' := Finset.mem_Icc.mp h1; have h2' := Finset.mem_Icc.mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a _ b _ h; omega
      · intro s hs
        obtain ⟨hsI, hlt⟩ := Finset.mem_filter.mp hs
        exact ⟨s - L₁, Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hsI).2; omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hgroup]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ (1 - (s : ℝ) / (N : ℝ)) ^ k :=
      pow_nonneg (sub_nonneg.mpr ((div_le_one hNR).mpr (Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2))) k
    refine mul_le_mul_of_nonneg_right ?_ hnn
    norm_cast
    exact (Finset.card_le_card (t := Finset.range s) fun L₁ h =>
      Finset.mem_range.mpr (Finset.mem_filter.mp h).2).trans_eq (Finset.card_range s)
  rw [hsum1]
  let u : ℝ := (k : ℝ) / (N : ℝ)
  have hu_pos : 0 < u := div_pos hkpos hNR
  have hu_le1 : u ≤ 1 := (div_le_one hNR).mpr (Nat.cast_le.mpr hkN)
  have hexp_bound : ∑ s ∈ Finset.Icc 1 N, (s : ℝ) * (1 - (s : ℝ) / (N : ℝ)) ^ k ≤
      (1 + u) / u ^ 2 := by
    have hpt : ∀ s ∈ Finset.Icc 1 N, (s : ℝ) * (1 - (s : ℝ) / (N : ℝ)) ^ k ≤
        (s : ℝ) * (Real.exp (-u)) ^ s := fun s hs => by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg s)
      have h1 : 1 - (s : ℝ) / (N : ℝ) ≤ Real.exp (-((s : ℝ) / (N : ℝ))) := by
        linarith [Real.add_one_le_exp (-((s : ℝ) / (N : ℝ)))]
      have hnn : 0 ≤ 1 - (s : ℝ) / (N : ℝ) :=
        sub_nonneg.mpr ((div_le_one hNR).mpr (Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2))
      calc (1 - (s : ℝ) / (N : ℝ)) ^ k ≤ (Real.exp (-((s : ℝ) / (N : ℝ)))) ^ k :=
            pow_le_pow_left₀ hnn h1 k
        _ = Real.exp (-u * (s : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; ring
        _ = (Real.exp (-u)) ^ s := by rw [← Real.exp_nat_mul, mul_comm]
    exact ((Finset.sum_le_sum hpt).trans (sum_nat_mul_pow_le (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)) N)).trans
      (exp_neg_div_one_sub_sq_le hu_pos)
  calc ((N : ℝ) ^ 2)⁻¹ * (∑ L ∈ Finset.Icc 1 N, (L : ℝ) * (1 - (L : ℝ) / (N : ℝ)) ^ k +
        ∑ L₁ ∈ Finset.Icc 1 N, ∑ L₂ ∈ Finset.Icc 1 (N - L₁),
          (L₁ : ℝ) * (L₂ : ℝ) * (1 - ((L₁ + L₂ : ℕ) : ℝ) / (N : ℝ)) ^ k / ((L₁ : ℝ) * (L₂ : ℝ)))
      ≤ ((N : ℝ) ^ 2)⁻¹ * (2 * ((1 + u) / u ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (sq_nonneg _))
    _ = 2 * (1 + u) / (k : ℝ) ^ 2 := by dsimp [u]; field_simp [hNR.ne', hkpos.ne']
    _ ≤ 4 / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-! ### Tail moment bounds on head/tail points: `E[∑_{i tail} (a_i - R)_+^2]` and `E[∑_{i tail} (b_i - R)_+^2]` -/

lemma nat_sq_le_two_sum (m : ℕ) : (m : ℝ) ^ 2 ≤ 2 * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hI, Finset.sum_insert hn, mul_add]
    push_cast; nlinarith

lemma max_sub_sq_le_sum_ind {k N d₀ : ℕ} {R : ℝ} (hN : 0 < N)
    (hd₀ : (k : ℝ) * (d₀ : ℝ) / (N : ℝ) ≤ R) (L : ℕ) (hLN : L ≤ N) :
    (max 0 ((k : ℝ) * ((L : ℝ) / (N : ℝ)) - R)) ^ 2 ≤
      2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (if d₀ + j ≤ L then (1 : ℝ) else 0) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hle : L ≤ d₀
  · have hnonpos : (k : ℝ) * ((L : ℝ) / (N : ℝ)) - R ≤ 0 := by
      have : (k : ℝ) * ((L : ℝ) / (N : ℝ)) ≤ (k : ℝ) * (d₀ : ℝ) / (N : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (Nat.cast_nonneg k)) hNR.le
      linarith
    rw [max_eq_left hnonpos, zero_pow (by norm_num)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by split_ifs <;> positivity)
  · push Not at hle
    have hdiff : (k : ℝ) * ((L : ℝ) / (N : ℝ)) - R ≤ ((k : ℝ) / (N : ℝ)) * ((L - d₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle.le]; linarith [show (k : ℝ) * ((L : ℝ) / (N : ℝ)) - (k : ℝ) * (d₀ : ℝ) / (N : ℝ) =
        ((k : ℝ) / (N : ℝ)) * ((L : ℝ) - (d₀ : ℝ)) by ring]
    have hmax_sq : (max 0 ((k : ℝ) * ((L : ℝ) / (N : ℝ)) - R)) ^ 2 ≤
        (((k : ℝ) / (N : ℝ)) * ((L - d₀ : ℕ) : ℝ)) ^ 2 := by
      by_cases hpos : 0 ≤ (k : ℝ) * ((L : ℝ) / (N : ℝ)) - R
      · rw [max_eq_right hpos]
        exact sq_le_sq' (by linarith) hdiff
      · rw [max_eq_left (not_le.mp hpos).le, zero_pow (by norm_num)]; exact sq_nonneg _
    have hsum_eq : ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (if d₀ + j ≤ L then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.Icc 1 (L - d₀), (j : ℝ) := by
      have hfilt : (Finset.Icc 1 N).filter (fun j => d₀ + j ≤ L) = Finset.Icc 1 (L - d₀) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsum_eq]
    calc (max 0 ((k : ℝ) * ((L : ℝ) / (N : ℝ)) - R)) ^ 2
        ≤ ((k : ℝ) / (N : ℝ)) ^ 2 * ((L - d₀ : ℕ) : ℝ) ^ 2 := by rw [← mul_pow]; exact hmax_sq
      _ ≤ ((k : ℝ) / (N : ℝ)) ^ 2 * (2 * ∑ j ∈ Finset.Icc 1 (L - d₀), (j : ℝ)) :=
          mul_le_mul_of_nonneg_left (nat_sq_le_two_sum (L - d₀)) (sq_nonneg _)
      _ = 2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ∑ j ∈ Finset.Icc 1 (L - d₀), (j : ℝ) := by ring

lemma E_tail_a_le {k N : ℕ} (hk2 : 2 ≤ k) (hN2k : 2 * k ≤ N) :
    let R : ℝ := 4 * Real.log (1 + Real.log (k : ℝ))
    EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
      ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
        if isTail π y i then (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) ≤
      32 * Real.exp 1 := by
  intro R
  have hN : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkN : k ≤ N := by omega
  have hc_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin N) : ℝ) := Nat.cast_pos.mpr (card_emb_pos hkN)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have h1logk : 1 < 1 + Real.log (k : ℝ) := by linarith
  have hR_pos : 0 < R := mul_pos (by norm_num) (Real.log_pos h1logk)
  let d₀ : ℕ := Nat.floor (R * (N : ℝ) / (k : ℝ))
  have hd₀_le : (k : ℝ) * (d₀ : ℝ) / (N : ℝ) ≤ R := by
    have h1 : (d₀ : ℝ) ≤ R * (N : ℝ) / (k : ℝ) := Nat.floor_le (by positivity)
    rw [div_le_iff₀ hNR]
    have h2 := mul_le_mul_of_nonneg_left h1 hkpos.le
    rw [mul_div_cancel₀ _ hkpos.ne'] at h2; exact h2
  -- Step 1: Layer-cake bound per `(π, y, i)`
  have hlayer : EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
      ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
        if isTail π y i then (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) ≤
      2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
        EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) := by
    have hpt : ∀ (π : G N) (y : Fin k ↪ Fin N) (i : Fin k),
        (if isTail π y i then (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) ≤
        2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
          (if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) := fun π y i => by
      split_ifs with ht
      · have hleN : retTime (layoutPerm π) y i ≤ N :=
          (retTime_le_cycLen _ _ _).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
        have h := max_sub_sq_le_sum_ind hN hd₀_le (retTime (layoutPerm π) y i) hleN
        simpa [ht] using h
      · simp [ht]
    have hπ : ∀ π : G N,
        ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          (if isTail π y i then (max 0 ((k : ℝ) * ((retTime (layoutPerm π) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) ≤
        2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
          (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) := fun π => by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ => hpt π y i)
        (by positivity)).trans_eq ?_
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc, mul_comm ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹), mul_assoc]; congr 1
      have hsw1 : ∑ y : Fin k ↪ Fin N, ∑ i : Fin k, ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
            (if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            (if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) := by
        have h1 : ∀ y : Fin k ↪ Fin N, ∑ i : Fin k, ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
              (if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) =
            ∑ j ∈ Finset.Icc 1 N, ∑ i : Fin k, (j : ℝ) *
              (if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) := fun _ => Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum]
      rw [hsw1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    refine (EN_mono hπ).trans_eq ?_
    rw [EN_smul]; congr 1
    unfold EN
    rw [Finset.mul_sum]
    have hmul : ∀ π : G N, ((N.factorial : ℝ)⁻¹) * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
        (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.Icc 1 N, ((N.factorial : ℝ)⁻¹) * ((j : ℝ) *
        (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0)) := fun _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl fun π _ => hmul π, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ π : G N, ((N.factorial : ℝ)⁻¹) * ((j : ℝ) * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, ∑ i : Fin k, if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0)) =
      (j : ℝ) * (((N.factorial : ℝ)⁻¹) * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, ∑ i : Fin k, if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0)) :=
      fun _ => by ring
    rw [Finset.sum_congr rfl fun π _ => h1 π, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Step 2: Bound expected count of tail points with `retTime ≥ d₀ + j` for each `j ∈ Icc 1 N`
  have hcount_j : ∀ j ∈ Finset.Icc 1 N,
      EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) ≤
      2 * (1 + Real.log (k : ℝ)) * Real.exp (-(k : ℝ) * ((d₀ + j - 1 : ℕ) : ℝ) / (2 * (N : ℝ))) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    let d : ℕ := d₀ + j - 1
    have hd_eq : d + 1 = d₀ + j := by omega
    by_cases hd0 : d = 0
    · -- Only possible if `d₀ = 0` and `j = 1`, which cannot happen when `R` is small? Handle cleanly!
      -- Even if `d = 0`, `exp 0 = 1`, and count of tail points is `≤ k`? Wait: check if `d₀ ≥ 1` or handle `d = 0` via `EN_sum_cycles`!
      -- Wait: if `d = 0`, `d₀ = 0`, so `R * N / k < 1`, impossible since `R = 4 log (1 + log k)` and `N ≥ 2k` and `k ≥ 2`!
      exfalso
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
          have := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
          rw [abs_le] at this
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
      have hlogk : (1 / 2 : ℝ) < Real.log (k : ℝ) :=
        hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hk2))
      have hlog1 : (1 / 3 : ℝ) < Real.log (1 + Real.log (k : ℝ)) := by
        have h1 : Real.exp (1 / 3 : ℝ) < 3 / 2 := by
          have := Real.exp_bound (x := (1 / 3 : ℝ)) (n := 3) (by norm_num) (by norm_num)
          rw [abs_le] at this
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr h1).trans_le (Real.log_le_log (by norm_num) (by linarith))
      have hR1 : 1 < R := by dsimp [R]; linarith
      have hRNk : 2 ≤ R * (N : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hkpos]
        have : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2k
        nlinarith
      have : 2 ≤ d₀ := Nat.le_floor hRNk
      omega
    · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
      let h : ℕ := (d + 1) / 2
      have hh_pos : 1 ≤ h := by omega
      have h2h : d ≤ 2 * h := by omega
      -- For fixed `π`, a block `r` has a tail point with `retTime ≥ d + 1` ONLY IF
      -- `L_r ≥ d + 1` AND either the first `h` or the last `h` points of block `r` are disjoint from `image y`!
      have hper_π : ∀ π : G N,
          ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            (if isTail π y i ∧ d + 1 ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) ≤
          ∑ C ∈ cycles π, if d + 1 ≤ C.card then 2 * Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) else 0 := fun π => by
        let cs := layoutIntervals π
        have hblock_ind : ∀ y : Fin k ↪ Fin N,
            (∑ i : Fin k, if isTail π y i ∧ d + 1 ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) ≤
            ∑ r : Fin cs.length,
              if d + 1 ≤ cs[r.val].card then
                let SL : Finset (Fin N) := Finset.univ.filter fun t : Fin N =>
                  prefixLen π r.val ≤ t.val ∧ t.val < prefixLen π r.val + h
                let SR : Finset (Fin N) := Finset.univ.filter fun t : Fin N =>
                  prefixLen π (r.val + 1) - h ≤ t.val ∧ t.val < prefixLen π (r.val + 1)
                (if Disjoint SL (Finset.univ.image y) then (1 : ℝ) else 0) +
                (if Disjoint SR (Finset.univ.image y) then (1 : ℝ) else 0)
              else 0 := fun y => by
          -- Map each qualifying tail point `i` injectively to its block `r = ⟨blockIdx π (y i), _⟩`
          have hsum_blk : ∑ i : Fin k, (if isTail π y i ∧ d + 1 ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) =
              ∑ r : Fin cs.length, ∑ i : Fin k,
                if blockIdx π (y i) = r.val ∧ isTail π y i ∧ d + 1 ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single ⟨blockIdx π (y i), blockIdx_lt π (y i)⟩
              (fun r _ hne => ite_eq_right fun hc => hne (Fin.ext hc.1.symm))
              (fun h => absurd (Finset.mem_univ _) h)]
            simp
          rw [hsum_blk]
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hex : ∃ i : Fin k, blockIdx π (y i) = r.val ∧ isTail π y i ∧ d + 1 ≤ retTime (layoutPerm π) y i
          · obtain ⟨i₀, hi₀_blk, hi₀_tail, hi₀_ret⟩ := hex
            -- Unique tail point in block `r`
            have huniq : ∀ i : Fin k, blockIdx π (y i) = r.val ∧ isTail π y i ∧ d + 1 ≤ retTime (layoutPerm π) y i → i = i₀ := by
              intro i ⟨hi_blk, hi_tail, _⟩
              exact y.injective (Fin.ext (le_antisymm (hi₀_tail i (hi_blk.trans hi₀_blk.symm))
                (hi_tail i₀ (hi₀_blk.trans hi_blk.symm))))
            rw [Finset.sum_eq_single i₀ (fun i _ hne => ite_eq_right fun hc => hne (huniq i hc))
              (fun h => absurd (Finset.mem_univ _) h), ite_eq_left ⟨hi₀_blk, hi₀_tail, hi₀_ret⟩]
            have hcyc_card : cycLen (layoutPerm π) (y i₀) = cs[r.val].card := by
              have h1 : cyc (layoutPerm π) (y i₀) = Finset.univ.filter fun w : Fin N => blockIdx π w = r.val := by
                rw [cyc_layoutPerm, hi₀_blk]
              have hsucc : prefixLen π (r.val + 1) = prefixLen π r.val + cs[r.val].card := prefixLen_succ π r.isLt
              have heq_set : (Finset.univ.filter fun w : Fin N => blockIdx π w = r.val) =
                  (Finset.Ico (prefixLen π r.val) (prefixLen π (r.val + 1))).attach.image fun x =>
                    ⟨x.val, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2
                      ((prefixLen_mono π (Nat.succ_le_of_lt r.isLt)).trans_eq (prefixLen_end π))⟩ := by
                ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
                constructor
                · intro hw; have hbw := blockIdx_bounds π w; rw [hw] at hbw
                  exact ⟨⟨w.val, Finset.mem_Ico.mpr hbw⟩, Fin.ext rfl⟩
                · rintro ⟨⟨v, hv⟩, rfl⟩; exact blockIdx_unique π _ (Finset.mem_Ico.mp hv).1 (Finset.mem_Ico.mp hv).2
              rw [cycLen, h1, heq_set, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, Nat.card_Ico]; omega
            have hLge : d + 1 ≤ cs[r.val].card := hi₀_ret.trans ((retTime_le_cycLen _ _ _).trans_eq hcyc_card)
            rw [ite_eq_left hLge]
            dsimp only
            -- Either `SL` or `SR` is disjoint from `Finset.univ.image y`!
            have hsucc : prefixLen π (r.val + 1) = prefixLen π r.val + cs[r.val].card := prefixLen_succ π r.isLt
            have hbi₀ := blockIdx_bounds π (y i₀); rw [hi₀_blk] at hbi₀
            -- If `SR` is NOT disjoint from `image y`, then `(y i₀).val ≥ prefixLen π (r+1) - h`
            -- If `SL` is NOT disjoint from `image y`, then ∃ j with `y j ∈ SL`, so `(y j).val < prefixLen π r + h`
            -- And then `(layoutPerm π ^ dist) (y i₀) = y j` with `dist = (prefixLen π (r+1) - (y i₀).val) + ((y j).val - prefixLen π r) < 2*h ≤ d + 1`!
            by_cases hR_dj : Disjoint (Finset.univ.filter fun t : Fin N =>
                prefixLen π (r.val + 1) - h ≤ t.val ∧ t.val < prefixLen π (r.val + 1)) (Finset.univ.image y)
            · rw [ite_eq_left hR_dj]; split_ifs <;> linarith
            · by_cases hL_dj : Disjoint (Finset.univ.filter fun t : Fin N =>
                  prefixLen π r.val ≤ t.val ∧ t.val < prefixLen π r.val + h) (Finset.univ.image y)
              · rw [ite_eq_left hL_dj]; split_ifs; linarith
              · exfalso
                rw [Finset.not_disjoint_iff] at hR_dj hL_dj
                obtain ⟨tR, htR, htR_y⟩ := hR_dj
                obtain ⟨tL, htL, htL_y⟩ := hL_dj
                obtain ⟨jR, _, rfl⟩ := Finset.mem_image.mp htR_y
                obtain ⟨jL, _, rfl⟩ := Finset.mem_image.mp htL_y
                obtain ⟨htR_lo, htR_hi⟩ := (Finset.mem_filter.mp htR).2
                obtain ⟨htL_lo, htL_hi⟩ := (Finset.mem_filter.mp htL).2
                have hjR_blk : blockIdx π (y jR) = r.val := blockIdx_unique π _ (by omega) htR_hi
                have hjL_blk : blockIdx π (y jL) = r.val := blockIdx_unique π _ htL_lo (by omega)
                have hi₀_ge : prefixLen π (r.val + 1) - h ≤ (y i₀).val :=
                  htR_lo.trans (hi₀_tail jR (hjR_blk.trans hi₀_blk.symm))
                -- Compute `(layoutPerm π ^ m) (y i₀) = y jL` for `m = (prefixLen π (r+1) - (y i₀).val) + ((y jL).val - prefixLen π r)`
                let m₁ : ℕ := prefixLen π (r.val + 1) - (y i₀).val
                let m₂ : ℕ := (y jL).val - prefixLen π r.val
                have hm_pos : 0 < m₁ + m₂ := by omega
                have hm_lt : m₁ + m₂ < d + 1 := by omega
                have hwalk1 : ∀ t : ℕ, t < m₁ → ((layoutPerm π ^ t) (y i₀)).val = (y i₀).val + t := fun t ht => by
                  induction t with
                  | zero => simp
                  | succ t iht =>
                    rw [pow_succ', Equiv.Perm.mul_apply, layoutPerm_apply]
                    have hbt : blockIdx π ((layoutPerm π ^ t) (y i₀)) = r.val := by
                      have hm : (layoutPerm π ^ t) (y i₀) ∈ cyc (layoutPerm π) (y i₀) :=
                        (mem_cyc_iff _ _ _).mpr ⟨(t : ℤ), by simp⟩
                      rw [cyc_layoutPerm, hi₀_blk] at hm; exact (Finset.mem_filter.mp hm).2
                    rw [hbt, iht (by omega), ite_eq_left (by omega)]; omega
                have hwrap : ((layoutPerm π ^ m₁) (y i₀)).val = prefixLen π r.val := by
                  rw [show m₁ = (m₁ - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, layoutPerm_apply]
                  have hbt : blockIdx π ((layoutPerm π ^ (m₁ - 1)) (y i₀)) = r.val := by
                    have hm : (layoutPerm π ^ (m₁ - 1)) (y i₀) ∈ cyc (layoutPerm π) (y i₀) :=
                      (mem_cyc_iff _ _ _).mpr ⟨((m₁ - 1 : ℕ) : ℤ), by simp⟩
                    rw [cyc_layoutPerm, hi₀_blk] at hm; exact (Finset.mem_filter.mp hm).2
                  rw [hbt, hwalk1 (m₁ - 1) (by omega), ite_eq_right (by omega)]
                have hwalk2 : ∀ t : ℕ, t ≤ m₂ → ((layoutPerm π ^ (m₁ + t)) (y i₀)).val = prefixLen π r.val + t := fun t ht => by
                  induction t with
                  | zero => simpa using hwrap
                  | succ t iht =>
                    rw [show m₁ + (t + 1) = (m₁ + t) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, layoutPerm_apply]
                    have hbt : blockIdx π ((layoutPerm π ^ (m₁ + t)) (y i₀)) = r.val := by
                      have hm : (layoutPerm π ^ (m₁ + t)) (y i₀) ∈ cyc (layoutPerm π) (y i₀) :=
                        (mem_cyc_iff _ _ _).mpr ⟨((m₁ + t : ℕ) : ℤ), by rw [zpow_natCast]⟩
                      rw [cyc_layoutPerm, hi₀_blk] at hm; exact (Finset.mem_filter.mp hm).2
                    rw [hbt, iht (by omega), ite_eq_left (by omega)]; omega
                have hhit : (layoutPerm π ^ (m₁ + m₂)) (y i₀) = y jL :=
                  Fin.ext (by rw [hwalk2 m₂ le_rfl]; omega)
                have hle_ret : retTime (layoutPerm π) y i₀ ≤ m₁ + m₂ :=
                  Nat.find_min' _ ⟨hm_pos, jL, hhit.symm⟩
                omega
          · have hzero : ∑ i : Fin k, (if blockIdx π (y i) = r.val ∧ isTail π y i ∧ d + 1 ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => ite_eq_right fun hc => hex ⟨i, hc⟩
            rw [hzero]; split_ifs <;> positivity
        -- Average `hblock_ind` over `y : Fin k ↪ Fin N`
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hblock_ind y) (by positivity)).trans ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        have hsum_cycles : ∑ C ∈ cycles π, (if d + 1 ≤ C.card then 2 * Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) else 0) =
            ∑ r : Fin cs.length, if d + 1 ≤ cs[r.val].card then 2 * Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) else 0 := by
          have himg : cycles π = Finset.univ.image (fun r : Fin cs.length => cs[r.val]) := by
            ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun hC => by
              obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hC)
              exact ⟨⟨r, hr⟩, hre⟩,
              fun ⟨r, hr⟩ => hr ▸ Finset.mem_toList.mp (List.getElem_mem r.isLt)⟩
          rw [himg, Finset.sum_image (g := fun r : Fin cs.length => cs[r.val]) fun r₁ _ r₂ _ h =>
            Fin.ext ((List.Nodup.getElem_inj_iff (Finset.nodup_toList _)).mp h)]
        rw [hsum_cycles]
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hLge : d + 1 ≤ cs[r.val].card
        · simp only [ite_eq_left hLge]
          rw [Finset.sum_add_distrib, mul_add]
          have hsucc : prefixLen π (r.val + 1) = prefixLen π r.val + cs[r.val].card := prefixLen_succ π r.isLt
          have hcard_SL : (Finset.univ.filter fun t : Fin N =>
              prefixLen π r.val ≤ t.val ∧ t.val < prefixLen π r.val + h).card = h := by
            have hleN : prefixLen π r.val + h ≤ N := by
              have : prefixLen π (r.val + 1) ≤ N :=
                (prefixLen_mono π (Nat.succ_le_of_lt r.isLt)).trans_eq (prefixLen_end π)
              omega
            refine (Finset.card_bij (fun t _ => t.val) (fun t ht => Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2)
              (fun _ _ _ _ h' => Fin.ext h') (fun n hn => ⟨⟨n, by have := (Finset.mem_Ico.mp hn).2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hn⟩, rfl⟩)).trans (by rw [Nat.card_Ico]; omega)
          have hcard_SR : (Finset.univ.filter fun t : Fin N =>
              prefixLen π (r.val + 1) - h ≤ t.val ∧ t.val < prefixLen π (r.val + 1)).card = h := by
            have hleN : prefixLen π (r.val + 1) ≤ N :=
              (prefixLen_mono π (Nat.succ_le_of_lt r.isLt)).trans_eq (prefixLen_end π)
            refine (Finset.card_bij (fun t _ => t.val) (fun t ht => Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2)
              (fun _ _ _ _ h' => Fin.ext h') (fun n hn => ⟨⟨n, by have := (Finset.mem_Ico.mp hn).2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hn⟩, rfl⟩)).trans (by rw [Nat.card_Ico]; omega)
          have hbd_S : ∀ S : Finset (Fin N), S.card = h →
              ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N,
                (if Disjoint S (Finset.univ.image y) then (1 : ℝ) else 0) ≤
              Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) := fun S hSc => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_emb_avoid S, hSc]
            have hcard_eq : Fintype.card (Fin k ↪ Fin N) = N.descFactorial k := by
              rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
            rw [hcard_eq, ← div_eq_inv_mul]
            have hhN : h ≤ N := by
              have : cs[r.val].card ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
              omega
            refine (descFactorial_div_le_pow hkN hhN).trans ?_
            have h1 : 1 - (h : ℝ) / (N : ℝ) ≤ Real.exp (-((h : ℝ) / (N : ℝ))) := by
              linarith [Real.add_one_le_exp (-((h : ℝ) / (N : ℝ)))]
            have hnn : 0 ≤ 1 - (h : ℝ) / (N : ℝ) := sub_nonneg.mpr ((div_le_one hNR).mpr (Nat.cast_le.mpr hhN))
            calc (1 - (h : ℝ) / (N : ℝ)) ^ k ≤ (Real.exp (-((h : ℝ) / (N : ℝ)))) ^ k := pow_le_pow_left₀ hnn h1 k
              _ = Real.exp (-((k : ℝ) * (h : ℝ) / (N : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
              _ ≤ Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) := by
                  refine Real.exp_le_exp.mpr ?_
                  have h2hR : (d : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast h2h
                  rw [show -(k : ℝ) * (d : ℝ) / (2 * (N : ℝ)) = -((k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) by ring,
                    neg_le_neg_iff, div_le_div_iff₀ (by positivity) hNR]
                  have hmul := mul_le_mul_of_nonneg_left h2hR (mul_nonneg hkpos.le hNR.le)
                  linarith
          have hA := hbd_S _ hcard_SL
          have hB := hbd_S _ hcard_SR
          linarith
        · simp [hLge]
      rw [← hd_eq]
      refine (EN_mono hper_π).trans ?_
      rw [EN_sum_cycles N (fun L => if d + 1 ≤ L then 2 * Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) else 0)]
      have hfilt : ∑ L ∈ Finset.Icc 1 N, (if d + 1 ≤ L then 2 * Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) else 0) / (L : ℝ) =
          (2 * Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ)))) * ∑ L ∈ Finset.Icc (d + 1) N, ((L : ℝ)⁻¹) := by
        have hsub : (Finset.Icc 1 N).filter (fun L => d + 1 ≤ L) = Finset.Icc (d + 1) N := by
          ext L; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [Finset.mul_sum, ← hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun L _ => by split_ifs <;> ring
      rw [hfilt]
      by_cases hdN : d ≤ N
      · have hhar := harmonic_tail_le_log hd_pos hdN
        -- Show `Real.log (N / d) ≤ 1 + Real.log k`
        have hd_ge : (N : ℝ) / (2 * (k : ℝ)) ≤ (d : ℝ) := by
          have hR1 : 1 ≤ R := by
            have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
              have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
                have := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
                rw [abs_le] at this; norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
              exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
            have hlogk : (1 / 2 : ℝ) < Real.log (k : ℝ) :=
              hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hk2))
            have hlog1 : (1 / 3 : ℝ) < Real.log (1 + Real.log (k : ℝ)) := by
              have h1 : Real.exp (1 / 3 : ℝ) < 3 / 2 := by
                have := Real.exp_bound (x := (1 / 3 : ℝ)) (n := 3) (by norm_num) (by norm_num)
                rw [abs_le] at this; norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
              exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr h1).trans_le (Real.log_le_log (by norm_num) (by linarith))
            dsimp [R]; linarith
          have hd0_lo : R * (N : ℝ) / (k : ℝ) - 1 < (d₀ : ℝ) := by
            linarith [Nat.lt_floor_add_one (R * (N : ℝ) / (k : ℝ))]
          have hd_ge_d0 : (d₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
          have hNk : (2 : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
            rw [le_div_iff₀ hkpos]; exact_mod_cast hN2k
          have h1 : (N : ℝ) / (k : ℝ) ≤ R * (N : ℝ) / (k : ℝ) := by
            rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) hR1
          have hhalf : (N : ℝ) / (2 * (k : ℝ)) = (N : ℝ) / (k : ℝ) / 2 := by ring
          linarith
        have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        have hNd : (N : ℝ) / (d : ℝ) ≤ 2 * (k : ℝ) := by
          rw [div_le_iff₀ hdR_pos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp hd_ge; linarith
        have hlog_le : Real.log ((N : ℝ) / (d : ℝ)) ≤ 1 + Real.log (k : ℝ) := by
          have h1 := Real.log_le_log (div_pos hNR hdR_pos) hNd
          rw [Real.log_mul (by norm_num) hkpos.ne'] at h1
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          linarith
        have hcomb := hhar.trans hlog_le
        calc 2 * Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) * ∑ L ∈ Finset.Icc (d + 1) N, (L : ℝ)⁻¹
            ≤ 2 * Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) * (1 + Real.log (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
          _ = 2 * (1 + Real.log (k : ℝ)) * Real.exp (-(k : ℝ) * (d : ℝ) / (2 * (N : ℝ))) := by ring
      · have hempty : Finset.Icc (d + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hempty, Finset.sum_empty, mul_zero]; positivity
  -- Step 3: Sum over `j = 1..N` using `sum_nat_mul_pow_le` + `exp_neg_div_one_sub_sq_le`
  refine hlayer.trans ?_
  have hsum_j : ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
        EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) ≤
      2 * (1 + Real.log (k : ℝ)) * Real.exp (1 - R / 2) *
        ((1 + (k : ℝ) / (2 * (N : ℝ))) / ((k : ℝ) / (2 * (N : ℝ))) ^ 2) := by
    let u : ℝ := (k : ℝ) / (2 * (N : ℝ))
    have hu_pos : 0 < u := by positivity
    have hpt : ∀ j ∈ Finset.Icc 1 N, (j : ℝ) *
        EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            if isTail π y i ∧ d₀ + j ≤ retTime (layoutPerm π) y i then (1 : ℝ) else 0) ≤
        (2 * (1 + Real.log (k : ℝ)) * Real.exp (1 - R / 2)) * ((j : ℝ) * (Real.exp (-u)) ^ j) := fun j hj => by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 := mul_le_mul_of_nonneg_left (hcount_j j hj) (Nat.cast_nonneg j)
      refine h1.trans ?_
      have hd0_lo : R * (N : ℝ) / (k : ℝ) - 1 ≤ (d₀ : ℝ) := by
        linarith [Nat.lt_floor_add_one (R * (N : ℝ) / (k : ℝ))]
      have hexp_le : Real.exp (-(k : ℝ) * ((d₀ + j - 1 : ℕ) : ℝ) / (2 * (N : ℝ))) ≤
          Real.exp (1 - R / 2) * (Real.exp (-u)) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [Nat.cast_sub (by omega : 1 ≤ d₀ + j), Nat.cast_add, Nat.cast_one]
        have hku : (k : ℝ) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hNR (by norm_num)]
          have : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2k
          linarith
        have halg : -(k : ℝ) * ((d₀ : ℝ) + (j : ℝ) - 1) / (2 * (N : ℝ)) =
            -(k : ℝ) * ((d₀ : ℝ) - 1) / (2 * (N : ℝ)) + (j : ℝ) * (-u) := by dsimp [u]; ring
        rw [halg]
        have hterm : -(k : ℝ) * ((d₀ : ℝ) - 1) / (2 * (N : ℝ)) ≤ 1 - R / 2 := by
          have h2 : (k : ℝ) * ((d₀ : ℝ) - 1) ≥ R * (N : ℝ) - 2 * (k : ℝ) := by
            have := mul_le_mul_of_nonneg_left hd0_lo hkpos.le
            rw [mul_sub, mul_div_cancel₀ _ hkpos.ne'] at this; linarith
          have h3 : (k : ℝ) * ((d₀ : ℝ) - 1) / (2 * (N : ℝ)) ≥ R / 2 - (k : ℝ) / (N : ℝ) := by
            rw [ge_iff_le, le_div_iff₀ (by positivity)]
            have : (R / 2 - (k : ℝ) / (N : ℝ)) * (2 * (N : ℝ)) = R * (N : ℝ) - 2 * (k : ℝ) := by
              field_simp [hNR.ne']
            linarith
          have hneg : -(k : ℝ) * ((d₀ : ℝ) - 1) / (2 * (N : ℝ)) = -((k : ℝ) * ((d₀ : ℝ) - 1) / (2 * (N : ℝ))) := by ring
          linarith
        linarith
      calc (j : ℝ) * (2 * (1 + Real.log (k : ℝ)) * Real.exp (-(k : ℝ) * ((d₀ + j - 1 : ℕ) : ℝ) / (2 * (N : ℝ))))
          ≤ (j : ℝ) * (2 * (1 + Real.log (k : ℝ)) * (Real.exp (1 - R / 2) * (Real.exp (-u)) ^ j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (Nat.cast_nonneg j)
        _ = 2 * (1 + Real.log (k : ℝ)) * Real.exp (1 - R / 2) * ((j : ℝ) * (Real.exp (-u)) ^ j) := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_nat_mul_pow_le (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)) N).trans (exp_neg_div_one_sub_sq_le hu_pos)) (by positivity)
  have hcancel : (1 + Real.log (k : ℝ)) * Real.exp (1 - R / 2) ≤ Real.exp 1 := by
    rw [Real.exp_sub, show R / 2 = 2 * Real.log (1 + Real.log (k : ℝ)) by dsimp [R]; ring,
      show (2 : ℝ) * Real.log (1 + Real.log (k : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (1 + Real.log (k : ℝ)) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 : 1 + Real.log (k : ℝ) ≤ (1 + Real.log (k : ℝ)) ^ 2 := by nlinarith
    nlinarith [Real.exp_pos 1]
  have hratio : 2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ((1 + (k : ℝ) / (2 * (N : ℝ))) / ((k : ℝ) / (2 * (N : ℝ))) ^ 2) ≤ 16 := by
    have hkn : (k : ℝ) / (2 * (N : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2k
      linarith
    have hsimpl : 2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ((1 + (k : ℝ) / (2 * (N : ℝ))) / ((k : ℝ) / (2 * (N : ℝ))) ^ 2) =
        8 * (1 + (k : ℝ) / (2 * (N : ℝ))) := by
      field_simp [hkpos.ne', hNR.ne']; ring
    rw [hsimpl]; linarith
  calc 2 * ((k : ℝ) / (N : ℝ)) ^ 2 * _
      ≤ 2 * ((k : ℝ) / (N : ℝ)) ^ 2 * (2 * (1 + Real.log (k : ℝ)) * Real.exp (1 - R / 2) *
          ((1 + (k : ℝ) / (2 * (N : ℝ))) / ((k : ℝ) / (2 * (N : ℝ))) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_j (by positivity)
    _ = (2 * ((1 + Real.log (k : ℝ)) * Real.exp (1 - R / 2))) *
          (2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ((1 + (k : ℝ) / (2 * (N : ℝ))) / ((k : ℝ) / (2 * (N : ℝ))) ^ 2)) := by ring
    _ ≤ (2 * Real.exp 1) * 16 := mul_le_mul (by linarith) hratio (by positivity) (by positivity)
    _ = 32 * Real.exp 1 := by ring

lemma E_tail_b_le {k N : ℕ} (hk2 : 2 ≤ k) (hN2k : 2 * k ≤ N) :
    let hN : 0 < N := by omega
    let R : ℝ := 4 * Real.log (1 + Real.log (k : ℝ))
    EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
      ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
        if isTail π y i then (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) ≤
      640 * Real.exp 1 := by
  intro hN R
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkN : k ≤ N := by omega
  have hc_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin N) : ℝ) := Nat.cast_pos.mpr (card_emb_pos hkN)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have h1logk : 1 < 1 + Real.log (k : ℝ) := by linarith
  have hR_pos : 0 < R := mul_pos (by norm_num) (Real.log_pos h1logk)
  let d₀ : ℕ := Nat.floor (R * (N : ℝ) / (k : ℝ))
  have hd₀_le : (k : ℝ) * (d₀ : ℝ) / (N : ℝ) ≤ R := by
    have h1 : (d₀ : ℝ) ≤ R * (N : ℝ) / (k : ℝ) := Nat.floor_le (by positivity)
    rw [div_le_iff₀ hNR]
    have h2 := mul_le_mul_of_nonneg_left h1 hkpos.le
    rw [mul_div_cancel₀ _ hkpos.ne'] at h2; exact h2
  -- Layer-cake decomposition
  have hlayer : EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
      ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
        if isTail π y i then (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) ≤
      2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
        EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) := by
    have hpt : ∀ (π : G N) (y : Fin k ↪ Fin N) (i : Fin k),
        (if isTail π y i then (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) ≤
        2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
          (if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) := fun π y i => by
      split_ifs with ht
      · have hleN : retTime (gammaN N hN) y i ≤ N :=
          (retTime_le_cycLen _ _ _).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
        have h := max_sub_sq_le_sum_ind hN hd₀_le (retTime (gammaN N hN) y i) hleN
        simpa [ht] using h
      · simp [ht]
    have hπ : ∀ π : G N,
        ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          (if isTail π y i then (max 0 ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ)) - R)) ^ 2 else 0) ≤
        2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
          (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) := fun π => by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ => hpt π y i)
        (by positivity)).trans_eq ?_
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc, mul_comm ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹), mul_assoc]; congr 1
      have hsw1 : ∑ y : Fin k ↪ Fin N, ∑ i : Fin k, ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
            (if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            (if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) := by
        have h1 : ∀ y : Fin k ↪ Fin N, ∑ i : Fin k, ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
              (if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) =
            ∑ j ∈ Finset.Icc 1 N, ∑ i : Fin k, (j : ℝ) *
              (if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) := fun _ => Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum]
      rw [hsw1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    refine (EN_mono hπ).trans_eq ?_
    rw [EN_smul]; congr 1
    unfold EN
    rw [Finset.mul_sum]
    have hmul : ∀ π : G N, ((N.factorial : ℝ)⁻¹) * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
        (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.Icc 1 N, ((N.factorial : ℝ)⁻¹) * ((j : ℝ) *
        (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0)) := fun _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl fun π _ => hmul π, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ π : G N, ((N.factorial : ℝ)⁻¹) * ((j : ℝ) * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, ∑ i : Fin k, if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0)) =
      (j : ℝ) * (((N.factorial : ℝ)⁻¹) * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, ∑ i : Fin k, if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0)) :=
      fun _ => by ring
    rw [Finset.sum_congr rfl fun π _ => h1 π, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Counting lemma: given `v : Fin N`, `i : Fin k`, and a set `A ⊆ Finset.univ.erase v`,
  -- how many `y : Fin k ↪ Fin N` satisfy `y i = v` and `Disjoint A (image y)`?
  -- Exact count = `(N - 1 - A.card).descFactorial (k - 1)`!
  have hcard_fixed_avoid : ∀ (i : Fin k) (v : Fin N) (A : Finset (Fin N)), v ∉ A →
      ((Finset.univ.filter fun y : Fin k ↪ Fin N => y i = v ∧ Disjoint A (Finset.univ.image y)).card : ℝ) /
        (Fintype.card (Fin k ↪ Fin N) : ℝ) ≤
      (N : ℝ)⁻¹ * Real.exp (-((k - 1 : ℕ) : ℝ) * (A.card : ℝ) / (N : ℝ)) := by
    intro i v A hvA
    let T : Finset (Fin N) := (Finset.univ.erase v) \ A
    have hTcard : T.card = N - 1 - A.card := by
      have hAsub : A ⊆ Finset.univ.erase v := fun a ha => Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ ha), Finset.mem_univ a⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
    have hbij : (Finset.univ.filter fun y : Fin k ↪ Fin N => y i = v ∧ Disjoint A (Finset.univ.image y)).card =
        Fintype.card (Fin (k - 1) ↪ {a : Fin N // a ∈ T}) := by
      have hcard_ne : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      let eRem : Fin (k - 1) ≃ {j : Fin k // j ≠ i} := (Fintype.equivFinOfCardEq hcard_ne).symm
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun y hy =>
        ⟨fun m => ⟨y (eRem m).val, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h => (eRem m).2 (y.injective (h.trans (Finset.mem_filter.mp hy).2.1.symm)), Finset.mem_univ _⟩,
            fun hA => Finset.disjoint_left.mp (Finset.mem_filter.mp hy).2.2 hA (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩⟩,
         fun m₁ m₂ h => eRem.injective (Subtype.ext (y.injective (congrArg Subtype.val h)))⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ h
        refine DFunLike.ext y₁ y₂ fun j => ?_
        by_cases hji : j = i
        · subst hji; exact (Finset.mem_filter.mp hy₁).2.1.trans (Finset.mem_filter.mp hy₂).2.1.symm
        · let m := eRem.symm ⟨j, hji⟩
          have hm : (eRem m).val = j := congrArg Subtype.val (eRem.apply_symm_apply ⟨j, hji⟩)
          have hmv : y₁ (eRem m).val = y₂ (eRem m).val :=
            congrArg (fun f : Fin (k - 1) ↪ {a : Fin N // a ∈ T} => (f m).val) h
          rwa [hm] at hmv
      · intro z _
        let f : Fin k → Fin N := fun j => if h : j = i then v else (z (eRem.symm ⟨j, h⟩)).val
        have hfinj : Function.Injective f := by
          intro j₁ j₂ h
          by_cases h1 : j₁ = i <;> by_cases h2 : j₂ = i
          · exact h1.trans h2.symm
          · dsimp only [f] at h; rw [dite_eq_left h1, dite_eq_right h2] at h
            exact absurd h.symm (Finset.mem_erase.mp (Finset.mem_sdiff.mp (z _).2).1).1
          · dsimp only [f] at h; rw [dite_eq_right h1, dite_eq_left h2] at h
            exact absurd h (Finset.mem_erase.mp (Finset.mem_sdiff.mp (z _).2).1).1
          · dsimp only [f] at h; rw [dite_eq_right h1, dite_eq_right h2] at h
            have hsub := eRem.symm.injective (z.injective (Subtype.ext h))
            exact congrArg Subtype.val hsub
        refine ⟨⟨f, hfinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f],
          Finset.disjoint_left.mpr fun a haA haImg => ?_⟩, ?_⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp haImg
          change f j ∈ A at haA; dsimp only [f] at haA
          split_ifs at haA with hji
          · exact hvA haA
          · exact (Finset.mem_sdiff.mp (z _).2).2 haA
        · refine DFunLike.ext _ _ fun m => Subtype.ext (by
            change f (eRem m).val = (z m).val
            dsimp only [f]
            rw [dite_eq_right (eRem m).2]
            simp)
    rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hTcard,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have hdesc : N.descFactorial k = N * (N - 1).descFactorial (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      have hN1 : N = (N - 1) + 1 := by omega
      have h := Nat.succ_descFactorial_succ (N - 1) (k - 1)
      rwa [← hN1, ← hk1] at h
    rw [hdesc, Nat.cast_mul, div_mul_eq_div_div_swap, div_eq_inv_mul (a := (((N - 1 - A.card).descFactorial (k - 1) : ℕ) : ℝ) / _)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNR.le)
    have hAN1 : A.card ≤ N - 1 := by
      have hsub : A ⊆ Finset.univ.erase v := fun a ha => Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ ha), Finset.mem_univ a⟩
      exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin])
    refine (descFactorial_div_le_pow (by omega : k - 1 ≤ N - 1) hAN1).trans ?_
    have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 1 - (A.card : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ Real.exp (-((A.card : ℝ) / (N : ℝ))) := by
      have hdiv : (A.card : ℝ) / (N : ℝ) ≤ (A.card : ℝ) / ((N - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN1_pos (Nat.cast_le.mpr (Nat.sub_le N 1))
      linarith [Real.add_one_le_exp (-((A.card : ℝ) / (N : ℝ)))]
    have hnn : 0 ≤ 1 - (A.card : ℝ) / ((N - 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr ((div_le_one hN1_pos).mpr (Nat.cast_le.mpr hAN1))
    calc (1 - (A.card : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (k - 1)
        ≤ (Real.exp (-((A.card : ℝ) / (N : ℝ)))) ^ (k - 1) := pow_le_pow_left₀ hnn h1 (k - 1)
      _ = Real.exp (-((k - 1 : ℕ) : ℝ) * (A.card : ℝ) / (N : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  -- Bound expected count for each `j ∈ Icc 1 N`
  have hcount_j : ∀ j ∈ Finset.Icc 1 N,
      EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
          if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) ≤
      12 * (1 + Real.log (k : ℝ)) * Real.exp (-(k : ℝ) * ((d₀ + j - 1 : ℕ) : ℝ) / (4 * (N : ℝ))) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    let d : ℕ := d₀ + j - 1
    have hd_eq : d + 1 = d₀ + j := by omega
    rw [← hd_eq]
    by_cases hdN : N ≤ d
    · -- Impossible for `retTime (gammaN N hN) y i ≥ d + 1 > N`!
      have hzero : ∀ π : G N, ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            (if isTail π y i ∧ d + 1 ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) = 0 := fun π => by
        rw [Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun i _ => ite_eq_right fun hc => by
          have hle : retTime (gammaN N hN) y i ≤ N :=
            (retTime_le_cycLen _ _ _).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
          omega, mul_zero]
      simp_rw [hzero, EN_const]; positivity
    · push Not at hdN
      -- Now `d < N`, so for any vertex `v`, the arc `{gammaN^1 v, ..., gammaN^{max r_v d} v}` has cardinality `max r_v d` and excludes `v`!
      have hper_π : ∀ π : G N,
          ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            (if isTail π y i ∧ d + 1 ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) ≤
          ∑ C ∈ cycles π, Real.exp (-(k : ℝ) * (d : ℝ) / (4 * (N : ℝ))) *
            min ((k : ℝ) * (C.card : ℝ) / (N : ℝ)) 6 := fun π => by
        let cs := layoutIntervals π
        have hsum_v : ∀ (y : Fin k ↪ Fin N) (i : Fin k),
            (if isTail π y i ∧ d + 1 ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) ≤
            ∑ r : Fin cs.length, ∑ v ∈ Finset.univ.filter (fun t : Fin N => blockIdx π t = r.val),
              (if y i = v ∧ Disjoint ((Finset.Icc 1 (max (prefixLen π (r.val + 1) - 1 - v.val) d)).image
                fun s => (gammaN N hN ^ s) v) (Finset.univ.image y) then (1 : ℝ) else 0) := fun y i => by
          by_cases hc : isTail π y i ∧ d + 1 ≤ retTime (gammaN N hN) y i
          · rw [ite_eq_left hc]
            let r : Fin cs.length := ⟨blockIdx π (y i), blockIdx_lt π (y i)⟩
            have hyi_mem : y i ∈ Finset.univ.filter (fun t : Fin N => blockIdx π t = r.val) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            have hdisj_i : Disjoint ((Finset.Icc 1 (max (prefixLen π (r.val + 1) - 1 - (y i).val) d)).image
                fun s => (gammaN N hN ^ s) (y i)) (Finset.univ.image y) := by
              refine Finset.disjoint_left.mpr fun z hzA hzy => ?_
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hzA
              obtain ⟨hs1, hsmax⟩ := Finset.mem_Icc.mp hs
              obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hzy
              by_cases hsd : s ≤ d
              · exact retTime_min (gammaN N hN) y i hs1 (by omega) ⟨j', hj'⟩
              · push Not at hsd
                have hsr' : s ≤ prefixLen π (blockIdx π (y i) + 1) - 1 - (y i).val := by
                  change s ≤ max (prefixLen π (blockIdx π (y i) + 1) - 1 - (y i).val) d at hsmax
                  omega
                have hbi := blockIdx_bounds π (y i)
                have hpref_le : prefixLen π (blockIdx π (y i) + 1) ≤ N :=
                  (prefixLen_mono π (show blockIdx π (y i) + 1 ≤ (layoutIntervals π).length from
                    Nat.succ_le_of_lt (blockIdx_lt π (y i)))).trans_eq (prefixLen_end π)
                have hleN : (y i).val + s < N := by omega
                have hval : ((gammaN N hN ^ s) (y i)).val = (y i).val + s := by
                  rw [gammaN_pow_apply hN, Nat.mod_eq_of_lt hleN]
                have hj'_val : (y j').val = (y i).val + s := by rw [hj', hval]
                have hj'_blk : blockIdx π (y j') = blockIdx π (y i) :=
                  blockIdx_unique π (y j') (by omega) (by omega)
                have := hc.1 j' hj'_blk; omega
            have hterm1 : (1 : ℝ) ≤
                (if y i = y i ∧ Disjoint ((Finset.Icc 1 (max (prefixLen π (r.val + 1) - 1 - (y i).val) d)).image
                  fun s => (gammaN N hN ^ s) (y i)) (Finset.univ.image y) then (1 : ℝ) else 0) := by
              rw [ite_eq_left ⟨rfl, hdisj_i⟩]
            refine hterm1.trans ((Finset.single_le_sum
              (f := fun v : Fin N => if y i = v ∧ Disjoint ((Finset.Icc 1 (max (prefixLen π (r.val + 1) - 1 - v.val) d)).image
                fun s => (gammaN N hN ^ s) v) (Finset.univ.image y) then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hyi_mem).trans ?_)
            exact Finset.single_le_sum
              (f := fun r' : Fin cs.length => ∑ v ∈ Finset.univ.filter (fun t : Fin N => blockIdx π t = r'.val),
                if y i = v ∧ Disjoint ((Finset.Icc 1 (max (prefixLen π (r'.val + 1) - 1 - v.val) d)).image
                  fun s => (gammaN N hN ^ s) v) (Finset.univ.image y) then (1 : ℝ) else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r)
          · rw [ite_eq_right hc]
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        -- Sum over `y` and `i`, swap sums, and apply `hcard_fixed_avoid`
        have hstep1 : ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            (if isTail π y i ∧ d + 1 ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) ≤
            ∑ r : Fin cs.length, ∑ v ∈ Finset.univ.filter (fun t : Fin N => blockIdx π t = r.val),
              ((k : ℝ) / (N : ℝ)) * Real.exp (-((k - 1 : ℕ) : ℝ) * ((max (prefixLen π (r.val + 1) - 1 - v.val) d : ℕ) : ℝ) / (N : ℝ)) := by
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ => hsum_v y i)
            (by positivity)).trans ?_
          -- Swap `∑ y, ∑ i` inside `∑ r, ∑ v`
          have hswap : ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
              ∑ r : Fin cs.length, ∑ v ∈ Finset.univ.filter (fun t : Fin N => blockIdx π t = r.val),
                (if y i = v ∧ Disjoint ((Finset.Icc 1 (max (prefixLen π (r.val + 1) - 1 - v.val) d)).image
                  fun s => (gammaN N hN ^ s) v) (Finset.univ.image y) then (1 : ℝ) else 0) =
              ∑ r : Fin cs.length, ∑ v ∈ Finset.univ.filter (fun t : Fin N => blockIdx π t = r.val),
                ∑ i : Fin k, ((Finset.univ.filter fun y : Fin k ↪ Fin N =>
                    y i = v ∧ Disjoint ((Finset.Icc 1 (max (prefixLen π (r.val + 1) - 1 - v.val) d)).image
                      fun s => (gammaN N hN ^ s) v) (Finset.univ.image y)).card : ℝ) /
                  (Fintype.card (Fin k ↪ Fin N) : ℝ) := by
            have h1 : ∀ y : Fin k ↪ Fin N, ∑ i : Fin k, ∑ r : Fin cs.length,
                  ∑ v ∈ Finset.univ.filter (fun t : Fin N => blockIdx π t = r.val),
                    (if y i = v ∧ Disjoint ((Finset.Icc 1 (max (prefixLen π (r.val + 1) - 1 - v.val) d)).image fun s => (gammaN N hN ^ s) v) (Finset.univ.image y) then (1 : ℝ) else 0) =
                ∑ r : Fin cs.length, ∑ v ∈ Finset.univ.filter (fun t : Fin N => blockIdx π t = r.val), ∑ i : Fin k,
                  (if y i = v ∧ Disjoint ((Finset.Icc 1 (max (prefixLen π (r.val + 1) - 1 - v.val) d)).image fun s => (gammaN N hN ^ s) v) (Finset.univ.image y) then (1 : ℝ) else 0) := fun y => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
            simp_rw [h1]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]
          rw [hswap]
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun v hv => ?_
          let rv : ℕ := prefixLen π (r.val + 1) - 1 - v.val
          let A : Finset (Fin N) := (Finset.Icc 1 (max rv d)).image fun s => (gammaN N hN ^ s) v
          have hrv_lt : rv < N := by
            have : prefixLen π (r.val + 1) ≤ N :=
              (prefixLen_mono π (Nat.succ_le_of_lt r.isLt)).trans_eq (prefixLen_end π)
            have hbv := blockIdx_bounds π v; rw [(Finset.mem_filter.mp hv).2] at hbv
            omega
          have hmax_lt : max rv d < N := max_lt hrv_lt hdN
          have hvA : v ∉ A := by
            intro hm; obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp hm
            obtain ⟨hs1, hsmax⟩ := Finset.mem_Icc.mp hs
            have hval := congrArg Fin.val hse
            rw [gammaN_pow_apply hN] at hval
            have hmod : (v.val + s) % N ≠ v.val := by
              by_cases hlt : v.val + s < N
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · have : v.val + s - N < N := by omega
                rw [show v.val + s = (v.val + s - N) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this]; omega
            exact hmod hval
          have hAcard : A.card = max rv d := by
            dsimp only [A]
            rw [Finset.card_image_of_injOn, Nat.card_Icc]; omega
            intro s₁ h1 s₂ h2 h
            obtain ⟨_, h1hi⟩ := Finset.mem_Icc.mp h1; obtain ⟨_, h2hi⟩ := Finset.mem_Icc.mp h2
            have hval := congrArg Fin.val h
            rw [gammaN_pow_apply hN, gammaN_pow_apply hN] at hval
            have hq : ∀ s, s < N → (v.val + s) % N = if v.val + s < N then v.val + s else v.val + s - N := fun s hs => by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · conv_lhs => rw [show v.val + s = (v.val + s - N) + N by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hq s₁ (by omega), hq s₂ (by omega)] at hval
            split_ifs at hval <;> omega
          have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcard_fixed_avoid i v A hvA
          rw [hAcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_i
          exact hsum_i.trans_eq (by ring)
        refine hstep1.trans ?_
        have hsum_cycles : ∑ C ∈ cycles π, Real.exp (-(k : ℝ) * (d : ℝ) / (4 * (N : ℝ))) *
              min ((k : ℝ) * (C.card : ℝ) / (N : ℝ)) 6 =
            ∑ r : Fin cs.length, Real.exp (-(k : ℝ) * (d : ℝ) / (4 * (N : ℝ))) *
              min ((k : ℝ) * (cs[r.val].card : ℝ) / (N : ℝ)) 6 := by
          have himg : cycles π = Finset.univ.image (fun r : Fin cs.length => cs[r.val]) := by
            ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun hC => by
              obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hC)
              exact ⟨⟨r, hr⟩, hre⟩,
              fun ⟨r, hr⟩ => hr ▸ Finset.mem_toList.mp (List.getElem_mem r.isLt)⟩
          rw [himg, Finset.sum_image (g := fun r : Fin cs.length => cs[r.val]) fun r₁ _ r₂ _ h =>
            Fin.ext ((List.Nodup.getElem_inj_iff (Finset.nodup_toList _)).mp h)]
        rw [hsum_cycles]
        refine Finset.sum_le_sum fun r _ => ?_
        -- Bound inner sum over `v` in block `r` (`rv = 0, ..., L_r - 1`) by BOTH `(k * L_r / N)` and `6`!
        let Lr := cs[r.val].card
        have hsucc : prefixLen π (r.val + 1) = prefixLen π r.val + Lr := prefixLen_succ π r.isLt
        have hblock_sum : ∑ v ∈ Finset.univ.filter (fun t : Fin N => blockIdx π t = r.val),
              ((k : ℝ) / (N : ℝ)) * Real.exp (-((k - 1 : ℕ) : ℝ) * ((max (prefixLen π (r.val + 1) - 1 - v.val) d : ℕ) : ℝ) / (N : ℝ)) ≤
            Real.exp (-(k : ℝ) * (d : ℝ) / (4 * (N : ℝ))) *
              (((k : ℝ) / (N : ℝ)) * ∑ q ∈ Finset.range Lr, (Real.exp (-(k : ℝ) / (4 * (N : ℝ)))) ^ q) := by
          have hbij_v : ∑ v ∈ Finset.univ.filter (fun t : Fin N => blockIdx π t = r.val),
                ((k : ℝ) / (N : ℝ)) * Real.exp (-((k - 1 : ℕ) : ℝ) * ((max (prefixLen π (r.val + 1) - 1 - v.val) d : ℕ) : ℝ) / (N : ℝ)) =
              ∑ q ∈ Finset.range Lr,
                ((k : ℝ) / (N : ℝ)) * Real.exp (-((k - 1 : ℕ) : ℝ) * ((max q d : ℕ) : ℝ) / (N : ℝ)) := by
            refine Finset.sum_bij (fun v _ => prefixLen π (r.val + 1) - 1 - v.val) ?_ ?_ ?_ ?_
            · intro v hv
              have hbv := blockIdx_bounds π v; rw [(Finset.mem_filter.mp hv).2] at hbv
              exact Finset.mem_range.mpr (by omega)
            · intro v₁ h1 v₂ h2 h
              have hb1 := blockIdx_bounds π v₁; rw [(Finset.mem_filter.mp h1).2] at hb1
              have hb2 := blockIdx_bounds π v₂; rw [(Finset.mem_filter.mp h2).2] at hb2
              exact Fin.ext (by omega)
            · intro q hq
              have hqL : q < Lr := Finset.mem_range.mp hq
              have hleN : prefixLen π (r.val + 1) ≤ N :=
                (prefixLen_mono π (Nat.succ_le_of_lt r.isLt)).trans_eq (prefixLen_end π)
              let v : Fin N := ⟨prefixLen π (r.val + 1) - 1 - q, by omega⟩
              refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                blockIdx_unique π v (by dsimp [v]; omega) (by dsimp [v]; omega)⟩,
                by dsimp [v]; omega⟩
            · intro _ _; rfl
          rw [hbij_v, ← mul_assoc, mul_comm (Real.exp (-(k : ℝ) * (d : ℝ) / (4 * (N : ℝ)))) ((k : ℝ) / (N : ℝ)),
            mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun q _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hkm1 : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          have hmax_avg : ((q : ℝ) + (d : ℝ)) / 2 ≤ ((max q d : ℕ) : ℝ) := by
            rw [Nat.cast_max]; linarith [le_max_left (q : ℝ) (d : ℝ), le_max_right (q : ℝ) (d : ℝ)]
          have hmul : (k : ℝ) * ((q : ℝ) + (d : ℝ)) / 4 ≤ ((k - 1 : ℕ) : ℝ) * ((max q d : ℕ) : ℝ) := by
            have := mul_le_mul hkm1 hmax_avg (by positivity) (by positivity)
            linarith
          have hdiv := div_le_div_of_nonneg_right hmul hNR.le
          linarith [show -(k : ℝ) * (d : ℝ) / (4 * (N : ℝ)) + (q : ℝ) * (-(k : ℝ) / (4 * (N : ℝ))) =
            -((k : ℝ) * ((q : ℝ) + (d : ℝ)) / 4 / (N : ℝ)) by ring,
            show -((k - 1 : ℕ) : ℝ) * ((max q d : ℕ) : ℝ) / (N : ℝ) =
            -(((k - 1 : ℕ) : ℝ) * ((max q d : ℕ) : ℝ) / (N : ℝ)) by ring]
        refine hblock_sum.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        refine le_min ?_ ?_
        · have h1 : ∑ q ∈ Finset.range Lr, (Real.exp (-(k : ℝ) / (4 * (N : ℝ)))) ^ q ≤ (Lr : ℝ) := by
            have hle1 : Real.exp (-(k : ℝ) / (4 * (N : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_div]; linarith [div_pos hkpos (by positivity : (0 : ℝ) < 4 * (N : ℝ))])
            exact (Finset.sum_le_sum fun q _ => pow_le_one₀ (Real.exp_pos _).le hle1).trans_eq (by simp)
          exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
        · -- Geometric sum `≤ 1 / (1 - exp(-u)) ≤ (1 + u) / u` with `u = k / (4 * N) ≤ 1 / 8`
          let u : ℝ := (k : ℝ) / (4 * (N : ℝ))
          have hu_pos : 0 < u := by positivity
          have hu_le : u ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2k
            linarith
          have hr1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)
          have hgeom : ∑ q ∈ Finset.range Lr, (Real.exp (-u)) ^ q ≤ (1 - Real.exp (-u))⁻¹ := by
            have h1 : (1 - Real.exp (-u)) * ∑ q ∈ Finset.range Lr, (Real.exp (-u)) ^ q = 1 - (Real.exp (-u)) ^ Lr := by
              induction Lr with
              | zero => simp
              | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
            rw [← one_div, le_div_iff₀ (sub_pos.mpr hr1), mul_comm, h1]
            linarith [pow_nonneg (Real.exp_pos (-u)).le Lr]
          have h1sub : (1 - Real.exp (-u))⁻¹ ≤ (1 + u) / u := by
            have hy : 1 + u ≤ Real.exp u := by simpa [add_comm] using Real.add_one_le_exp u
            rw [← one_div, div_le_div_iff₀ (sub_pos.mpr hr1) hu_pos]
            have heq : 1 - Real.exp (-u) = (Real.exp u - 1) / Real.exp u := by
              rw [Real.exp_neg]; field_simp [(Real.exp_pos u).ne']
            rw [heq, ← mul_div_assoc (1 + u), le_div_iff₀ (Real.exp_pos u)]
            nlinarith
          have h4 : ((k : ℝ) / (N : ℝ)) * ((1 + u) / u) = 4 * (1 + u) := by dsimp [u]; field_simp [hkpos.ne', hNR.ne']
          have heq_neg : -(k : ℝ) / (4 * (N : ℝ)) = -u := by dsimp [u]; ring
          rw [heq_neg]
          calc ((k : ℝ) / (N : ℝ)) * ∑ q ∈ Finset.range Lr, (Real.exp (-u)) ^ q
              ≤ ((k : ℝ) / (N : ℝ)) * ((1 + u) / u) := mul_le_mul_of_nonneg_left (hgeom.trans h1sub) (by positivity)
            _ = 4 * (1 + u) := h4
            _ ≤ 6 := by linarith
      refine (EN_mono hper_π).trans ?_
      rw [EN_sum_cycles N (fun L => Real.exp (-(k : ℝ) * (d : ℝ) / (4 * (N : ℝ))) * min ((k : ℝ) * (L : ℝ) / (N : ℝ)) 6)]
      have hfactor : ∑ L ∈ Finset.Icc 1 N, (Real.exp (-(k : ℝ) * (d : ℝ) / (4 * (N : ℝ))) *
            min ((k : ℝ) * (L : ℝ) / (N : ℝ)) 6) / (L : ℝ) =
          Real.exp (-(k : ℝ) * (d : ℝ) / (4 * (N : ℝ))) *
            ∑ L ∈ Finset.Icc 1 N, min ((k : ℝ) * (L : ℝ) / (N : ℝ)) 6 / (L : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun L _ => by ring
      rw [hfactor]
      -- Bound `∑ L ∈ Icc 1 N, min (k * L / N) 6 / L ≤ 12 * (1 + log k)`
      let L₀ : ℕ := N / k
      have hL₀_pos : 1 ≤ L₀ := by
        have := Nat.le_div_iff_mul_le (by omega : 0 < k) |>.mpr (by omega : 1 * k ≤ N); exact this
      have hL₀_leN : L₀ ≤ N := Nat.div_le_self N k
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 L₀ ∪ Finset.Icc (L₀ + 1) N := by
        ext L; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 L₀) (Finset.Icc (L₀ + 1) N) :=
        Finset.disjoint_left.mpr fun L h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      have hpart1 : ∑ L ∈ Finset.Icc 1 L₀, min ((k : ℝ) * (L : ℝ) / (N : ℝ)) 6 / (L : ℝ) ≤ 1 := by
        have hle : ∀ L ∈ Finset.Icc 1 L₀, min ((k : ℝ) * (L : ℝ) / (N : ℝ)) 6 / (L : ℝ) ≤ (k : ℝ) / (N : ℝ) := fun L hL => by
          have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hL).1
          exact (div_le_div_of_nonneg_right (min_le_left _ _) hLpos.le).trans_eq (by field_simp [hLpos.ne'])
        refine (Finset.sum_le_sum hle).trans ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_div_assoc', div_le_one hNR]
        exact_mod_cast Nat.div_mul_le_self N k
      have hpart2 : ∑ L ∈ Finset.Icc (L₀ + 1) N, min ((k : ℝ) * (L : ℝ) / (N : ℝ)) 6 / (L : ℝ) ≤ 6 * (1 + Real.log (k : ℝ)) := by
        have hle : ∀ L ∈ Finset.Icc (L₀ + 1) N, min ((k : ℝ) * (L : ℝ) / (N : ℝ)) 6 / (L : ℝ) ≤ 6 * (L : ℝ)⁻¹ := fun L hL => by
          have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hL).1; omega)
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hLpos.le)
        refine (Finset.sum_le_sum hle).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((harmonic_tail_le_log hL₀_pos hL₀_leN).trans ?_) (by norm_num)
        have hL₀_ge : (N : ℝ) / (2 * (k : ℝ)) ≤ (L₀ : ℝ) := by
          have h1 : N < (L₀ + 1) * k := by
            dsimp only [L₀]; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega : 0 < k)
          have h2 : (N : ℝ) ≤ ((L₀ : ℝ) + 1) * (k : ℝ) := by exact_mod_cast h1.le
          have h3 : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀_pos
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have hL₀posR : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr hL₀_pos
        have hNL : (N : ℝ) / (L₀ : ℝ) ≤ 2 * (k : ℝ) := by
          rw [div_le_iff₀ hL₀posR]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp hL₀_ge; linarith
        have h1 := Real.log_le_log (div_pos hNR hL₀posR) hNL
        rw [Real.log_mul (by norm_num) hkpos.ne'] at h1
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have htot : ∑ L ∈ Finset.Icc 1 N, min ((k : ℝ) * (L : ℝ) / (N : ℝ)) 6 / (L : ℝ) ≤ 12 * (1 + Real.log (k : ℝ)) := by
        rw [hsplit, Finset.sum_union hdisj]; linarith
      exact (mul_le_mul_of_nonneg_left htot (Real.exp_pos _).le).trans_eq (by
        rw [Nat.add_sub_cancel]; ring)
  -- Step 3: Sum over `j = 1..N`
  refine hlayer.trans ?_
  let u : ℝ := (k : ℝ) / (4 * (N : ℝ))
  have hu_pos : 0 < u := by positivity
  have hsum_j : ∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
        EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) ≤
      12 * (1 + Real.log (k : ℝ)) * Real.exp (1 - R / 4) * ((1 + u) / u ^ 2) := by
    have hpt : ∀ j ∈ Finset.Icc 1 N, (j : ℝ) *
        EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
          ∑ y : Fin k ↪ Fin N, ∑ i : Fin k,
            if isTail π y i ∧ d₀ + j ≤ retTime (gammaN N hN) y i then (1 : ℝ) else 0) ≤
        (12 * (1 + Real.log (k : ℝ)) * Real.exp (1 - R / 4)) * ((j : ℝ) * (Real.exp (-u)) ^ j) := fun j hj => by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 := mul_le_mul_of_nonneg_left (hcount_j j hj) (Nat.cast_nonneg j)
      refine h1.trans ?_
      have hd0_lo : R * (N : ℝ) / (k : ℝ) - 1 ≤ (d₀ : ℝ) := by
        linarith [Nat.lt_floor_add_one (R * (N : ℝ) / (k : ℝ))]
      have hexp_le : Real.exp (-(k : ℝ) * ((d₀ + j - 1 : ℕ) : ℝ) / (4 * (N : ℝ))) ≤
          Real.exp (1 - R / 4) * (Real.exp (-u)) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [Nat.cast_sub (by omega : 1 ≤ d₀ + j), Nat.cast_add, Nat.cast_one]
        have hku : (k : ℝ) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hNR (by norm_num)]
          have : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2k
          linarith
        have halg : -(k : ℝ) * ((d₀ : ℝ) + (j : ℝ) - 1) / (4 * (N : ℝ)) =
            -(k : ℝ) * ((d₀ : ℝ) - 1) / (4 * (N : ℝ)) + (j : ℝ) * (-u) := by dsimp [u]; ring
        rw [halg]
        have hterm : -(k : ℝ) * ((d₀ : ℝ) - 1) / (4 * (N : ℝ)) ≤ 1 - R / 4 := by
          have h2 : (k : ℝ) * ((d₀ : ℝ) - 1) ≥ R * (N : ℝ) - 2 * (k : ℝ) := by
            have := mul_le_mul_of_nonneg_left hd0_lo hkpos.le
            rw [mul_sub, mul_div_cancel₀ _ hkpos.ne'] at this; linarith
          have h3 : (k : ℝ) * ((d₀ : ℝ) - 1) / (4 * (N : ℝ)) ≥ R / 4 - (k : ℝ) / (2 * (N : ℝ)) := by
            rw [ge_iff_le, le_div_iff₀ (by positivity)]
            have : (R / 4 - (k : ℝ) / (2 * (N : ℝ))) * (4 * (N : ℝ)) = R * (N : ℝ) - 2 * (k : ℝ) := by
              field_simp [hNR.ne']; ring
            linarith
          have hneg : -(k : ℝ) * ((d₀ : ℝ) - 1) / (4 * (N : ℝ)) = -((k : ℝ) * ((d₀ : ℝ) - 1) / (4 * (N : ℝ))) := by ring
          have hhalf : (k : ℝ) / (2 * (N : ℝ)) = ((k : ℝ) / (N : ℝ)) / 2 := by ring
          linarith
        linarith
      calc (j : ℝ) * (12 * (1 + Real.log (k : ℝ)) * Real.exp (-(k : ℝ) * ((d₀ + j - 1 : ℕ) : ℝ) / (4 * (N : ℝ))))
          ≤ (j : ℝ) * (12 * (1 + Real.log (k : ℝ)) * (Real.exp (1 - R / 4) * (Real.exp (-u)) ^ j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (Nat.cast_nonneg j)
        _ = 12 * (1 + Real.log (k : ℝ)) * Real.exp (1 - R / 4) * ((j : ℝ) * (Real.exp (-u)) ^ j) := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_nat_mul_pow_le (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)) N).trans (exp_neg_div_one_sub_sq_le hu_pos)) (by positivity)
  have hcancel : (1 + Real.log (k : ℝ)) * Real.exp (1 - R / 4) = Real.exp 1 := by
    rw [Real.exp_sub, show R / 4 = Real.log (1 + Real.log (k : ℝ)) by dsimp [R]; ring,
      Real.exp_log (by linarith)]
    field_simp [(by linarith : (0 : ℝ) < 1 + Real.log (k : ℝ)).ne']
  have hratio : 2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ((1 + u) / u ^ 2) ≤ 40 := by
    have hu_le : u ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2k
      linarith
    have hsimpl : 2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ((1 + u) / u ^ 2) = 32 * (1 + u) := by
      dsimp [u]; field_simp [hkpos.ne', hNR.ne']; ring
    rw [hsimpl]; linarith
  calc 2 * ((k : ℝ) / (N : ℝ)) ^ 2 * _
      ≤ 2 * ((k : ℝ) / (N : ℝ)) ^ 2 * (12 * (1 + Real.log (k : ℝ)) * Real.exp (1 - R / 4) * ((1 + u) / u ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_j (by positivity)
    _ = (12 * ((1 + Real.log (k : ℝ)) * Real.exp (1 - R / 4))) * (2 * ((k : ℝ) / (N : ℝ)) ^ 2 * ((1 + u) / u ^ 2)) := by ring
    _ ≤ (12 * Real.exp 1) * 40 := by rw [hcancel]; exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ 640 * Real.exp 1 := by linarith [Real.exp_pos 1]

lemma P_hit_gt_le {k N : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    let m₀ : ℕ := Nat.floor (8 * Real.log (k : ℝ))
    EN (fun π : G N => ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
      ∑ y : Fin k ↪ Fin N, if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) ≤
      4 / (k : ℝ) ^ 4 := by
  intro m₀
  have hc_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin N) : ℝ) := Nat.cast_pos.mpr (card_emb_pos hkN)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  -- Markov's inequality on `2 ^ #{hit cycles}`
  have hmarkov : ∀ (π : G N) (y : Fin k ↪ Fin N),
      (if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) ≤
      ((2 : ℝ) ^ (m₀ + 1))⁻¹ * (2 : ℝ) ^ (((cycles (layoutPerm π)).filter fun C => (C ∩ Finset.univ.image y).Nonempty).card) := by
    intro π y
    rw [← card_isTail_eq_hit π y]
    split_ifs with hgt
    · have hpow : (2 : ℝ) ^ (m₀ + 1) ≤ (2 : ℝ) ^ (Finset.univ.filter (isTail π y)).card :=
        pow_le_pow_right₀ (by norm_num) hgt
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; exact hpow
    · positivity
  have hper_π : ∀ π : G N,
      ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N, (if m₀ < (Finset.univ.filter (isTail π y)).card then (1 : ℝ) else 0) ≤
      ((2 : ℝ) ^ (m₀ + 1))⁻¹ * (((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ x : Fin k ↪ Fin N, (2 : ℝ) ^ (((cycles π).filter fun C => (C ∩ Finset.univ.image x).Nonempty).card)) := fun π => by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hmarkov π y) (by positivity)).trans_eq ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ (((2 : ℝ) ^ (m₀ + 1))⁻¹), mul_assoc]
    congr 2
    -- Reindex `y ↦ y.trans (layout π).toEmbedding`
    let e : (Fin k ↪ Fin N) ≃ (Fin k ↪ Fin N) :=
      { toFun := fun y => y.trans (layout π).toEmbedding
        invFun := fun x => x.trans (layout π).symm.toEmbedding
        left_inv := fun y => by ext i; simp
        right_inv := fun x => by ext i; simp }
    refine Fintype.sum_equiv e _ _ fun y => ?_
    congr 1
    have hcyc : cycles (layoutPerm π) = (cycles π).image (fun C => C.image (layout π).symm) := by
      let σL : G N := (layout π)⁻¹
      have hσL : σL⁻¹ = layout π := inv_inv (layout π)
      change cycles (σL * π * layout π) = _
      rw [← hσL, cycles_conj]; rfl
    rw [hcyc]
    refine Finset.card_bij (fun C _ => C.image (layout π)) ?_ ?_ ?_
    · intro C hC
      obtain ⟨hCm, a, ha⟩ := Finset.mem_filter.mp hC
      obtain ⟨D, hDm, rfl⟩ := Finset.mem_image.mp hCm
      obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
      obtain ⟨b, hbD, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha2
      have himg : (D.image (layout π).symm).image (layout π) = D := by
        ext z; simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => by rw [← h]; simpa using hw,
          fun hz => ⟨(layout π).symm z, ⟨z, hz, rfl⟩, by simp⟩⟩
      rw [himg]
      have hbi : b = e y i := by have := congrArg (⇑(layout π)) hi; simpa [e] using this.symm
      exact Finset.mem_filter.mpr ⟨hDm, ⟨b, Finset.mem_inter.mpr ⟨hbD, hbi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩⟩
    · intro C₁ _ C₂ _ h
      ext a; constructor <;> intro ha
      · have : layout π a ∈ C₂.image (layout π) := h ▸ Finset.mem_image_of_mem _ ha
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← (layout π).injective hba]
      · have : layout π a ∈ C₁.image (layout π) := h.symm ▸ Finset.mem_image_of_mem _ ha
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← (layout π).injective hba]
    · intro D hD
      obtain ⟨hDm, b, hb⟩ := Finset.mem_filter.mp hD
      obtain ⟨hbD, hbx⟩ := Finset.mem_inter.mp hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hbx
      refine ⟨D.image (layout π).symm, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hDm,
        ⟨y i, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e y i, hbD, by simp [e]⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩⟩, ?_⟩
      ext z; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => by rw [← h]; simpa using hw,
        fun hz => ⟨(layout π).symm z, ⟨z, hz, rfl⟩, by simp⟩⟩
  refine (EN_mono hper_π).trans ?_
  rw [EN_smul, EN_smul]
  have hswap : EN (fun π : G N => ∑ x : Fin k ↪ Fin N,
        (2 : ℝ) ^ (((cycles π).filter fun C => (C ∩ Finset.univ.image x).Nonempty).card)) =
      ∑ x : Fin k ↪ Fin N, EN (fun π : G N =>
        (2 : ℝ) ^ (((cycles π).filter fun C => (C ∩ Finset.univ.image x).Nonempty).card)) := by
    simp only [EN, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [EN_two_pow_hit N k hkN, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hc_pos.ne']
  -- Show `((2 : ℝ) ^ (m₀ + 1))⁻¹ * (k + 1) ≤ 4 / k^4` using `m₀ + 1 > 8 * log k` and `log 2 > 5 / 8`
  have hlog2 : (5 / 8 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (5 / 8 : ℝ) < 2 := by
      have := Real.exp_bound (x := (5 / 8 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      rw [abs_le] at this
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
  have hm0_gt : 8 * Real.log (k : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hpow_ge : (k : ℝ) ^ 5 ≤ (2 : ℝ) ^ (m₀ + 1) := by
    have h1 : (5 : ℝ) * Real.log (k : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) * Real.log 2 := by nlinarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [show (5 : ℝ) * Real.log (k : ℝ) = ((5 : ℕ) : ℝ) * Real.log (k : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hkpos, Real.exp_nat_mul, Real.exp_log (by norm_num)] at h2
    exact h2
  rw [← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1_le : (k : ℝ) + 1 ≤ 4 * (k : ℝ) := by linarith
  calc ((k : ℝ) + 1) * (k : ℝ) ^ 4 ≤ (4 * (k : ℝ)) * (k : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right hk1_le (pow_nonneg hkpos.le 4)
    _ = 4 * (k : ℝ) ^ 5 := by ring
    _ ≤ 4 * (2 : ℝ) ^ (m₀ + 1) := mul_le_mul_of_nonneg_left hpow_ge (by norm_num)

end TothMixing
end
