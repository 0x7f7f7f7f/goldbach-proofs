import Mathlib
open Finset
namespace DigitalLayers
noncomputable section
variable {n : ℕ}
private def value (d : ℕ) (c : Finset (Fin n) → ℝ) (x : Finset (Fin n)) :=
  ∑ u ∈ x.powerset, if u.card ≤ d then c u else 0
private def quad (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) (c : Finset (Fin n) → ℝ) :=
  ∑ x ∈ s.powerset, W x.card * (value d c x)^2
private def Radial (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) :=
  ∀ b : ℕ → ℝ, quad s d W (fun u => b u.card) ≤ 0
private def Cross (W : ℕ → ℝ) := ∀ i j : ℕ, i ≤ j → 0 < W i → 0 ≤ W j

private theorem layers (s : Finset (Fin n)) (f : ℕ → ℝ) :
    (∑ x ∈ s.powerset, f x.card) =
    ∑ k ∈ range (s.card + 1), (s.card.choose k : ℝ) * f k := by
  rw [sum_powerset]
  refine sum_congr rfl (fun k hk => ?_)
  calc
    _ = ∑ _x ∈ powersetCard k s, f k :=
      sum_congr rfl fun x hx => congrArg f (mem_powersetCard.mp hx).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard]

private def poly (d : ℕ) (b : ℕ → ℝ) (k : ℕ) :=
  ∑ a ∈ range (k + 1), (k.choose a : ℝ) * (if a ≤ d then b a else 0)
private theorem radial_eq (s : Finset (Fin n)) (d : ℕ) (W b : ℕ → ℝ) :
    quad s d W (fun u => b u.card) =
    ∑ k ∈ range (s.card+1), (s.card.choose k : ℝ) * (W k * (poly d b k)^2) := by
  rw [← layers s (fun k => W k * (poly d b k)^2)]
  unfold quad
  refine sum_congr rfl fun x hx => ?_
  have h : value d (fun u => b u.card) x = poly d b x.card :=
    layers x (fun a => if a ≤ d then b a else 0)
  rw [h]

private theorem step_choose {m k : ℕ} (hk : k ≤ m) :
    ((m+1).choose (k+1) : ℝ) * (k+1 : ℝ) = (m.choose k : ℝ) * (m+1 : ℝ) := by
  have h : (m+1).choose (k+1) * (k+1) = m.choose k * (m+1) := by
    rw [Nat.choose_succ_succ, add_mul, Nat.choose_succ_right_eq, ← mul_add]
    congr 1
    omega
  exact_mod_cast h

private def raise (b : ℕ → ℝ) (k : ℕ) := (k : ℝ) * b (k-1)
private theorem raised (d k : ℕ) (b : ℕ → ℝ) :
    poly (d+1) (raise b) (k+1) = (k+1 : ℝ) * poly d b k := by
  unfold poly
  rw [sum_range_succ' _ (k+1)]
  simp only [raise, Nat.zero_le, ite_true, Nat.cast_zero, zero_mul, mul_zero, add_zero,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.add_le_add_iff_right]
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  by_cases h : a ≤ d
  · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, step_choose (Nat.le_of_lt_succ (mem_range.mp ha))]
    ring
  · simp [h]

-- 将上层的检验沿符号变化处比较到删去两个坐标的立方体。
private theorem compare {m : ℕ} {W u v : ℕ → ℝ}
    (hw : Cross W) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hrel : ∀ k ≤ m+1, v k * ((m : ℝ)+1-k) = u k * (k+1 : ℝ) * (m+2 : ℝ) * (m+1 : ℝ))
    (hz : u (m+1) = 0)
    (hh : ∑ k ∈ range (m+2), W (k+1) * v k ≤ 0) :
    ∑ k ∈ range (m+1), W (k+1) * u k ≤ 0 := by
  by_cases hp : ∃ j, j ≤ m ∧ 0 < W (j+1)
  · let j := Nat.find hp
    have hj : j ≤ m ∧ 0 < W (j+1) := Nat.find_spec hp
    let L := (j+1 : ℝ) * (m+2 : ℝ) * (m+1 : ℝ)
    let R := (m : ℝ)+1-j
    have hl : 0 < L := by unfold L; positivity
    have hr : 0 ≤ R := by
      have : (j : ℝ) ≤ m := by exact_mod_cast hj.1
      unfold R
      linarith
    have hbound : L * (∑ k ∈ range (m+2), W (k+1) * u k) ≤
        R * (∑ k ∈ range (m+2), W (k+1) * v k) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hsign : 0 ≤ W (k+1) * ((k : ℝ)-j) := by
        rcases le_or_gt j k with he|he
        · exact mul_nonneg (hw _ _ (Nat.add_le_add_right he 1) hj.2)
            (sub_nonneg.mpr (by exact_mod_cast he))
        · have hnot : W (k+1) ≤ 0 := le_of_not_gt fun h =>
            (Nat.find_min hp he) ⟨by omega, h⟩
          exact mul_nonneg_of_nonpos_of_nonpos hnot (sub_nonpos.mpr (by exact_mod_cast he.le))
      have hdiff : R * v k - L * u k =
          ((k : ℝ)-j) * (v k + u k * (m+2 : ℝ) * (m+1 : ℝ)) := by
        unfold R L
        linear_combination hrel k (Nat.le_of_lt_succ (mem_range.mp hk))
      have hpos := mul_nonneg hsign
        (add_nonneg (hv k) (mul_nonneg (mul_nonneg (hu k)
          (by positivity : 0 ≤ (m+2 : ℝ))) (by positivity : 0 ≤ (m+1 : ℝ))))
      rw [mul_assoc, ← hdiff] at hpos
      linarith only [hpos]
    have ht := hbound.trans (mul_nonpos_of_nonneg_of_nonpos hr hh)
    rw [sum_range_succ _ (m+1), hz, mul_zero, add_zero] at ht
    exact nonpos_of_mul_nonpos_right ht hl
  · exact sum_nonpos fun k hk => mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_gt fun h => hp ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),h⟩) (hu k)

private theorem reduce {s t : Finset (Fin n)} {d : ℕ} {W : ℕ → ℝ}
    (hs : s.card = t.card + 2) (hw : Cross W) (h : Radial s (d+1) W) :
    Radial t d (fun k => W (k+1)) := by
  intro b
  let m := t.card
  let u := fun k => (m.choose k : ℝ) * (poly d b k)^2
  let v := fun k => ((m+2).choose (k+1) : ℝ) * (k+1 : ℝ)^2 * (poly d b k)^2
  have hh : ∑ k ∈ range (m+2), W (k+1) * v k ≤ 0 := by
    apply le_trans _ (h (raise b))
    rw [radial_eq, hs, sum_range_succ' _ (t.card+2)]
    have hz : poly (d+1) (raise b) 0 = 0 := by simp [poly, raise]
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero, add_zero]
    refine le_of_eq (sum_congr rfl fun k hk => ?_)
    rw [raised]
    unfold v m
    ring
  have hr (k : ℕ) (hk : k ≤ m+1) :
      v k * ((m : ℝ)+1-k) = u k * (k+1 : ℝ) * (m+2 : ℝ) * (m+1 : ℝ) := by
    have h1 := step_choose hk
    push_cast at h1
    have h2 := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_succ_eq m k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one] at h2
    unfold v u
    linear_combination
      ((k:ℝ)+1) * (poly d b k)^2 * ((m:ℝ)+1-k) * h1 -
      ((k:ℝ)+1) * (poly d b k)^2 * ((m:ℝ)+2) * h2
  rw [radial_eq]
  refine le_trans ?_ (compare (m := m) (u := u) (v := v) hw
    (fun k => by unfold u; positivity) (fun k => by unfold v; positivity)
    hr (by simp [u]) hh)
  refine le_of_eq (sum_congr rfl fun k hk => ?_)
  unfold u m
  ring

private def balance (i j : Fin n) (c : Finset (Fin n) → ℝ) (u : Finset (Fin n)) :=
  if i ∈ u then
    if j ∈ u then c u else (c u + c (insert j (u.erase i))) / 2
  else if j ∈ u then (c (insert i (u.erase j)) + c u) / 2 else c u

private theorem four {i j : Fin n} {t : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t) (f : Finset (Fin n) → ℝ) :
    ∑ x ∈ (insert i (insert j t)).powerset, f x =
    ∑ x ∈ t.powerset, (f x + f (insert j x) + (f (insert i x) + f (insert i (insert j x)))) := by
  have hi' : i ∉ insert j t := by simp [hij,hi]
  rw [sum_powerset_insert hi' f, sum_powerset_insert hj, sum_powerset_insert hj,
      sum_add_distrib, sum_add_distrib, sum_add_distrib]

private theorem at_pair {i j : Fin n} {x : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ x) (hj : j ∉ x) (c : Finset (Fin n) → ℝ) :
    balance i j c x = c x ∧
    balance i j c (insert i x) = (c (insert i x) + c (insert j x)) / 2 ∧
    balance i j c (insert j x) = (c (insert i x) + c (insert j x)) / 2 ∧
    balance i j c (insert i (insert j x)) = c (insert i (insert j x)) := by
  simp [balance,hi,hj,hij,hij.symm]

private theorem expand_one {i : Fin n} {x : Finset (Fin n)} (hi : i ∉ x)
    (c : Finset (Fin n) → ℝ) (d : ℕ) :
    value (d+1) c (insert i x) = value (d+1) c x + value d (fun u => c (insert i u)) x := by
  unfold value
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have h : i ∉ u := fun e => hi (mem_powerset.mp hu e)
  simp [card_insert_of_notMem h]

private theorem balance_eval {i j : Fin n} {x : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ x) (hj : j ∉ x) (c : Finset (Fin n) → ℝ) (d : ℕ) :
    let w := value (d+1) (balance i j c)
    let v := value (d+1) c
    w x = v x ∧
    w (insert i x) = (v (insert i x) + v (insert j x)) / 2 ∧
    w (insert j x) = (v (insert i x) + v (insert j x)) / 2 ∧
    w (insert i (insert j x)) = v (insert i (insert j x)) := by
  dsimp only
  have hp (u) (hu : u ∈ x.powerset) :=
    at_pair hij (show i ∉ u from fun e => hi (mem_powerset.mp hu e))
      (fun e => hj (mem_powerset.mp hu e)) c
  have he : value (d+1) (balance i j c) x = value (d+1) c x := by
    unfold value
    exact sum_congr rfl fun u hu => by rw [(hp u hu).1]
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [expand_one hi, he, expand_one hi, expand_one hj]
    have h : value d (fun u => balance i j c (insert i u)) x =
        (value d (fun u => c (insert i u)) x + value d (fun u => c (insert j u)) x) / 2 := by
      unfold value
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun u hu => ?_
      dsimp only
      rw [(hp u hu).2.1]
      split <;> ring
    rw [h]
    ring
  · rw [expand_one hj, he, expand_one hi, expand_one hj]
    have h : value d (fun u => balance i j c (insert j u)) x =
        (value d (fun u => c (insert i u)) x + value d (fun u => c (insert j u)) x) / 2 := by
      unfold value
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun u hu => ?_
      dsimp only
      rw [(hp u hu).2.2.1]
      split <;> ring
    rw [h]
    ring
  · unfold value
    rw [four hij hi hj, four hij hi hj]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨h0,h1,h2,h3⟩ := hp u hu
    have ha : i ∉ u := fun e => hi (mem_powerset.mp hu e)
    have hb : j ∉ u := fun e => hj (mem_powerset.mp hu e)
    rw [h0,h1,h2,h3,card_insert_of_notMem ha,card_insert_of_notMem hb]
    by_cases ht : u.card+1 ≤ d+1 <;> simp only [ht,ite_true,ite_false]
    ring

private def energy (s : Finset (Fin n)) (W : ℕ → ℝ) (f : Finset (Fin n) → ℝ) :=
  ∑ x ∈ s.powerset, W x.card * (f x)^2

private theorem energy_gap {i j : Fin n} {t : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t) (W : ℕ → ℝ)
    (v w : Finset (Fin n) → ℝ)
    (he : ∀ x ⊆ t, w x = v x ∧
      w (insert i x) = (v (insert i x) + v (insert j x)) / 2 ∧
      w (insert j x) = (v (insert i x) + v (insert j x)) / 2 ∧
      w (insert i (insert j x)) = v (insert i (insert j x))) :
    energy (insert i (insert j t)) W v - energy (insert i (insert j t)) W w =
    (∑ x ∈ t.powerset, W (x.card+1) * (v (insert i x) - v (insert j x))^2) / 2 := by
  unfold energy
  rw [four hij hi hj, four hij hi hj, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun x hx => ?_
  have hu := mem_powerset.mp hx
  obtain ⟨h0,h1,h2,h3⟩ := he x hu
  rw [h0,h1,h2,h3,card_insert_of_notMem (show i ∉ x from fun e => hi (hu e)),
    card_insert_of_notMem (show j ∉ x from fun e => hj (hu e))]
  ring

private theorem quad_gap {i j : Fin n} {t : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t) (W : ℕ → ℝ)
    (d : ℕ) (c : Finset (Fin n) → ℝ) :
    quad (insert i (insert j t)) (d+1) W c -
    quad (insert i (insert j t)) (d+1) W (balance i j c) =
    quad t d (fun k => W (k+1)) (fun u => c (insert i u) - c (insert j u)) / 2 := by
  refine (energy_gap hij hi hj W (value (d+1) c) (value (d+1) (balance i j c))
    (fun x hx => balance_eval hij (fun e => hi (hx e)) (fun e => hj (hx e)) c d)).trans ?_
  unfold quad
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have hu := mem_powerset.mp hx
  have h : value (d+1) c (insert i x) - value (d+1) c (insert j x) =
      value d (fun u => c (insert i u) - c (insert j u)) x := by
    rw [expand_one (show i ∉ x from fun e => hi (hu e)),
        expand_one (show j ∉ x from fun e => hj (hu e)), add_sub_add_left_eq_sub]
    unfold value
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    split <;> simp
  rw [h]

private def EqualPairs (s : Finset (Fin n)) (b : Finset (Fin n) → ℝ) :=
  ∀ (i j : Fin n) (t : Finset (Fin n)), i ≠ j → i ∉ t → j ∉ t →
    s = insert i (insert j t) → ∀ x ⊆ t, b (insert i x) = b (insert j x)

private theorem by_card {s : Finset (Fin n)} {b : Finset (Fin n) → ℝ} (hp : EqualPairs s b)
    (u v : Finset (Fin n)) (hu : u ⊆ s) (hv : v ⊆ s) (hc : u.card = v.card) : b u = b v := by
  suffices h : ∀ m : ℕ, ∀ x ⊆ s, x.card = v.card → (x \ v).card ≤ m → b x = b v from
    h _ u hu hc le_rfl
  intro m
  induction m with
  | zero =>
    intro x hx he hz
    have hsub : x ⊆ v := by
      intro a ha
      by_contra hn
      have hpos := card_pos.mpr (show (x \ v).Nonempty from ⟨a,mem_sdiff.mpr ⟨ha,hn⟩⟩)
      omega
    rw [eq_of_subset_of_card_le hsub he.ge]
  | succ m ih =>
    intro x hx he hm
    by_cases heq : x = v
    · rw [heq]
    obtain ⟨i,hi,hin⟩ := Finset.not_subset.mp
      (show ¬ x ⊆ v from fun h => heq (eq_of_subset_of_card_le h he.ge))
    obtain ⟨j,hj,hjn⟩ := Finset.not_subset.mp
      (show ¬ v ⊆ x from fun h => heq (eq_of_subset_of_card_le h he.le).symm)
    have hij : i ≠ j := fun h => hin (h.symm ▸ hj)
    let t := (s.erase i).erase j
    have hs : s = insert i (insert j t) := by
      unfold t
      rw [insert_erase (mem_erase.mpr ⟨hij.symm,hv hj⟩),insert_erase (hx hi)]
    have hxj : j ∉ x.erase i := fun h => hjn (mem_erase.mp h).2
    have hxt : x.erase i ⊆ t := subset_erase.mpr
      ⟨subset_erase.mpr ⟨(erase_subset _ _).trans hx, notMem_erase _ _⟩,hxj⟩
    have hpair := hp i j t hij (by simp [t]) (by simp [t]) hs (x.erase i) hxt
    rw [insert_erase hi] at hpair
    refine hpair.trans (ih _ (insert_subset (hv hj) ((erase_subset i x).trans hx)) ?_ ?_)
    · rw [card_insert_of_notMem hxj, card_erase_add_one hi, he]
    · have hdiff : x.erase i \ v = (x \ v).erase i := by
        ext a
        simp [and_assoc]
      rw [insert_sdiff_of_mem _ hj, hdiff, card_erase_of_mem (mem_sdiff.mpr ⟨hi,hin⟩)]
      omega

private theorem represent {s : Finset (Fin n)} {b : Finset (Fin n) → ℝ}
    (hp : EqualPairs s b) : ∃ f : ℕ → ℝ, ∀ u ⊆ s, b u = f u.card := by
  have h (k : ℕ) : ∃ z : ℝ, ∀ u ⊆ s, u.card = k → b u = z := by
    by_cases hex : ∃ v ⊆ s, v.card = k
    · obtain ⟨v,hv,hk⟩ := hex
      exact ⟨b v, fun u hu he => by_card hp u v hu hv (he.trans hk.symm)⟩
    · exact ⟨0, fun u hu he => False.elim (hex ⟨u,hu,he⟩)⟩
  choose f hf using h
  exact ⟨f, fun u hu => hf u.card u hu rfl⟩

private def box (M : ℝ) : Set (Finset (Fin n) → ℝ) :=
  Set.Icc (fun _ => -M) (fun _ => M)
private theorem in_box {M : ℝ} {b : Finset (Fin n) → ℝ} (hb : b ∈ box M) (i j : Fin n) :
    balance i j b ∈ box M := by
  have hl (u) : -M ≤ b u := hb.1 u
  have hr (u) : b u ≤ M := hb.2 u
  have hl' (u v) : -M ≤ (b u + b v)/2 := by linarith [hl u,hl v]
  have hr' (u v) : (b u + b v)/2 ≤ M := by linarith [hr u,hr v]
  constructor
  · intro u
    change -M ≤ balance i j b u
    unfold balance
    split_ifs <;> first | apply hl | apply hl'
  · intro u
    change balance i j b u ≤ M
    unfold balance
    split_ifs <;> first | apply hr | apply hr'

private theorem best (s : Finset (Fin n)) (W : ℕ → ℝ) (d : ℕ) (c : Finset (Fin n) → ℝ) :
    ∃ b, quad s d W c ≤ quad s d W b ∧
      ∀ i j, quad s d W b ≤ quad s d W (balance i j b) →
        energy s (fun _ => 1) b ≤ energy s (fun _ => 1) (balance i j b) := by
  let M := ∑ u, |c u|
  let K := box M ∩ {b | quad s d W c ≤ quad s d W b}
  have hM (u) : |c u| ≤ M :=
    single_le_sum (f := fun x => |c x|) (fun _ _ => abs_nonneg _) (mem_univ u)
  have hc : c ∈ K := ⟨⟨fun u => (abs_le.mp (hM u)).1,fun u => (abs_le.mp (hM u)).2⟩, le_refl (quad s d W c)⟩
  have hq : Continuous (quad s d W) := by
    unfold quad
    apply continuous_finsetSum
    intro x hx
    refine continuous_const.mul (Continuous.pow (f := fun c => value d c x) ?_ 2)
    unfold value
    apply continuous_finsetSum
    intro u hu
    by_cases he : u.card ≤ d
    · simp only [he,ite_true]
      exact continuous_apply _
    · simp only [he,ite_false]
      exact continuous_const
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const hq)
  have hf : Continuous (energy s (fun _ => 1)) := by
    unfold energy
    apply continuous_finsetSum
    intro x hx
    exact continuous_const.mul ((continuous_apply x).pow 2)
  obtain ⟨b,hb,hmin⟩ := hk.exists_isMinOn ⟨c,hc⟩ hf.continuousOn
  have hbc : quad s d W c ≤ quad s d W b := hb.2
  exact ⟨b,hbc,fun i j hij => hmin ⟨in_box hb.1 i j,hbc.trans hij⟩⟩

private theorem force_eq {s : Finset (Fin n)} {W : ℕ → ℝ} {d : ℕ}
    {b : Finset (Fin n) → ℝ}
    (hmin : ∀ i j, quad s (d+1) W b ≤ quad s (d+1) W (balance i j b) →
      energy s (fun _ => 1) b ≤ energy s (fun _ => 1) (balance i j b))
    (hlow : ∀ t : Finset (Fin n), s.card = t.card+2 →
      ∀ c, quad t d (fun k => W (k+1)) c ≤ 0) : EqualPairs s b := by
  intro i j t hij hi hj hs x hx
  have hcard : s.card = t.card+2 := by
    rw [hs,card_insert_of_notMem (show i ∉ insert j t by simp [hij,hi]),card_insert_of_notMem hj]
  have hle : quad s (d+1) W b ≤ quad s (d+1) W (balance i j b) := by
    rw [← sub_nonpos,hs,quad_gap hij hi hj]
    exact div_nonpos_of_nonpos_of_nonneg (hlow t hcard _) (by norm_num)
  have hg := sub_nonpos.mpr (hmin i j hle)
  rw [hs,energy_gap hij hi hj _ b (balance i j b)
    (fun y hy => at_pair hij (fun e => hi (hy e)) (fun e => hj (hy e)) b)] at hg
  simp only [one_mul] at hg
  have hu := single_le_sum (f := fun y => (b (insert i y) - b (insert j y))^2)
    (fun _ _ => sq_nonneg _) (mem_powerset.mpr hx)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith only [hu,hg]) (sq_nonneg _)))

private theorem main (d : ℕ) (s : Finset (Fin n)) (W : ℕ → ℝ)
    (hw : Cross W) (hr : Radial s d W) (c : Finset (Fin n) → ℝ) : quad s d W c ≤ 0 := by
  induction d generalizing s W c with
  | zero =>
    apply le_trans _ (hr (fun _ => c ∅))
    unfold quad
    refine le_of_eq (sum_congr rfl fun x hx => ?_)
    have he : value 0 c x = value 0 (fun _ => c ∅) x := by
      unfold value
      refine sum_congr rfl fun u hu => ?_
      by_cases h : u.card ≤ 0
      · rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
      · simp [h]
    rw [he]
  | succ d ih =>
    obtain ⟨b,hbc,hmin⟩ := best s W (d+1) c
    have hp : EqualPairs s b := by
      apply force_eq hmin
      intro t ht a
      exact ih t (fun k => W (k+1))
        (fun i j h => hw _ _ (Nat.add_le_add_right h 1)) (reduce ht hw hr) a
    obtain ⟨f,hf⟩ := represent hp
    refine hbc.trans (le_trans ?_ (hr f))
    unfold quad
    refine le_of_eq (sum_congr rfl fun x hx => ?_)
    have he : value (d+1) b x = value (d+1) (fun u => f u.card) x := by
      unfold value
      refine sum_congr rfl fun u hu => ?_
      rw [hf u ((mem_powerset.mp hu).trans (mem_powerset.mp hx))]
    rw [he]
end
end DigitalLayers
open DigitalLayers

theorem Conjectures.Goldbach.DigitalSymmetricLayers :
  (by
  classical
  exact ∀ (n d : ℕ) (s : Finset (Fin n)) (w F : ℕ → ℝ) (A : ℝ),
    (∀ k, 0 ≤ w k) → Monotone F →
    let val := fun (c : Finset (Fin n) → ℝ) (x : Finset (Fin n)) =>
      ∑ u ∈ x.powerset, if u.card ≤ d then c u else 0
    let good := fun c => (∑ x ∈ s.powerset, w x.card * (F x.card - A) * (val c x)^2) ≤ 0
    ((∀ c : Finset (Fin n) → ℝ, good c) ↔
      (∀ b : ℕ → ℝ, good (fun u => b u.card)))) := by
  intro n d s w F A hw hF val good
  refine ⟨fun h b => h (fun u => b u.card), fun h c => ?_⟩
  have hc : Cross (fun k => w k * (F k - A)) := by
    intro i j hij hi
    have hpos : 0 < F i - A := by
      by_contra! he
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i) he)) hi
    exact mul_nonneg (hw j) (by linarith [hF hij])
  exact DigitalLayers.main d s _ hc h c
