import Conjectures.Erdos.P1020.Layer1

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- EMC.MomentsCount
section
open Finset
namespace EMC
noncomputable section
variable {α : Type*} [DecidableEq α]
theorem avg_subset (k : ℕ) {A s : Finset α} (hAs : A ⊆ s) (hk : k ≤ s.card) :
    avg (layer k s) (fun X => if A ⊆ X then (1:ℝ) else 0) =
      (k.descFactorial A.card : ℝ) / s.card.descFactorial A.card := by
  unfold avg layer
  by_cases h : A.card ≤ k
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_filter_powersetCard_subset A s k hAs h,
        card_powersetCard]
    have hp : (s.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have hq : (s.card.descFactorial A.card : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.descFactorial_pos.mpr (card_le_card hAs)).ne'
    apply (div_eq_div_iff hp hq).2
    norm_cast
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = A.card.factorial * (s.card.choose A.card * (s.card - A.card).choose (k - A.card)) := by ring
      _ = _ := by rw [← Nat.choose_mul h]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.cast_zero, zero_div]
    apply div_eq_zero_iff.2
    left
    refine sum_eq_zero fun X hX => ite_eq_right ?_
    intro hAX
    exact h (by simpa [(mem_powersetCard.1 hX).2] using (card_le_card hAX))
variable [Fintype α]
def inclusionProb (n k j : ℕ) : ℝ :=
  (k.descFactorial j : ℝ) / n.descFactorial j
theorem inclusionProb_one (n k : ℕ) : inclusionProb n k 1 = (k : ℝ) / n := by
  simp [inclusionProb]
theorem inclusionProb_diff {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    inclusionProb n k 1 - inclusionProb n k 2 = kap n k := by
  have h₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₂ : (0 : ℝ) < n := by linarith
  have h₃ : (0 : ℝ) < n-1 := by linarith
  rw [inclusionProb_one]
  simp only [inclusionProb, Nat.cast_descFactorial_two, kap]
  field_simp
  ring
theorem kap_pos_nat {n k : ℕ} (hk : 0 < k) (hn : k < n) : 0 < kap n k := by
  have h₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₂ : (k : ℝ) < n := by exact_mod_cast hn
  unfold kap
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr h₂))
    (mul_pos (by linarith) (sub_pos.mpr h₁))
theorem lin_as_sum (c : α → ℝ) (X : Finset α) :
    lin c X = ∑ i, c i * (if i ∈ X then (1:ℝ) else 0) := by
  simp [lin, mul_ite]
theorem avg_mul_lin_sum (k : ℕ) (G : Finset α → ℝ) (c : α → ℝ) :
    avg (layer k univ) (fun X => G X * lin c X) =
      ∑ i, c i * avg (layer k univ) (fun X => G X * (if i ∈ X then 1 else 0)) := by
  unfold avg
  simp_rw [lin_as_sum, mul_sum, ← mul_div_assoc]
  rw [sum_comm, ← sum_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun X _ => by ring
def subMoment (k r : ℕ) (c : α → ℝ) (A : Finset α) : ℝ :=
  avg (layer k univ) fun X => if A ⊆ X then lin c X ^ r else 0
theorem subMoment_empty (k r : ℕ) (c : α → ℝ) :
    subMoment k r c ∅ = avg (layer k univ) (fun X => lin c X ^ r) := by
  simp [subMoment]
theorem subMoment_zero {k : ℕ} (hk : k ≤ Fintype.card α) (c : α → ℝ) (A : Finset α) :
    subMoment k 0 c A = inclusionProb (Fintype.card α) k A.card := by
  simp only [subMoment, pow_zero, inclusionProb]
  simpa using (avg_subset k (subset_univ A) (by simpa using hk))
theorem subMoment_succ (k r : ℕ) (c : α → ℝ) (A : Finset α) :
    subMoment k (r+1) c A = ∑ i, c i * subMoment k r c (insert i A) := by
  have h := avg_mul_lin_sum k (fun X => if A ⊆ X then lin c X ^ r else 0) c
  simp only [ite_mul, zero_mul] at h
  simp only [subMoment, pow_succ]
  refine h.trans ?_
  refine sum_congr rfl fun i _ => ?_
  congr 1
  apply congrArg (avg (layer k univ))
  ext X
  simp [insert_subset_iff, mul_ite, and_comm, ite_and]
theorem subMoment_step (k r : ℕ) (c : α → ℝ) (A : Finset α) :
    subMoment k (r+1) c A = lin c A * subMoment k r c A +
      ∑ i ∈ univ \ A, c i * subMoment k r c (insert i A) := by
  rw [subMoment_succ, ← sum_sdiff (subset_univ A), add_comm]
  congr 1
  rw [lin, sum_mul]
  exact sum_congr rfl fun i hi => by rw [insert_eq_of_mem hi]
theorem sum_outside (f : α → ℝ) (A : Finset α) :
    ∑ i ∈ univ \ A, f i = (∑ i, f i) - ∑ i ∈ A, f i := by
  rw [eq_sub_iff_add_eq]
  exact sum_sdiff (subset_univ A)
theorem subMoment_one {k : ℕ} (hk : k ≤ Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) (A : Finset α) :
    subMoment k 1 c A = (inclusionProb (Fintype.card α) k A.card -
      inclusionProb (Fintype.card α) k (A.card + 1)) * lin c A := by
  rw [subMoment_step k 0, subMoment_zero hk]
  have h : (∑ i ∈ univ \ A, c i * subMoment k 0 c (insert i A)) =
      (∑ i ∈ univ \ A, c i) * inclusionProb (Fintype.card α) k (A.card+1) := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [subMoment_zero hk, card_insert_of_notMem (mem_sdiff.mp hi).2]
  rw [h, sum_outside, hc, lin]
  ring
end
end EMC
end

-- EMC.SwapAvg
section
namespace EMC
open Finset
variable {α : Type*} [DecidableEq α]
private theorem disj_layer (s A : Finset α) (l : ℕ) :
    layer l (s \ A) = (layer l s).filter (Disjoint A) := by
  ext B
  simp only [layer, mem_powersetCard, mem_filter, Finset.subset_iff, mem_sdiff,
    Finset.disjoint_left]
  grind
private theorem sum_disj_comm (s : Finset α) (k l : ℕ) (f : Finset α → Finset α → ℝ) :
    ∑ A ∈ layer k s, ∑ B ∈ layer l (s \ A), f A B =
    ∑ B ∈ layer l s, ∑ A ∈ layer k (s \ B), f A B := by
  simp_rw [disj_layer, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_congr rfl fun A _ => by simp only [disjoint_comm]
private theorem sum_disj_one (s : Finset α) (k l : ℕ) :
    ∑ A ∈ layer k s, ∑ _B ∈ layer l (s \ A), (1 : ℝ) =
      ((s.card - k).choose l : ℝ) * (s.card.choose k : ℝ) := by
  rw [mul_comm]
  refine trans (b := ∑ _A ∈ layer k s, ((s.card - k).choose l : ℝ)) ?_ ?_
  · refine sum_congr rfl fun A hA => ?_
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
    simp [layer, card_sdiff_of_subset hs, hc]
  simp [layer]
private theorem avg_disj_num (s : Finset α) (k l : ℕ) (f : Finset α → Finset α → ℝ) :
    (avg (layer k s) fun A => avg (layer l (s \ A)) (f A)) =
      (∑ A ∈ layer k s, ∑ B ∈ layer l (s \ A), f A B) /
        (((s.card - k).choose l : ℝ) * (s.card.choose k : ℝ)) := by
  rw [div_mul_eq_div_div]
  simp only [avg, layer, card_powersetCard]
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
  rw [card_sdiff_of_subset hs, hc]
theorem avg_disj_comm (s : Finset α) (k l : ℕ) (f : Finset α → Finset α → ℝ) :
    (avg (layer k s) fun A => avg (layer l (s \ A)) (f A)) =
    (avg (layer l s) fun B => avg (layer k (s \ B)) fun A => f A B) := by
  rw [avg_disj_num, avg_disj_num s l k (fun B A => f A B), sum_disj_comm,
    ← sum_disj_one s k l, sum_disj_comm s k l (fun _ _ => 1), sum_disj_one]
private theorem sum_as_avg {β : Type*} (S : Finset β) (f : β → ℝ) :
    ∑ b ∈ S, f b = (S.card : ℝ) * avg S f := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  rw [avg, mul_div_cancel₀ _ hc]
theorem avg_insert (s : Finset α) (x : α) (hx : x ∉ s) (k : ℕ) (hk : 1 ≤ k)
    (f : Finset α → ℝ) :
    avg (layer k (insert x s)) f =
      ((k : ℝ) / (s.card + 1)) * avg (layer (k-1) s) (fun A => f (insert x A)) +
      (1 - (k : ℝ) / (s.card + 1)) * avg (layer k s) f := by
  obtain _ | k := k
  · omega
  rw [Nat.succ_sub_one]
  by_cases h : k ≤ s.card
  · have hinj : Set.InjOn (insert x) (s.powersetCard k : Set (Finset α)) := by
      intro a ha b hb he
      have ha' : x ∉ a := fun h => hx ((mem_powersetCard.mp ha).1 h)
      have hb' : x ∉ b := fun h => hx ((mem_powersetCard.mp hb).1 h)
      simpa only [erase_insert ha', erase_insert hb'] using congrArg (fun t : Finset α => t.erase x) he
    have hd : Disjoint (s.powersetCard k.succ) ((s.powersetCard k).image (insert x)) := by
      refine disjoint_left.mpr fun A hA hm => ?_
      obtain ⟨B, _, rfl⟩ := mem_image.mp hm
      exact hx ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))
    have hden : (↑((s.card + 1).choose k.succ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero (Nat.succ_le_succ h)
    have hp : ((s.card.choose k) : ℝ) =
        ((s.card + 1).choose k.succ : ℝ) * (k.succ : ℝ) / (s.card + 1) := by
      rw [eq_div_iff (by positivity), mul_comm]
      exact_mod_cast Nat.add_one_mul_choose_eq s.card k
    have hq : ((s.card.choose k.succ) : ℝ) =
        ((s.card + 1).choose k.succ : ℝ) - (s.card.choose k : ℝ) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact_mod_cast (Nat.choose_succ_succ s.card k).symm
    unfold layer
    rw [avg, card_powersetCard, card_insert_of_notMem hx, powersetCard_succ_insert hx,
      sum_union hd, sum_image hinj, sum_as_avg, sum_as_avg, card_powersetCard, card_powersetCard,
      hq, hp, div_eq_iff hden]
    ring
  · have h₀ : (insert x s).card < k.succ := by rw [card_insert_of_notMem hx]; omega
    simp [layer, powersetCard_eq_empty.mpr h₀, powersetCard_eq_empty.mpr (show s.card < k by omega),
      powersetCard_eq_empty.mpr (show s.card < k.succ by omega), avg]
section
variable {β : Type*} {A : Finset β} {f g : β → ℝ}
theorem avg_const (h : A.Nonempty) (x : ℝ) : avg A (fun _ => x) = x := by
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  simp [avg, ha]
theorem avg_congr (h : ∀ x ∈ A, f x = g x) : avg A f = avg A g := by
  rw [avg, avg, sum_congr rfl h]
theorem avg_mono (h : ∀ x ∈ A, f x ≤ g x) : avg A f ≤ avg A g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)
theorem avg_add (A : Finset β) (f g : β → ℝ) :
    (avg A fun x => f x + g x) = avg A f + avg A g := by
  rw [avg, avg, avg, sum_add_distrib, add_div]
theorem avg_sub (A : Finset β) (f g : β → ℝ) :
    (avg A fun x => f x - g x) = avg A f - avg A g := by
  rw [avg, avg, avg, sum_sub_distrib, sub_div]
theorem avg_mul_left (A : Finset β) (c : ℝ) (f : β → ℝ) :
    (avg A fun x => c * f x) = c * avg A f := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]
theorem avg_mul_right (A : Finset β) (c : ℝ) (f : β → ℝ) :
    (avg A fun x => f x * c) = avg A f * c := by
  rw [avg, avg, ← sum_mul, div_mul_eq_mul_div]
end
theorem avg_disj_marginal (s : Finset α) (k l : ℕ) (h : k+l ≤ s.card) (f : Finset α → ℝ) :
    (avg (layer k s) fun A => avg (layer l (s \ A)) f) = avg (layer l s) f := by
  rw [avg_disj_comm s k l (fun _ => f)]
  refine avg_congr fun B hB => avg_const ?_ _
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
  apply powersetCard_nonempty.mpr
  rw [card_sdiff_of_subset hs, hc]
  omega
end EMC
end

-- EMC.SpectralK
section
open Finset
noncomputable section
namespace EMC.Spec
def ratio (k n j : ℕ) : ℝ := (k.descFactorial j : ℝ) / n.descFactorial j
def signed (k n j : ℕ) : ℝ := (-1:ℝ)^j * ratio k n j
variable {α : Type*} [DecidableEq α] {s B : Finset α} {k l j : ℕ}
    {f : Finset α → ℝ}
theorem dotK (s : Finset α) (k l : ℕ) (f g : Finset α → ℝ) :
    dot (layer l s) (K k s f) g = dot (layer k s) (K l s g) f := by
  have h := avg_disj_comm s l k (fun X Y => f Y * g X)
  simp only [avg_mul_right, avg_mul_left] at h
  simpa only [dot, K, mul_comm] using h
theorem Kinc (hl : l ≤ s.card - k) {X : Finset α} (hX : X ∈ layer k s) :
    K l s (inc B) X = ratio l (s.card - k) B.card * inc B (s \ X) := by
  have he := card_sdiff_of_subset (mem_powersetCard.mp hX).1
  rw [(mem_powersetCard.mp hX).2] at he
  by_cases h : B ⊆ s \ X
  · rw [show inc B (s \ X) = 1 from ite_eq_left h, mul_one, K]
    unfold inc ratio
    simpa only [he] using avg_subset l h (by omega)
  rw [show inc B (s \ X) = 0 from ite_eq_right h, mul_zero]
  unfold K avg
  rw [sum_eq_zero, zero_div]
  exact fun Y hY => ite_eq_right (fun hBY => h (hBY.trans (mem_powersetCard.mp hY).1))
theorem complement_inc (hB : B ⊆ s) (X : Finset α) :
    inc B (s \ X) = ∑ C ∈ B.powerset, (-1:ℝ)^C.card * inc C X := by
  have he : (B.powerset.filter fun C => C ⊆ X) = (B ∩ X).powerset := by
    ext C
    simp
  have he' : ((B ∩ X : Finset α) = ∅) ↔ B ⊆ s \ X := by
    simp [subset_sdiff, hB, disjoint_iff_inter_eq_empty]
  simp only [inc, mul_ite, mul_one, mul_zero, ← sum_filter, he, ← he']
  exact_mod_cast (sum_powerset_neg_one_pow_card (x := B ∩ X)).symm
theorem dot_sum {ι : Type*} (s : Finset ι) {β : Type*} (A : Finset β)
    (g : ι → β → ℝ) (h : β → ℝ) :
    dot A (fun X => ∑ i ∈ s, g i X) h = ∑ i ∈ s, dot A (g i) h := by
  simp only [dot, avg, sum_mul, ← sum_div]
  rw [sum_comm]
theorem Van.dotK_inc (hf : Van s k j f) (hl : l ≤ s.card-k) (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer l s) (K k s f) (inc B) =
      signed l (s.card-k) B.card * dot (layer k s) f (inc B) := by
  rw [dotK]
  have he : dot (layer k s) (K l s (inc B)) f =
      dot (layer k s) (fun X => ratio l (s.card-k) B.card *
        ∑ C ∈ B.powerset, (-1:ℝ)^C.card * inc C X) f := by
    exact avg_congr fun X hX => by rw [Kinc hl hX, complement_inc hB]
  rw [he, scale, dot_sum, sum_eq_single_of_mem B (mem_powerset_self B)]
  · rw [scale, comm _ (inc B), signed]
    ring
  intro C hC hn
  have h := mem_powerset.mp hC
  rw [scale, comm _ (inc C), hf C (h.trans hB) (by
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hn⟩)
    omega), mul_zero]
theorem Van.applyK (hf : Van s k j f) (hl : l ≤ s.card-k) : Van s l j (K k s f) := by
  intro B hB hc
  rw [hf.dotK_inc hl hB hc.le, hf _ hB hc, mul_zero]
theorem Van.centered (h : avg (layer k s) f = 0) : Van s k 1 f := by
  intro B hB hc
  have hb : B = ∅ := card_eq_zero.mp (by omega)
  simpa [dot, inc, hb] using h
theorem Van.lead {g : Finset α → ℝ} (hf : Van s k j f) (r : ℕ → ℝ)
    (h : ∀ B ⊆ s, B.card ≤ j → dot (layer k s) g (inc B) =
      r B.card * dot (layer k s) f (inc B)) : Van s k (j+1) (fun X => g X - r j * f X) := by
  intro B hB hc
  rw [sub, scale, h B hB (by omega)]
  rcases (Nat.le_of_lt_succ hc).eq_or_lt with he | he
  · rw [he, sub_self]
  rw [hf B hB he, mul_zero, mul_zero, sub_self]
end EMC.Spec
end
end

-- EMC.CertificateDefs
section
namespace EMC.Cert
noncomputable section
def a (k : ℝ) := (5*k+1)/(3*(3*k+1))
def ρ (k : ℝ) := k/(2*k+1)
def d (k : ℝ) := (k-1)/(2*k)
def t (k : ℝ) := d k * (k-2)/(2*k-1)
def v (k : ℝ) := a k * (1-a k)
def c (k : ℝ) := 1 - a k / ρ k
def M (k : ℝ) := 2*k/(3*k+1) - 1/6
def κ (k : ℝ) := k*(2*k+1)/((3*k+1)*(3*k))
def p₁ (k : ℝ) := k/(3*k+1)
def p₂ (k : ℝ) := p₁ k * (k-1)/(3*k)
def p₃ (k : ℝ) := p₂ k * (k-2)/(3*k-1)
def p₄ (k : ℝ) := p₃ k * (k-3)/(3*k-2)
def H3 (k : ℝ) := (p₁ k - 3*p₂ k + 2*p₃ k)/κ k
def H4 (k : ℝ) := (p₁ k - 7*p₂ k + 12*p₃ k - 6*p₄ k)/κ k
def H22 (k : ℝ) := 3*(p₂ k - 2*p₃ k + p₄ k)/(κ k)^2
def mLo (k : ℝ) := (2*ρ k*a k - (a k)^2*(2-ρ k))/(ρ k*(2+a k))
def mHi (k : ℝ) := a k + (1-3*a k)/(3*ρ k)
def wLo (k m : ℝ) := (m - a k*c k - t k*v k)/(1-t k)
def wHi (k m : ℝ) := (m - a k*c k + d k*v k)/(1+d k)
def B1 (k m : ℝ) :=
  (3*k)/((3*k+1)*ρ k)*(ρ k*(2+a k)*m + (a k)^2*(2-ρ k) - 2*ρ k*a k)
def B2 (k m w : ℝ) :=
  (c k)^2 + (t k-d k)*(m-a k*c k) + d k*t k*v k + (1-d k*t k-t k+d k)*w
def entry (k x₁ x₂ x₃ x₄ : ℝ) :=
  (if k < 4 then x₁ else if k < 8 then x₂ else if k < 20 then x₃ else x₄)/1000
def x (k : ℝ) := entry k 419 325 276 229
def b (k : ℝ) := entry k 37 52 61 68
def j (k : ℝ) := entry k 316 335 342 343
def ℓ (k : ℝ) := entry k 170 75 31 (-8)
def τ (k : ℝ) := entry k 3151 2779 2476 2301
def u (k : ℝ) := entry k 828 609 466 370
def C (k : ℝ) := entry k (-135) (-261) (-261) (-253)
def q (k : ℝ) := -2*x k/(1+(x k)^2)
def σ (k : ℝ) := (1-(x k)^2)/(1+(x k)^2)
def D (k : ℝ) := (j k)^2/(2*b k) - d k
def R (k : ℝ) := (1-q k)*(ℓ k+2*b k*τ k)+σ k*j k
def h (k : ℝ) := (C k - (1-q k)*(u k-b k*(τ k)^2) - q k*D k)/σ k
def P3 (k : ℝ) := 18*b k*(1+d k+3*ℓ k)*H3 k
def P4 (k : ℝ) := 81*(b k)^2*H4 k
def F (k m w : ℝ) :=
  B2 k m w + 2*u k*c k + (u k)^2 + a k*((D k)^2+(h k)^2-2*D k*u k)
    - 2*C k*m - 6*R k*d k*w + 9*(ℓ k)^2*w + 6*(1-D k)*ℓ k*w + 6*j k*h k*w
    + 18*b k*(c k+d k*a k+u k)*w + 81*(b k)^2*H22 k*w^2 + (P3 k*M k+P4 k*(M k)^2)*w
structure Signs (k : ℝ) : Prop where
  H4_neg : H4 k < 0
  H22_pos : 0 < H22 k
  b_pos : 0 < b k
  q_lt : q k < 1
  σ_pos : 0 < σ k
  R_pos : 0 < R k
  slope : 0 < P3 k + 2*P4 k*M k
  weightLo : 25*B1 k (mLo k) < 17*wLo k (mLo k)
  weightHi : 25*B1 k (mHi k) < 17*wLo k (mHi k)
  cornerLL : F k (mLo k) (wLo k (mLo k)) < 0
  cornerLH : F k (mLo k) (wHi k (mLo k)) < 0
  cornerHL : F k (mHi k) (wLo k (mHi k)) < 0
  cornerHH : F k (mHi k) (wHi k (mHi k)) < 0
end
end EMC.Cert
end

-- EMC.SpectralRatio
section
noncomputable section
namespace EMC.Spec
variable {k n j l : ℕ}
theorem ratio_nonneg (k n j : ℕ) : 0 ≤ ratio k n j := by
  unfold ratio
  positivity
theorem ratio_trans (k n : ℕ) (h : j ≤ l) :
    ratio k l j * ratio l n j = ratio k n j := by
  have hl : (l.descFactorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr h).ne'
  unfold ratio
  rw [div_mul_div_cancel₀ hl]
theorem ratio_step (k n j : ℕ) :
    ratio k n (j+1) = ((k-j:ℕ):ℝ) / (n-j:ℕ) * ratio k n j := by
  simp only [ratio, Nat.descFactorial_succ, Nat.cast_mul, div_mul_div_comm]
theorem ratio_antitone (h : k ≤ n) : Antitone (ratio k n) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [ratio_step]
  apply mul_le_of_le_one_left (ratio_nonneg _ _ _)
  by_cases hj : j < n
  · exact (div_le_one (by exact_mod_cast Nat.sub_pos_of_lt hj : (0:ℝ) < (n-j:ℕ))).mpr
      (by exact_mod_cast Nat.sub_le_sub_right h j)
  simp [Nat.sub_eq_zero_of_le (not_lt.mp hj)]
theorem ratio_one (k n : ℕ) : ratio k n 1 = k / (n:ℝ) := by simp [ratio]
theorem abs_signed (k n j : ℕ) : |signed k n j| = ratio k n j := by
  rw [signed, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (ratio_nonneg _ _ _)]
def alpha (k : ℕ) : ℝ := (k:ℝ)/(4*(2*k-1))
theorem mixed_signed (hk : 3 ≤ k) (hj : 1 ≤ j) :
    |signed k (2*k-1) j + alpha k| ≤ 3 * alpha k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 0 < 2*(k:ℝ) - 1 := by linarith
  have ha : 0 ≤ alpha k := by unfold alpha; positivity
  have r1 : ratio k (2*k-1) 1 = 4 * alpha k := by
    rw [ratio_one, alpha, Nat.cast_sub (by omega)]
    push_cast
    field_simp
  rcases hj.eq_or_lt with he | he
  · rw [← he, signed, r1, abs_le]
    constructor <;> linarith
  have r2 : ratio k (2*k-1) 2 = 2 * alpha k := by
    rw [ratio_step, r1, show 2*k-1-1 = 2*(k-1) by omega, Nat.cast_mul]
    have hp : (0:ℝ) < (k-1:ℕ) := by exact_mod_cast (show 0 < k-1 by omega)
    push_cast
    field_simp
    ring
  have ht : |signed k (2*k-1) j| ≤ 2 * alpha k := by
    rw [abs_signed, ← r2]
    exact ratio_antitone (by omega) he
  rw [abs_le] at ht ⊢
  constructor <;> linarith
def gain (k j : ℕ) : ℝ :=
  (signed k (2*k-1) j + alpha k)^2 * (ratio (2*k-1) (2*k) j * ratio (k-1) k j)
def betaSq (k : ℕ) : ℝ := (3*alpha k)^2 * (((k:ℝ)-1)*(2*k-1)/(2*k^2))
theorem gain_bound (hk : 3 ≤ k) (hj : 1 ≤ j) : gain k j ≤ betaSq k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h1 := ratio_antitone (k := 2*k-1) (n := 2*k) (by omega) hj
  have h2 := ratio_antitone (k := k-1) (n := k) (by omega) hj
  have h3 := mul_le_mul h1 h2 (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)
  have he : ratio (2*k-1) (2*k) 1 * ratio (k-1) k 1 =
      ((k:ℝ)-1)*(2*k-1)/(2*k^2) := by
    rw [ratio_one, ratio_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have hp : 0 < (k:ℝ) := by linarith
    field_simp
  rw [he] at h3
  exact mul_le_mul (sq_le_sq.mpr ((mixed_signed hk hj).trans (le_abs_self _))) h3
    (mul_nonneg (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)) (sq_nonneg _)
end EMC.Spec
end
end

-- Erdos1020General.ChordBand
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
def lo (r n : ℕ) : ℝ := ((r-1:ℕ):ℝ) / (n-1:ℕ)
def hi (r n : ℕ) : ℝ := lo r n * (((r-2:ℕ):ℝ) / (n-2:ℕ))
def mult (r n j : ℕ) : ℝ := (-1 / ratio r n 1) * signed r n j
def Band (a b R W Z : ℝ) : Prop :=
  -a * R ≤ W ∧ W ≤ b * R ∧ Z ≤ (b-a)*W + a*b*R
variable {α : Type*} [DecidableEq α] {s : Finset α} {r j n : ℕ} {f : Finset α → ℝ}
def op (r : ℕ) (s : Finset α) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  (-1 / ratio r (s.card-r) 1) * K r s f X
def Higher (s : Finset α) (r : ℕ) : Prop :=
  ∀ f, Van s r 2 f → Band (lo r (s.card-r)) (hi r (s.card-r))
    (dot (layer r s) f f) (dot (layer r s) (op r s f) f)
    (dot (layer r s) (op r s f) (op r s f))
theorem lo_nonneg (r n : ℕ) : 0 ≤ lo r n := by unfold lo; positivity
theorem hi_nonneg (r n : ℕ) : 0 ≤ hi r n :=
  mul_nonneg (lo_nonneg r n) (by positivity)
theorem ratio_pos (hr : 0 < r) (hn : r ≤ n) : 0 < ratio r n 1 := by
  rw [ratio_one]
  exact div_pos (by exact_mod_cast hr) (by exact_mod_cast hr.trans_le hn)
theorem hi_le_lo (hr : 3 ≤ r) (hn : r ≤ n) : hi r n ≤ lo r n := by
  refine mul_le_of_le_one_right (lo_nonneg r n) ?_
  exact (div_le_one (by exact_mod_cast (show 0 < n-2 by omega) :
    (0:ℝ) < (n-2:ℕ))).mpr (by exact_mod_cast Nat.sub_le_sub_right hn 2)
theorem mult_two (hr : 3 ≤ r) (hn : r ≤ n) : mult r n 2 = -lo r n := by
  have hp := ratio_pos (show 0 < r by omega) hn
  rw [mult, signed, ratio_step r n 1, lo]
  field_simp
theorem mult_three (hr : 3 ≤ r) (hn : r ≤ n) : mult r n 3 = hi r n := by
  rw [mult, signed, ratio_step r n 2, hi, ← neg_eq_iff_eq_neg.mpr (mult_two hr hn)]
  unfold mult signed
  ring
theorem mult_band (hr : 3 ≤ r) (hn : r ≤ n) (hj : 2 ≤ j) :
    -lo r n ≤ mult r n j ∧ mult r n j ≤ hi r n := by
  have h := hi_nonneg r n
  have h' := hi_le_lo hr hn
  rcases hj.eq_or_lt with he | he
  · rw [← he, mult_two hr hn]
    exact ⟨le_rfl, by linarith⟩
  have h₃ : |mult r n j| ≤ hi r n := by
    rw [← abs_of_nonneg h, ← mult_three hr hn]
    simp only [mult, abs_mul, abs_signed]
    exact mul_le_mul_of_nonneg_left (ratio_antitone hn he) (abs_nonneg _)
  have he' := abs_le.mp h₃
  exact ⟨(neg_le_neg h').trans he'.1, he'.2⟩
theorem symm_op (s : Finset α) (r : ℕ) (g h : Finset α → ℝ) :
    dot (layer r s) (op r s g) h = dot (layer r s) (op r s h) g := by
  unfold op
  rw [scale, scale, dotK]
theorem van_op (hs : 2*r ≤ s.card) (hf : Van s r j f) : Van s r j (op r s f) := by
  intro B hB hc
  unfold op
  rw [scale, hf.applyK (by omega : r ≤ s.card-r) B hB hc, mul_zero]
theorem op_inc (hs : 2*r ≤ s.card) (hf : Van s r j f)
    {B : Finset α} (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer r s) (op r s f) (inc B) =
      mult r (s.card-r) B.card * dot (layer r s) f (inc B) := by
  unfold op mult
  rw [scale, hf.dotK_inc (by omega) hB hc, mul_assoc]
theorem poly_psd (hs : 2*r ≤ s.card) (hf : Van s r j f) (a b c : ℝ)
    (eig : ∀ i, j ≤ i → i ≤ r →
      0 ≤ a + b * mult r (s.card-r) i + c * mult r (s.card-r) i ^ 2) :
    0 ≤ a * dot (layer r s) f f + b * dot (layer r s) (op r s f) f +
      c * dot (layer r s) (op r s f) (op r s f) := by
  let T := fun (g : Finset α → ℝ) X => a * g X + b * op r s g X + c * op r s (op r s g) X
  have e (g u : Finset α → ℝ) : dot (layer r s) (T g) u =
      a * dot (layer r s) g u + b * dot (layer r s) (op r s g) u +
        c * dot (layer r s) (op r s u) (op r s g) := by
    unfold T
    rw [add, add, scale, scale, scale, symm_op _ _ (op r s g)]
  rw [← e]
  refine psd T ?_ ?_ f hf
  · intro g u
    rw [e, e, comm _ g u, symm_op _ _ g, comm _ (op r s u) (op r s g)]
  intro i hi hir g hg
  refine ⟨_, eig i hi hir,
    hg.lead (fun d => a + b * mult r (s.card-r) d + c * mult r (s.card-r) d ^ 2) ?_⟩
  intro B hB hc
  unfold T
  rw [add, add, scale, scale, scale, op_inc hs (van_op hs hg) hB hc, op_inc hs hg hB hc]
  ring
theorem higher (hr : 3 ≤ r) (hs : 2*r ≤ s.card) : Higher s r := by
  intro g hg
  let a := lo r (s.card-r)
  let b := hi r (s.card-r)
  have h {i : ℕ} (hi : 2 ≤ i) := mult_band hr (show r ≤ s.card-r by omega) hi
  have h₁ := poly_psd hs hg a 1 0 (fun j hj _ => by
    unfold a
    linarith only [(h hj).1])
  have h₂ := poly_psd hs hg b (-1) 0 (fun j hj _ => by
    unfold b
    linarith only [(h hj).2])
  have h₃ := poly_psd hs hg (a*b) (b-a) (-1) (fun j hj _ => by
    obtain ⟨hl,hu⟩ := h hj
    unfold a b
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)])
  dsimp [a,b] at h₁ h₂ h₃
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩
theorem Band.inflate {a b R S W Z : ℝ} (hb : Band a b R W Z) (hl : 0 ≤ a) (hu : 0 ≤ b)
    (hrs : R ≤ S) : Band a b S W Z := by
  exact ⟨(mul_le_mul_of_nonpos_left hrs (neg_nonpos.mpr hl)).trans hb.1,
    hb.2.1.trans (mul_le_mul_of_nonneg_left hrs hu),
    hb.2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hrs (mul_nonneg hl hu)) _)⟩
end Erdos1020.Slice
end
end

-- EMC.SpectralMixed
section
open Finset
noncomputable section
namespace EMC
open Spec
variable {α : Type*} [DecidableEq α] {s B : Finset α} {k l j : ℕ}
namespace Spec
theorem K_compl (_hk : k ≤ s.card) (l : ℕ) (f : Finset α → ℝ)
    {X : Finset α} (hX : X ∈ layer k s) :
    K (s.card-k) s (K l s f) X = avg (layer l X) f := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hX
  have he : layer (s.card-k) (s \ X) = {s \ X} := by
    rw [← hc, ← card_sdiff_of_subset hs, layer, powersetCard_self]
  rw [K, he, avg, sum_singleton, card_singleton, Nat.cast_one, div_one, K, Finset.sdiff_sdiff_eq_self hs]
end Spec
theorem avg_inc_marginal (hk : k ≤ s.card) (hl : l ≤ k) (f : Finset α → ℝ) :
    (avg (layer k s) fun X => avg (layer l X) f) = avg (layer l s) f := by
  trans avg (layer k s) (K (s.card-k) s (K l s f))
  · exact avg_congr fun X hX => (K_compl hk l f hX).symm
  rw [show avg (layer k s) (K (s.card-k) s (K l s f)) = _ from
      avg_disj_marginal s k (s.card-k) (by omega) (K l s f)]
  exact avg_disj_marginal s (s.card-k) l (by omega) f
namespace Spec
def mix (k r : ℕ) (s : Finset α) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  K r s f X + alpha k * K (2*k-1) s (K r s f) X
theorem adj_mix (s : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    dot (layer (k-1) s) (mix k k s g) f =
    dot (layer k s) (mix k (k-1) s f) g := by
  unfold mix
  rw [add, scale, add, scale, dotK s k (k-1), dotK s (2*k-1) (k-1), dotK s (2*k-1) k,
    comm _ (K (k-1) s f) (K k s g)]
theorem lead_mix {r t : ℕ} (hk : 3 ≤ k) (hs : s.card = 3*k-1)
    (hr : r ≤ k) (ht : t ≤ k) (_hj : j ≤ k)
    {f : Finset α → ℝ} (hf : Van s r j f)
    (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer t s) (mix k r s f) (inc B) =
      (signed t (s.card-r) B.card + alpha k * (ratio t k B.card * ratio (2*k-1) (s.card-r) B.card)) *
        dot (layer r s) f (inc B) := by
  have hf' := hf.applyK (l := 2*k-1) (by omega)
  unfold mix
  rw [add, scale, hf.dotK_inc (by omega) hB hc, hf'.dotK_inc (by omega) hB hc,
    hf.dotK_inc (by omega) hB hc, show s.card - (2*k-1) = k by omega]
  rw [← mul_assoc (signed _ _ _), signed, signed, signed,
    mul_mul_mul_comm ((-1:ℝ)^B.card) (ratio t k _), ← mul_pow, neg_one_mul, neg_neg, one_pow]
  ring
theorem ratio_self (h : j ≤ k) : ratio k k j = 1 :=
  div_self (by exact_mod_cast (Nat.descFactorial_pos.mpr h).ne')
theorem mix_gain (hk : 3 ≤ k) (hs : s.card = 3*k-1) (hj : j ≤ k-1)
    {f : Finset α → ℝ} (hf : Van s (k-1) j f) (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer (k-1) s) (mix k k s (mix k (k-1) s f)) (inc B) =
      gain k B.card * dot (layer (k-1) s) f (inc B) := by
  have h : Van s k j (mix k (k-1) s f) := by
    intro C hC hd
    rw [lead_mix hk hs (by omega) le_rfl (by omega) hf hC hd.le, hf C hC hd, mul_zero]
  rw [lead_mix hk hs le_rfl (by omega) (by omega) h hB hc,
    lead_mix hk hs (by omega) le_rfl (by omega) hf hB hc,
    show s.card - k = 2*k-1 by omega, show s.card - (k-1) = 2*k by omega,
    ratio_self (show B.card ≤ k by omega), ratio_self (show B.card ≤ 2*k-1 by omega)]
  unfold gain signed
  rw [← ratio_trans (k-1) (2*k-1) (show B.card ≤ k by omega),
    ← ratio_trans k (2*k) (show B.card ≤ 2*k-1 by omega)]
  ring
theorem mix_psd (hk : 3 ≤ k) (hs : s.card = 3*k-1) (f : Finset α → ℝ)
    (hf : avg (layer (k-1) s) f = 0) :
    dot (layer k s) (mix k (k-1) s f) (mix k (k-1) s f) ≤
      betaSq k * dot (layer (k-1) s) f f := by
  let T := fun g X => betaSq k * g X - mix k k s (mix k (k-1) s g) X
  have he (g h : Finset α → ℝ) :
      dot (layer (k-1) s) (T g) h = betaSq k * dot (layer (k-1) s) g h -
        dot (layer k s) (mix k (k-1) s h) (mix k (k-1) s g) := by
    unfold T
    rw [sub, scale, adj_mix]
  rw [← sub_nonneg, ← he]
  refine psd T ?_ ?_ f (Van.centered hf)
  · intro g h
    rw [he, he, comm _ g h, comm (layer k s)]
  intro j hj hj' g hg
  refine ⟨_, sub_nonneg.mpr (gain_bound hk hj), hg.lead (fun i => betaSq k - gain k i) ?_⟩
  intro B hB hc
  unfold T
  rw [sub, scale, mix_gain hk hs hj' hg hB hc, sub_mul]
end Spec
theorem mixed_bound (hk : 3 ≤ k) (hs : s.card = 3*k - 1)
    (f : Finset α → ℝ) (hf : avg (layer (k-1) s) f = 0) :
    avg (layer k s) (fun X => (avg (layer (k-1) (s \ X)) f +
      ((k:ℝ)/(4*(2*k-1))) * avg (layer (k-1) X) f)^2) ≤
      (3*((k:ℝ)/(4*(2*k-1))))^2 * (((k:ℝ)-1)*(2*k-1)/(2*k^2)) *
        avg (layer (k-1) s) (fun X => f X ^ 2) := by
  simp only [sq]
  have h := mix_psd hk hs f hf
  unfold betaSq at h
  simp only [sq] at h
  refine le_trans (le_of_eq ?_) h
  apply avg_congr
  intro X hX
  have he := K_compl (show k ≤ s.card by omega) (k-1) f hX
  rw [show s.card-k = 2*k-1 by omega] at he
  unfold mix
  rw [he]
  rfl
end EMC
end
end

-- Erdos1020General.ChordNested
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {α : Type*} [DecidableEq α] {s : Finset α} {r t d : ℕ} {f : Finset α → ℝ}
def factor (n r t d : ℕ) := ratio r (n-t) d * ratio t (n-r) d
def CrossBound (s : Finset α) (r t d : ℕ) : Prop :=
  ∀ f, Van s r d f → dot (layer t s) (K r s f) (K r s f) ≤
    factor s.card r t d * dot (layer r s) f f
def nested (t : ℕ) (f : Finset α → ℝ) (X : Finset α) := avg (layer t X) f
def NestedBound (s : Finset α) (r t d : ℕ) : Prop :=
  ∀ f, Van s t d f → dot (layer r s) (nested t f) (nested t f) ≤
    (ratio t r d * ratio (s.card-r) (s.card-t) d) * dot (layer t s) f f
theorem factor_anti {n : ℕ} (h : r+t ≤ n) : Antitone (factor n r t) := by
  intro i j hij
  exact mul_le_mul (ratio_antitone (show r ≤ n-t by omega) hij)
    (ratio_antitone (show t ≤ n-r by omega) hij) (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)
theorem cross_bound (h : r+t ≤ s.card) (d : ℕ) : CrossBound s r t d := by
  let c := factor s.card r t d
  let T := fun (g : Finset α → ℝ) X => c * g X - K t s (K r s g) X
  have E (g u : Finset α → ℝ) : dot (layer r s) (T g) u =
      c * dot (layer r s) g u - dot (layer t s) (K r s u) (K r s g) := by
    unfold T
    rw [sub, scale, dotK]
  intro f hf
  rw [← sub_nonneg]
  change 0 ≤ c * _ - _
  rw [← E]
  refine psd T ?_ ?_ f hf
  · intro g u
    rw [E, E, comm _ g u, comm (layer t s)]
  intro j hj _ g hg
  refine ⟨_, sub_nonneg.mpr (factor_anti h hj),
    hg.lead (fun i => c - factor s.card r t i) ?_⟩
  intro B hB hc
  unfold T factor
  rw [sub, scale, (hg.applyK (l := t) (by omega)).dotK_inc (by omega) hB hc,
    hg.dotK_inc (by omega) hB hc, ← mul_assoc (signed _ _ _), signed, signed,
    mul_mul_mul_comm ((-1:ℝ)^B.card) (ratio _ _ _), ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul, sub_mul]
theorem cross_contract (h : r+t ≤ s.card) (f : Finset α → ℝ) :
    dot (layer t s) (K r s f) (K r s f) ≤ dot (layer r s) f f := by
  have hf : Van s r 0 f := fun _ _ e => False.elim (Nat.not_lt_zero _ e)
  simpa [factor, ratio] using cross_bound h 0 f hf
theorem nested_bound (ht : t ≤ r) (hr : r ≤ s.card) (d : ℕ) : NestedBound s r t d := by
  intro f hf
  have e : dot (layer r s) (nested t f) (nested t f) =
      dot (layer r s) (K (s.card-r) s (K t s f)) (K (s.card-r) s (K t s f)) := by
    exact avg_congr fun X hX => by rw [K_compl hr t f hX]; rfl
  rw [e]
  apply le_trans (cross_contract (show (s.card-r)+r ≤ s.card by omega) _)
  have he := cross_bound (show t+(s.card-r) ≤ s.card by omega) d f hf
  rw [factor, Nat.sub_sub_self hr] at he
  exact he
theorem nested_variance (ht : t ≤ r) (hr : r ≤ s.card) (f : Finset α → ℝ) :
    let a := avg (layer t s) f
    avg (layer r s) (fun X => (nested t f X - a)^2) ≤
      ((t:ℝ)/r * (((s.card-r:ℕ):ℝ)/(s.card-t:ℕ))) *
      avg (layer t s) (fun X => (f X - a)^2) := by
  intro a
  let g X := f X - a
  have hg : Van s t 1 g := Van.centered (by
    rw [show g = _ from rfl, avg_sub, avg_const (powersetCard_nonempty.mpr (ht.trans hr))]
    exact sub_self _)
  have he := nested_bound ht hr 1 g hg
  rw [ratio_one, ratio_one] at he
  simp only [sq]
  apply le_trans (le_of_eq ?_) he
  apply avg_congr
  intro X hX
  have hc : t ≤ X.card := (mem_powersetCard.mp hX).2.symm ▸ ht
  unfold nested g
  rw [avg_sub, avg_const (powersetCard_nonempty.mpr hc)]
end Erdos1020.Slice
end
end

-- EMC.SpectralResidual
section
open Finset
noncomputable section
namespace EMC.Spec
open Cert
variable {k j : ℕ}
def eig (k j : ℕ) : ℝ := (-1 / ρ k) * signed k (2*k+1) j
theorem eig_two (hk : 3 ≤ k) : eig k 2 = -d k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  rw [eig, signed, ratio_step, ratio_one, Nat.cast_sub (by omega), Nat.add_sub_cancel]
  unfold d ρ
  push_cast
  field_simp
theorem eig_bound (hk : 3 ≤ k) (hj : 2 ≤ j) :
    -d k ≤ eig k j ∧ eig k j ≤ t k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hd : 0 ≤ d k := by
    unfold d
    have : 0 ≤ (k:ℝ) - 1 := by linarith
    positivity
  have ht : 0 ≤ t k := by
    unfold t
    exact div_nonneg (mul_nonneg hd (by linarith)) (by linarith)
  have htd : t k ≤ d k := by
    rw [t, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hd
  rcases hj.eq_or_lt with he | he
  · rw [← he, eig_two hk]
    constructor <;> linarith
  have e3 : eig k 3 = t k := by
    rw [eig, signed, ratio_step, show 2*k+1-2 = 2*k-1 by omega, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    have h2 := eig_two hk
    rw [eig, signed] at h2
    unfold t
    have ht' : d k = -((-1 / ρ k) * ((-1:ℝ)^2 * ratio k (2*k+1) 2)) := by linarith
    rw [ht']
    ring
  have hh : |eig k j| ≤ t k := by
    rw [← e3, ← abs_of_nonneg (show 0 ≤ eig k 3 by rw [e3]; exact ht)]
    simp only [eig, abs_mul, abs_signed]
    exact mul_le_mul_of_nonneg_left (ratio_antitone (by omega) he) (abs_nonneg _)
  rw [abs_le] at hh
  constructor <;> linarith
variable {α : Type*} [DecidableEq α] {s B : Finset α} {f : Finset α → ℝ}
def T (k : ℕ) (s : Finset α) (g : Finset α → ℝ) (X : Finset α) :=
  (-1 / ρ k) * K k s g X
theorem symmT (s : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    dot (layer k s) (T k s f) g = dot (layer k s) (T k s g) f := by
  unfold T
  rw [scale, scale, dotK]
theorem Van.applyT (hf : Van s k j f) (hs : s.card = 3*k+1) :
    Van s k j (T k s f) := by
  intro B hB hc
  unfold T
  rw [scale, hf.applyK (by omega : k ≤ s.card-k) B hB hc, mul_zero]
theorem Van.dotT_inc (hf : Van s k j f) (hs : s.card = 3*k+1) (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer k s) (T k s f) (inc B) = eig k B.card * dot (layer k s) f (inc B) := by
  unfold T
  rw [scale, hf.dotK_inc (by omega) hB hc, show s.card-k = 2*k+1 by omega, ← mul_assoc]
  rfl
theorem residual_psd (hs : s.card = 3*k+1) (hf : Van s k 2 f) (x y z : ℝ)
    (h : ∀ j, 2 ≤ j → 0 ≤ x + y * eig k j + z * (eig k j)^2) :
    0 ≤ x * dot (layer k s) f f + y * dot (layer k s) (T k s f) f +
      z * dot (layer k s) (T k s f) (T k s f) := by
  let P := fun (g : Finset α → ℝ) X => x * g X + y * T k s g X + z * T k s (T k s g) X
  have he (g u : Finset α → ℝ) :
      dot (layer k s) (P g) u = x * dot (layer k s) g u +
        y * dot (layer k s) (T k s g) u + z * dot (layer k s) (T k s u) (T k s g) := by
    unfold P
    rw [add, add, scale, scale, scale, symmT _ _ (T k s g)]
  rw [← he]
  refine psd P ?_ ?_ f hf
  · intro g u
    rw [he, he, comm _ g u, symmT _ _ g, comm _ (T k s u) (T k s g)]
  intro i hi _ g hg
  refine ⟨_, h i hi, hg.lead (fun j => x + y * eig k j + z * (eig k j)^2) ?_⟩
  intro B hB hc
  unfold P
  rw [add, add, scale, scale, scale, (hg.applyT hs).dotT_inc hs hB hc, hg.dotT_inc hs hB hc]
  ring
theorem residual_bounds (hk : 3 ≤ k) (hs : s.card = 3*k+1) (hf : Van s k 2 f) :
    -d k * dot (layer k s) f f ≤ dot (layer k s) (T k s f) f ∧
    dot (layer k s) (T k s f) f ≤ t k * dot (layer k s) f f ∧
    dot (layer k s) (T k s f) (T k s f) ≤
      (t k - d k) * dot (layer k s) (T k s f) f + d k * t k * dot (layer k s) f f := by
  have h₁ := residual_psd hs hf (d k) 1 0 (fun j hj => by linarith [(eig_bound hk hj).1])
  have h₂ := residual_psd hs hf (t k) (-1) 0 (fun j hj => by linarith [(eig_bound hk hj).2])
  have h₃ := residual_psd hs hf (d k * t k) (t k - d k) (-1) (fun j hj => by
    obtain ⟨l,u⟩ := eig_bound hk hj
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)])
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩
theorem residual_quadratic (hk : 3 ≤ k) (hs : s.card = 3*k+1) (hf : Van s k 2 f) :
    Van s k 3 (fun X => T k s f X - (-d k) * f X) := by
  rw [← eig_two hk]
  exact hf.lead (eig k) (fun _ => hf.dotT_inc hs)
end EMC.Spec
end
end

-- EMC.MomentsProj
section
open Finset
namespace EMC
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]
theorem sum_coeff (k : ℕ) (G : Finset α → ℝ) : ∑ i, coeff k G i = 0 := by
  cases isEmpty_or_nonempty α with
  | inl h => simp
  | inr h =>
    have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hX : ∀ X ∈ layer k (univ : Finset α),
        ∑ i, G X * (if i ∈ X then (1:ℝ) else 0) = G X * k := by
      intro X hX
      rw [← mul_sum]
      simp [(mem_powersetCard.mp hX).2]
    simp only [coeff, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, avg]
    rw [sum_comm, sum_congr rfl hX, ← sum_mul]
    rw [← mul_assoc (Fintype.card α : ℝ), mul_div_cancel₀ _ hn]
    ring
theorem avg_lin {k : ℕ} (hn : k ≤ Fintype.card α) {c : α → ℝ} (hc : ∑ i, c i = 0) :
    avg (layer k univ) (lin c) = 0 := by
  simpa [subMoment_empty, show lin c ∅ = 0 by simp [lin]] using subMoment_one hn hc ∅
theorem avg_coord {k : ℕ} (hn : k ≤ Fintype.card α) (i : α) :
    avg (layer k univ) (fun X => if i ∈ X then (1:ℝ) else 0) =
      (k:ℝ) / Fintype.card α := by
  simpa using avg_subset k (subset_univ {i}) (by simpa using hn)
theorem avg_lin_coord {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) (i : α) :
    avg (layer k univ) (fun X => lin c X * (if i ∈ X then 1 else 0)) =
      kap (Fintype.card α) k * c i := by
  simpa [subMoment, lin, mul_ite, inclusionProb_diff hk hn] using subMoment_one hn.le hc {i}
theorem avg_lin_sq {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) :
    avg (layer k univ) (fun X => lin c X ^ 2) =
      kap (Fintype.card α) k * ∑ i, c i ^ 2 := by
  simp_rw [sq, avg_mul_lin_sum k (lin c), avg_lin_coord hk hn hc]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring
theorem avg_mul_coord {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α)
    (G : Finset α → ℝ) (i : α) :
    avg (layer k univ) (fun X => G X * (if i ∈ X then 1 else 0)) =
      (k : ℝ) / Fintype.card α * avg (layer k univ) G + kap (Fintype.card α) k * coeff k G i := by
  rw [coeff, mul_div_cancel₀ _ (kap_pos_nat hk hn).ne']
  ring
theorem avg_mul_lin {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α)
    (G : Finset α → ℝ) {c : α → ℝ} (hc : ∑ i, c i = 0) :
    avg (layer k univ) (fun X => G X * lin c X) =
      kap (Fintype.card α) k * ∑ i, c i * coeff k G i := by
  rw [avg_mul_lin_sum]
  simp_rw [avg_mul_coord hk hn, mul_add, sum_add_distrib]
  rw [← sum_mul, hc, zero_mul, zero_add, mul_sum]
  exact sum_congr rfl fun i _ => by ring
theorem avg_residual_coord {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α)
    (G : Finset α → ℝ) (i : α) :
    avg (layer k univ) (fun X => (G X - avg (layer k univ) G - lin (coeff k G) X) *
      (if i ∈ X then 1 else 0)) = 0 := by
  have h₁ := avg_mul_coord hk hn G i
  have h₂ := avg_lin_coord hk hn (sum_coeff k G) i
  have h₃ := avg_coord hn.le i
  simp only [avg, sub_mul, sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc] at *
  rw [h₁, h₂, h₃]
  ring
theorem sum_one_mark {k : ℕ} (hk : 0 < k) (G : Finset α → ℝ) {i j : α} (hij : i ≠ j) :
    (∑ X ∈ layer k univ, if i ∈ X ∧ j ∉ X then G X else 0) =
      ∑ A ∈ layer (k-1) (univ \ {i,j}), G (insert i A) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun A _ => insert i A) (fun X _ => X.erase i) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hs, ha⟩ := mem_powersetCard.mp hA
    have hi : i ∉ A := fun h => (mem_sdiff.mp (hs h)).2 (by simp)
    have hj : j ∉ A := fun h => (mem_sdiff.mp (hs h)).2 (by simp)
    simp [mem_powersetCard, card_insert_of_notMem hi, ha, Nat.sub_add_cancel hk, hij.symm, hj]
  · intro X hX
    obtain ⟨hx, hi, hj⟩ := mem_filter.mp hX
    apply mem_powersetCard.mpr
    refine ⟨?_, by rw [card_erase_of_mem hi, (mem_powersetCard.mp hx).2]⟩
    intro a ha
    obtain ⟨hai, hax⟩ := mem_erase.mp ha
    have haj : a ≠ j := by rintro rfl; contradiction
    simp [hai, haj]
  · intro A hA
    have hi : i ∉ A := fun h => (mem_sdiff.mp ((mem_powersetCard.mp hA).1 h)).2 (by simp)
    exact erase_insert hi
  · intro X hX
    exact insert_erase (mem_filter.mp hX).2.1
  · intros; rfl
theorem one_mark_card_ratio {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α)
    {i j : α} (hij : i ≠ j) :
    ((layer (k-1) (univ \ {i,j})).card : ℝ) / (layer k (univ : Finset α)).card =
      kap (Fintype.card α) k := by
  have hsub := avg_subset k (subset_univ {i,j}) (by simpa using hn.le)
  rw [card_pair hij, card_univ] at hsub
  have h := inclusionProb_diff hk hn
  rw [inclusionProb_one, ← avg_coord hn.le i, inclusionProb, ← hsub] at h
  rw [avg, avg, ← sub_div, ← sum_sub_distrib] at h
  refine Eq.trans ?_ h
  congr 1
  have hmark := sum_one_mark hk (fun _ => 1) hij
  simp only [sum_const, nsmul_eq_mul, mul_one] at hmark
  rw [← hmark]
  refine sum_congr rfl fun X _ => ?_
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [insert_subset_iff, hi, hj]
theorem coeff_sub_eq_delta {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α)
    (G : Finset α → ℝ) (i j : α) : coeff k G i - coeff k G j = delta k i j G := by
  by_cases hij : i = j
  · simp [hij, delta, avg]
  have hp : (0:ℝ) < (layer k (univ : Finset α)).card := by
    rw [layer, card_powersetCard, card_univ]
    exact_mod_cast Nat.choose_pos hn.le
  rw [coeff, coeff, ← sub_div, sub_sub_sub_cancel_right, avg, avg, ← sub_div,
    ← sum_sub_distrib]
  have h : (∑ X ∈ layer k univ, (G X * (if i ∈ X then 1 else 0) -
        G X * (if j ∈ X then 1 else 0))) =
      ∑ A ∈ layer (k-1) (univ \ {i,j}), (G (insert i A) - G (insert j A)) := by
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_one_mark hk G hij, pair_comm i j,
      ← sum_one_mark hk G (Ne.symm hij), ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun X _ => ?_
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [hi, hj]
  rw [h, ← one_mark_card_ratio hk hn hij, div_div_div_cancel_right₀ hp.ne']
  rfl
end
end EMC
end

-- EMC.SpectralProj
section
open Finset
noncomputable section
namespace EMC.Spec
open Cert
variable {α : Type*} [DecidableEq α] {k j : ℕ} {f : Finset α → ℝ}
theorem Van.mean {s : Finset α} (hf : Van s k j f) (h : 0 < j) :
    avg (layer k s) f = 0 := by
  simpa [dot, inc] using hf ∅ (empty_subset _) (by simpa)
theorem restricted_lin (b : α → ℝ) {s : Finset α} (hk : k ≤ s.card) :
    avg (layer k s) (lin b) = k / (s.card:ℝ) * lin b s := by
  have he (X) (hX : X ∈ layer k s) :
      lin b X = ∑ i ∈ s, b i * (if i ∈ X then (1:ℝ) else 0) := by
    have hh : s.filter (· ∈ X) = X :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (mem_powersetCard.mp hX).1)
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, hh, lin]
  rw [avg_congr he]
  unfold avg
  rw [sum_comm, sum_div, lin, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, mul_div_assoc, mul_comm]
  have h := avg_subset k (singleton_subset_iff.mpr hi) hk
  simp only [avg, singleton_subset_iff, card_singleton, Nat.descFactorial_one] at h
  rw [h]
variable [Fintype α]
theorem Van.lin_mul (hf : Van univ k (j+1) f) (b : α → ℝ) :
    Van univ k j (fun X => f X * lin b X) := by
  intro B _ hc
  have he (i : α) :
      avg (layer k univ) (fun X => (f X * inc B X) * (if i ∈ X then 1 else 0)) = 0 := by
    have hi := hf (insert i B) (subset_univ _) (by have := card_insert_le i B; omega)
    refine Eq.trans ?_ hi
    apply avg_congr
    intro X _
    simp [inc, insert_subset_iff, mul_ite, ite_and]
  simp only [dot]
  simp_rw [mul_right_comm (f _) (lin b _), avg_mul_lin_sum, he, mul_zero, sum_const_zero]
def rem (k : ℕ) (G : Finset α → ℝ) (X : Finset α) :=
  G X - a k - lin (coeff k G) X
theorem van_rem (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) {G : Finset α → ℝ}
    (ha : avg (layer k univ) G = a k) : Van univ k 2 (rem k G) := by
  have hne : (layer k (univ : Finset α)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  intro B _ hc
  rcases Nat.eq_zero_or_pos B.card with h | h
  · rw [card_eq_zero.mp h]
    simp only [dot, inc, empty_subset, ↓reduceIte, mul_one, rem, avg_sub, ha,
      avg_const hne, avg_lin (by omega : k ≤ Fintype.card α) (sum_coeff k G), sub_self]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : B.card = 1)
  simpa only [dot, inc, rem, singleton_subset_iff, ha] using
    avg_residual_coord (by omega : 0 < k) (by omega) G i
theorem T_rem (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) (G : Finset α → ℝ)
    (X : Finset α) (hX : X ∈ layer k univ) :
    T k univ (rem k G) X = U k G X - c k - lin (coeff k G) X := by
  have hc : (univ \ X).card = 2*k+1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn, (mem_powersetCard.mp hX).2]
    omega
  have h : k ≤ (univ \ X).card := by omega
  have he : k / ((univ \ X).card:ℝ) = ρ k := by rw [hc, ρ]; push_cast; rfl
  have hl : lin (coeff k G) (univ \ X) = -lin (coeff k G) X := by
    rw [lin, sum_outside, sum_coeff, zero_sub]; rfl
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hρ : 0 < ρ k := by unfold ρ; positivity
  unfold T K rem
  rw [avg_sub, avg_sub, avg_const (powersetCard_nonempty.mpr h), restricted_lin _ h, he, hl]
  change _ = 1 - avg (layer k (univ \ X)) G / ρ k - (1 - a k / ρ k) - _
  field_simp
  ring
theorem Van.congr {g : Finset α → ℝ} (hf : Van univ k j f)
    (h : ∀ X ∈ layer k univ, f X = g X) : Van univ k j g := by
  intro B hB hc
  exact Eq.trans (avg_congr (fun X hX => congrArg (· * inc B X) (h X hX).symm)) (hf B hB hc)
theorem Van.recover {x w : ℝ} {b : α → ℝ} {G : Finset α → ℝ}
    (hf : Van univ k 2 (fun X => G X - x - lin b X))
    (hne : (layer k (univ : Finset α)).Nonempty)
    (hL : avg (layer k univ) (lin b) = 0)
    (hw : avg (layer k univ) (fun X => lin b X ^ 2) = w) :
    avg (layer k univ) G = x ∧ dot (layer k univ) G (lin b) = w := by
  have h := hf.mean (by decide)
  rw [avg_sub, avg_sub, avg_const hne, hL] at h
  have h' := (hf.lin_mul b).mean (by decide)
  simp only [sub_mul, ← sq, avg_sub, avg_mul_left, hL, hw] at h'
  exact ⟨by linarith, by unfold dot; linarith⟩
omit [DecidableEq α] [Fintype α] in
theorem dot_congr {A : Finset α} {g h : α → ℝ}
    (hh : ∀ X ∈ A, g X = h X) (u : α → ℝ) : dot A g u = dot A h u :=
  avg_congr (fun X hX => congrArg (· * u X) (hh X hX))
theorem residual_dot {β : Type*} {A : Finset β} {g h L : β → ℝ} {x y w : ℝ}
    (hne : A.Nonempty) (hL : avg A L = 0) (hw : avg A (fun X => L X ^ 2) = w)
    (hg : avg A g = x) (hh : avg A h = y) (hgL : dot A g L = w) (hhL : dot A h L = w) :
    dot A (fun X => g X - x - L X) (fun X => h X - y - L X) =
      dot A g h - x * y - w := by
  have hh' : dot A L h = w := (comm _ _ _).trans hhL
  unfold dot at *
  simp only [sq] at hw
  simp only [sub_mul, mul_sub, avg_sub, avg_mul_right, avg_mul_left,
    hg, hh, hL, hw, hgL, hh', avg_const hne]
  ring
theorem projection (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    {G : Finset α → ℝ} {w : ℝ} (hf : Van univ k 2 (rem k G))
    (hw : avg (layer k univ) (fun X => lin (coeff k G) X ^ 2) = w) :
    avg (layer k univ) (fun X => (U k G X + d k * G X) * lin (coeff k G) X ^ 2) =
      (c k + d k * a k) * w + (1 + d k) * avg (layer k univ) (fun X => lin (coeff k G) X ^ 3) := by
  have hv := residual_quadratic hk (by rw [card_univ, hn]) hf
  let L := lin (coeff k G)
  have hz := ((hv.lin_mul (coeff k G)).lin_mul (coeff k G)).mean (by decide)
  have he :
      avg (layer k univ) (fun X => (U k G X + d k * G X) * (L X)^2 -
        (c k + d k * a k) * (L X)^2 - (1+d k) * (L X)^3) = 0 := by
    refine Eq.trans ?_ hz
    apply avg_congr
    intro X hX
    rw [T_rem hk hn G X hX, rem]
    unfold L
    ring
  unfold L at he
  rw [avg_sub, avg_sub, avg_mul_left _ (c k + d k * a k), avg_mul_left _ (1+d k), hw] at he
  linarith
end EMC.Spec
end
end

-- Erdos1020General.ChordProjection
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {α : Type*} [DecidableEq α] [Fintype α] {r : ℕ}
abbrev space (r : ℕ) (α : Type*) [Fintype α] := layer r (univ : Finset α)
def mean (r : ℕ) (f : Finset α → ℝ) : ℝ := avg (space r α) f
def linPart (r : ℕ) (f : Finset α → ℝ) := lin (coeff r f)
def rest (r : ℕ) (f : Finset α → ℝ) (X : Finset α) :=
  f X - mean r f - linPart r f X
def D (r : ℕ) (f : Finset α → ℝ) (X : Finset α) :=
  (mean r f - K r univ f X) / ratio r (Fintype.card α-r) 1
def ip (r : ℕ) (f g : Finset α → ℝ) : ℝ := dot (space r α) f g
def cov (r : ℕ) (f g : Finset α → ℝ) := ip r f g - mean r f * mean r g
def linearGram (r : ℕ) (f g : Finset α → ℝ) := ip r (linPart r f) (linPart r g)
def Projected (r : ℕ) (f : Finset α → ℝ) : Prop :=
  let n := Fintype.card α-r
  let l := linearGram r f f
  Band (lo r n) (hi r n) (cov r f f - l) (ip r (D r f) f - l) (ip r (D r f) (D r f) - l)
theorem van_rest (hr : 0 < r) (hn : r < Fintype.card α) (f : Finset α → ℝ) :
    Van univ r 2 (rest r f) := by
  have he : (space r α).Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  intro B _ hc
  by_cases h : B.card = 0
  · rw [card_eq_zero.mp h]
    simp only [dot, inc, empty_subset, ↓reduceIte, mul_one, rest, linPart, avg_sub, avg_const he,
      avg_lin hn.le (sum_coeff r f), mean, space, sub_self]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
  simpa only [dot, inc, rest, mean, linPart, space, singleton_subset_iff] using
    avg_residual_coord hr hn f i
def Drest (r : ℕ) (f : Finset α → ℝ) (X : Finset α) :=
  D r f X - 0 - linPart r f X
theorem op_rest (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f : Finset α → ℝ)
    {X : Finset α} (hX : X ∈ space r α) :
    op r univ (rest r f) X = Drest r f X := by
  have hc : (univ \ X).card = Fintype.card α-r := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, (mem_powersetCard.mp hX).2]
  have hl : lin (coeff r f) (univ \ X) = -lin (coeff r f) X := by
    rw [lin, sum_outside, sum_coeff, zero_sub]; rfl
  have h : r ≤ (univ \ X).card := hc.symm ▸ (show r ≤ Fintype.card α-r by omega)
  have hp := ratio_pos hr (show r ≤ Fintype.card α-r by omega)
  unfold op rest Drest linPart D K
  rw [avg_sub, avg_sub, avg_const (powersetCard_nonempty.mpr h), restricted_lin _ h, hc, hl,
    card_univ, ← ratio_one]
  field_simp
  ring
theorem van_Drest (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f : Finset α → ℝ) :
    Van univ r 2 (Drest r f) := by
  have hs : 2*r ≤ (univ : Finset α).card := by rwa [card_univ]
  exact (van_op hs (van_rest hr (by omega) f)).congr (fun _ hX => op_rest hr hn f hX)
theorem dot_affine {f g : Finset α → ℝ} {a b : α → ℝ} {m n : ℝ} (hn : r ≤ Fintype.card α)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (hf : Van univ r 2 (fun X => f X - m - lin a X))
    (hg : Van univ r 2 (fun X => g X - n - lin b X)) :
    ip r (fun X => f X - m - lin a X) (fun X => g X - n - lin b X) =
      ip r f g - m * n - ip r (lin a) (lin b) := by
  have he : (space r α).Nonempty := powersetCard_nonempty.mpr (by rwa [card_univ])
  have x := hf.mean (by decide)
  have y := hg.mean (by decide)
  have u := (hf.lin_mul b).mean (by decide)
  have v := (hg.lin_mul a).mean (by decide)
  have z : dot (space r α) (lin b) (lin a) = dot (space r α) (lin a) (lin b) := comm _ _ _
  have w : dot (space r α) g (lin a) = dot (space r α) (lin a) g := comm _ _ _
  unfold ip
  unfold dot at z w ⊢
  simp only [sub_mul, mul_sub, avg_sub, avg_mul_right, avg_mul_left, avg_const he,
    avg_lin hn ha, avg_lin hn hb, space, mul_zero, zero_mul] at x y u v z w ⊢
  linear_combination -u - v - m * y - n * x - z + w
theorem rest_pair (hr : 0 < r) (hn : r < Fintype.card α) (f g : Finset α → ℝ) :
    ip r (rest r f) (rest r g) = cov r f g - linearGram r f g :=
  dot_affine hn.le (sum_coeff r f) (sum_coeff r g) (van_rest hr hn f) (van_rest hr hn g)
theorem first_pair (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f g : Finset α → ℝ) :
    ip r (Drest r f) (rest r g) = ip r (D r f) g - linearGram r f g := by
  have h := dot_affine (r := r) (α := α) (by omega) (sum_coeff r f) (sum_coeff r g)
    (van_Drest hr hn f) (van_rest hr (by omega) g)
  rw [zero_mul, sub_zero] at h
  exact h
theorem second_pair (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f g : Finset α → ℝ) :
    ip r (Drest r f) (Drest r g) = ip r (D r f) (D r g) - linearGram r f g := by
  have h := dot_affine (r := r) (α := α) (by omega) (sum_coeff r f) (sum_coeff r g)
    (van_Drest hr hn f) (van_Drest hr hn g)
  rw [zero_mul, sub_zero] at h
  exact h
theorem projected (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α) (f : Finset α → ℝ) :
    Projected r f := by
  have hr' : 0 < r := by omega
  have hs : 2*r ≤ (univ : Finset α).card := by rwa [card_univ]
  have h := higher hr hs _ (van_rest hr' (by omega) f)
  have e : ∀ X ∈ layer r univ, op r univ (rest r f) X = Drest r f X :=
    fun _ hX => op_rest hr' hn f hX
  rw [card_univ, dot_congr e (rest r f),
    dot_congr e (op r univ (rest r f)),
    comm _ (Drest r f) (op r univ (rest r f)), dot_congr e (Drest r f)] at h
  unfold Projected
  dsimp only
  rw [← rest_pair hr' (by omega) f f, ← first_pair hr' hn f f, ← second_pair hr' hn f f]
  exact h
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordMatrix
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {ι α β : Type*} [Fintype ι]
def combo (w : ι → ℝ) (F : ι → β → ℝ) (x : β) := ∑ i, w i * F i x
def form (a b : ι → ℝ) (M : ι → ι → ℝ) := ∑ i, a i * ∑ j, b j * M i j
def MatrixBand (l h : ℝ) (R W Z : ι → ι → ℝ) : Prop :=
  (∀ a, Band l h (form a a R) (form a a W) (form a a Z)) ∧
  ∀ a b, 0 ≤ form a a R + 2 * form b a W + form b b Z
variable [DecidableEq α] [Fintype α] {r : ℕ}
def R (r : ℕ) (F : ι → Finset α → ℝ) (i j : ι) :=
  cov r (F i) (F j) - linearGram r (F i) (F j)
def W (r : ℕ) (F : ι → Finset α → ℝ) (i j : ι) :=
  ip r (D r (F i)) (F j) - linearGram r (F i) (F j)
def Z (r : ℕ) (F : ι → Finset α → ℝ) (i j : ι) :=
  ip r (D r (F i)) (D r (F j)) - linearGram r (F i) (F j)
def FourTests (r : ℕ) (F : ι → Finset α → ℝ) : Prop :=
  ∀ C, (∀ a, form a a (R r F) ≤ form a a C) →
    MatrixBand (lo r (Fintype.card α-r)) (hi r (Fintype.card α-r)) C (W r F) (Z r F)
theorem dot_combo (s : Finset β) (w : ι → ℝ) (F : ι → β → ℝ) (g : β → ℝ) :
    dot s (combo w F) g = ∑ i, w i * dot s (F i) g := by
  unfold combo
  rw [dot_sum univ s (fun i x => w i * F i x)]
  exact sum_congr rfl fun _ _ => scale _ _ _ _
theorem form_dot (s : Finset β) (a b : ι → ℝ) (F G : ι → β → ℝ) :
    form a b (fun i j => dot s (F i) (G j)) = dot s (combo a F) (combo b G) := by
  unfold form
  rw [dot_combo]
  refine sum_congr rfl fun i _ => ?_
  rw [comm s (F i), dot_combo]
  congr 1
  exact sum_congr rfl fun j _ => by rw [comm _ (G j)]
theorem form_block (s : Finset β) (a b : ι → ℝ) (F G : ι → β → ℝ) :
    0 ≤ form a a (fun i j => dot s (F i) (F j)) +
      2 * form b a (fun i j => dot s (G i) (F j)) +
        form b b (fun i j => dot s (G i) (G j)) := by
  rw [form_dot, form_dot, form_dot]
  have h := nonneg s (fun x => combo a F x + combo b G x)
  rw [add, comm _ (combo a F), comm _ (combo b G), add, add,
    comm _ (combo a F) (combo b G)] at h
  linarith only [h]
theorem MatrixBand.inflate {l h : ℝ} {M N P C : ι → ι → ℝ}
    (b : MatrixBand l h M N P) (hl : 0 ≤ l) (hu : 0 ≤ h) (e : ∀ a, form a a M ≤ form a a C) :
    MatrixBand l h C N P := by
  refine ⟨fun a => (b.1 a).inflate hl hu (e a), fun a t => ?_⟩
  linarith only [b.2 a t, e a]
omit [Fintype α] in
theorem van_combo {s : Finset α} (a : ι → ℝ) (F : ι → Finset α → ℝ)
    (h : ∀ i, Van s r 2 (F i)) : Van s r 2 (combo a F) := by
  intro B hB hc
  rw [dot_combo]
  exact sum_eq_zero fun i _ => by rw [h i B hB hc, mul_zero]
omit [Fintype α] in
theorem op_combo (s : Finset α) (a : ι → ℝ) (F : ι → Finset α → ℝ) (X : Finset α) :
    op r s (combo a F) X = combo a (fun i => op r s (F i)) X := by
  unfold op K avg combo
  rw [sum_comm]
  rw [sum_div, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_sum]; ring
theorem matrix_band (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α) (F : ι → Finset α → ℝ) :
    MatrixBand (lo r (Fintype.card α-r)) (hi r (Fintype.card α-r)) (R r F) (W r F) (Z r F) := by
  have hr' : 0 < r := by omega
  have hs : 2*r ≤ (univ : Finset α).card := by rwa [card_univ]
  let P i := rest r (F i)
  let Q i := Drest r (F i)
  have e₁ : R r F = fun i j => dot (space r α) (P i) (P j) :=
    funext fun i => funext fun j => (rest_pair hr' (by omega) _ _).symm
  have e₂ : W r F = fun i j => dot (space r α) (Q i) (P j) :=
    funext fun i => funext fun j => (first_pair hr' hn _ _).symm
  have e₃ : Z r F = fun i j => dot (space r α) (Q i) (Q j) :=
    funext fun i => funext fun j => (second_pair hr' hn _ _).symm
  rw [e₁, e₂, e₃]
  refine ⟨fun a => ?_, fun a b => form_block _ a b P Q⟩
  rw [form_dot, form_dot, form_dot]
  have h := higher hr hs _ (van_combo a P (fun i => van_rest hr' (by omega) (F i)))
  have e : ∀ X ∈ layer r univ, op r univ (combo a P) X = combo a Q X := by
    intro X hX
    rw [op_combo]
    exact sum_congr rfl fun i _ => congrArg (a i * ·) (op_rest hr' hn (F i) hX)
  rw [card_univ, dot_congr e (combo a P), dot_congr e (op r univ (combo a P)),
    comm _ (combo a Q) (op r univ (combo a P)), dot_congr e (combo a Q)] at h
  exact h
theorem four_tests (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α) (F : ι → Finset α → ℝ) :
    FourTests r F := fun _ h =>
  (matrix_band hr hn F).inflate (lo_nonneg _ _) (hi_nonneg _ _) h
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordJoint
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {ι β γ : Type*} [Fintype ι]
def Positive (M : ι → ι → ℝ) : Prop := ∀ a, 0 ≤ form a a M
def expect [Fintype β] (p f : β → ℝ) : ℝ := ∑ y, p y * f y
variable {α : Type*} [Fintype α] [DecidableEq α] [Fintype β] {r : ℕ}
def cond (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ) (i : ι) (X : Finset α) :=
  expect (p X) (F i X)
def jointR (r : ℕ) (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ) (i j : ι) :=
  let f := cond p F
  avg (space r α) (fun X => expect (p X) (fun y => F i X y * F j X y)) -
    mean r (f i) * mean r (f j) - linearGram r (f i) (f j)
def Joint (r : ℕ) (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ) : Prop :=
  MatrixBand (lo r (Fintype.card α-r)) (hi r (Fintype.card α-r))
    (jointR r p F) (W r (cond p F)) (Z r (cond p F))
theorem Positive.sub_iff (M N : ι → ι → ℝ) :
    Positive (fun i j => M i j - N i j) ↔ ∀ a, form a a N ≤ form a a M := by
  simp only [Positive, form, mul_sub, sum_sub_distrib, sub_nonneg]
theorem Positive.outer (F : ι → ℝ) : Positive (fun i j => F i * F j) := by
  intro a
  unfold form
  simp_rw [mul_left_comm (a _) (F _) _, ← mul_sum, ← mul_assoc, ← sum_mul]
  exact mul_self_nonneg _
theorem Positive.smul {M : ι → ι → ℝ} (h : Positive M) {c : ℝ} (hc : 0 ≤ c) :
    Positive (fun i j => c * M i j) := by
  intro a
  have he : form a a (fun i j => c * M i j) = c * form a a M := by
    unfold form
    simp only [mul_left_comm (a _) c _, ← mul_sum]
  rw [he]
  exact mul_nonneg hc (h a)
theorem Positive.sum (s : Finset γ) (M : γ → ι → ι → ℝ) (h : ∀ x ∈ s, Positive (M x)) :
    Positive (fun i j => ∑ x ∈ s, M x i j) := by
  intro a
  have he : form a a (fun i j => ∑ x ∈ s, M x i j) = ∑ x ∈ s, form a a (M x) := by
    unfold form
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  exact sum_nonneg fun x hx => h _ hx a
theorem Positive.avg (s : Finset γ) (M : γ → ι → ι → ℝ) (h : ∀ x ∈ s, Positive (M x)) :
    Positive (fun i j => EMC.avg s (fun x => M x i j)) := by
  simp only [EMC.avg, div_eq_inv_mul]
  exact (Positive.sum s M h).smul (by positivity)
theorem positive_gram (s : Finset γ) (w : γ → ℝ) (F : ι → γ → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    Positive (fun i j => avg s (fun x => w x * (F i x * F j x))) :=
  Positive.avg s (fun x i j => w x * (F i x * F j x))
    (fun x hx => (Positive.outer (fun i => F i x)).smul (hw x hx))
theorem conditional_covariance {p : β → ℝ} (hp : ∀ y, 0 ≤ p y) (ht : ∑ y, p y = 1)
    (F : ι → β → ℝ) :
    Positive (fun i j => expect p (fun y => F i y * F j y) -
      expect p (F i) * expect p (F j)) := by
  let m i := expect p (F i)
  have he (i j : ι) :
      expect p (fun y => F i y * F j y) - expect p (F i) * expect p (F j) =
        ∑ y, p y * ((F i y - m i) * (F j y - m j)) := by
    have e₁ : ∑ y, p y * F i y = m i := rfl
    have e₂ : ∑ y, p y * F j y = m j := rfl
    have e (y : β) : p y * ((F i y - m i) * (F j y - m j)) =
        p y * (F i y * F j y) - p y * F i y * m j -
        p y * F j y * m i + p y * (m i * m j) := by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ht, e₁, e₂]
    change _ - m i * m j = _
    unfold expect
    ring
  simp_rw [he]
  exact Positive.sum univ (fun y i j => p y * ((F i y - m i) * (F j y - m j)))
    (fun y _ => (Positive.outer (fun i => F i y - m i)).smul (hp y))
theorem joint (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α)
    (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ)
    (hp : ∀ X ∈ space r α, ∀ y, 0 ≤ p X y) (ht : ∀ X ∈ space r α, ∑ y, p X y = 1) :
    Joint r p F := by
  apply four_tests hr hn (cond p F)
  apply (Positive.sub_iff _ _).mp
  unfold jointR R cov ip dot cond
  simp only [sub_sub_sub_cancel_right, ← avg_sub]
  exact Positive.avg (space r α)
    (fun X i j => expect (p X) (fun y => F i X y * F j X y) -
      expect (p X) (F i X) * expect (p X) (F j X))
    (fun X hX => conditional_covariance (hp X hX) (ht X hX) (fun i => F i X))
end Erdos1020.Slice
end
end

-- EMC.MomentsCompare
section
namespace EMC
open Finset
variable {α : Type*} [Fintype α] [LinearOrder α]
  {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card α) {G Z : Finset α → ℝ} {d : ℝ}
include hk hn
theorem coeff_antitone (hG : ShiftMono k G) : Antitone (coeff k G) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  rw [← sub_nonneg, coeff_sub_eq_delta hk hn]
  exact div_nonneg (sum_nonneg fun A hA => sub_nonneg.mpr (hG i j hij A hA)) (by positivity)
theorem coeff_diff_antitone (hZ : ∀ i j, i < j → d * delta k i j G ≤ delta k i j Z) :
    Antitone (fun i => coeff k Z i - d * coeff k G i) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  have h := hZ i j hij
  rw [← coeff_sub_eq_delta hk hn, ← coeff_sub_eq_delta hk hn, mul_sub] at h
  linarith
omit hk hn in
private theorem first_nonneg {f : α → ℝ} (hf : Antitone f) (hs : ∑ i, f i = 0)
    (i : α) (hi : ∀ j, i ≤ j) : 0 ≤ f i := by
  have h := sum_le_sum (s := univ) (f := f) (g := fun _ => f i) fun j _ => hf (hi j)
  rw [hs, sum_const, card_univ, nsmul_eq_mul] at h
  let _ : Nonempty α := ⟨i⟩
  exact nonneg_of_mul_nonneg_right h (by positivity)
theorem coeff_first_nonneg (hG : ShiftMono k G) (i : α) (hi : ∀ j, i ≤ j) : 0 ≤ coeff k G i :=
  first_nonneg (coeff_antitone hk hn hG) (sum_coeff k G) i hi
theorem coeff_compare_first (hZ : ∀ i j, i < j → d * delta k i j G ≤ delta k i j Z)
    (i : α) (hi : ∀ j, i ≤ j) : d * coeff k G i ≤ coeff k Z i := by
  apply sub_nonneg.mp
  exact first_nonneg (coeff_diff_antitone hk hn hZ)
    (by rw [sum_sub_distrib, ← mul_sum, sum_coeff, sum_coeff, mul_zero, sub_zero]) i hi
theorem avg_Y_mul_lin_ge (hG : ShiftMono k G)
    (hZ : ∀ i j, i < j → d * delta k i j G ≤ delta k i j Z) :
    d * avg (layer k univ) (fun X => lin (coeff k G) X ^ 2) ≤
      avg (layer k univ) (fun X => Z X * lin (coeff k G) X) := by
  have h := ((coeff_antitone hk hn hG).monovary
    (coeff_diff_antitone hk hn hZ)).sum_mul_sum_le_card_mul_sum
  rw [sum_coeff, zero_mul] at h
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
  have h' := nonneg_of_mul_nonneg_right h hp
  rw [avg_lin_sq hk hn (sum_coeff k G), avg_mul_lin hk hn Z (sum_coeff k G), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (kap_pos_nat hk hn).le
  rw [← sub_nonneg, mul_sum, ← sum_sub_distrib]
  refine h'.trans_eq (sum_congr rfl fun i _ => ?_)
  ring
end EMC
end

-- Erdos1020General.ChordWeights
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
abbrev Row (n : ℕ) := Finset (Fin n)
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {a b t : ℝ}
def Decreasing (H : Row n → ℝ) : Prop :=
  ∀ (X : Row n) (i j : Fin n), i < j → j ∈ X → i ∉ X → H X ≤ H (insert i (X.erase j))
structure Pair (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop where
  shifted : IsLeftShifted G
  uniform : ∀ X ∈ G, X.card = r
  dec : Decreasing H
  range : ∀ Y, 0 ≤ H Y ∧ H Y ≤ 1
  support : ∀ Y, 0 < H Y → Y ∈ Twin.eligible k r G
def blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) (X : Row n) :=
  a * ind G X + b * nested (r-1) H X
def price (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b t : ℝ) (i : Fin n) :=
  coeff r (blend r G H a b) i / t
theorem decreasing_ind (sh : IsLeftShifted G) : Decreasing (ind G) := by
  intro X i j hij hj hi
  by_cases hx : X ∈ G
  · simp [ind, hx, sh i j hij X hx hj hi]
  simp [ind,hx]
  split <;> norm_num
theorem Pair.actual {L : Family n} (sh : IsLeftShifted G) (u : ∀ X ∈ G, X.card = r)
    (sl : IsLeftShifted L) (sub : L ⊆ Twin.eligible k r G) : Pair k r G (ind L) := by
  refine ⟨sh,u,decreasing_ind sl,?_,?_⟩
  · intro Y
    unfold ind
    split <;> norm_num
  intro Y hy
  by_contra bad
  have v : Y ∉ L := fun e => bad (sub e)
  simp [ind,v] at hy
theorem Pair.cut (c : ChordCut k r n) : Pair k r c.G (fun Y => (c.weight Y : ℝ)) := by
  have b (Y) : 0 ≤ c.weight Y ∧ c.weight Y ≤ 1 := by
    unfold ChordCut.weight
    split_ifs
    · norm_num
    · exact ⟨c.theta_bounds.1,c.theta_bounds.2.le⟩
    · norm_num
  refine ⟨c.upper,c.uniform,?_,fun Y => by exact_mod_cast b Y,?_⟩
  · intro X i j lt hj hi
    have h : c.weight X ≤ c.weight (insert i (X.erase j)) := by
      by_cases good : 0 < c.weight X
      · rw [c.strict_predecessor good lt hj hi]; exact (b X).2
      exact le_trans (le_of_not_gt good) (b _).1
    dsimp only
    exact_mod_cast h
  intro Y hy
  exact c.sub (c.supported (by exact_mod_cast hy))
theorem Decreasing.compare (h : Decreasing H) {i j : Fin n} {Y : Row n}
    (lt : i < j) (hi : i ∉ Y) (hj : j ∉ Y) : H (insert j Y) ≤ H (insert i Y) := by
  simpa only [erase_insert hj] using
    h (insert j Y) i j lt (mem_insert_self _ _) (by simp [lt.ne,hi])
theorem Decreasing.mono (h : Decreasing H) (r : ℕ) : ShiftMono r H := by
  intro i j lt X hx
  have e := (mem_powersetCard.mp hx).1
  apply h.compare lt
  · exact fun hi => (mem_sdiff.mp (e hi)).2 (by simp)
  exact fun hj => (mem_sdiff.mp (e hj)).2 (by simp)
theorem Decreasing.lift (h : Decreasing H) (hr : 2 ≤ r) :
    ShiftMono r (nested (r-1) H) := by
  intro i j lt X hx
  have e := (mem_powersetCard.mp hx).1
  have hi : i ∉ X := fun m => (mem_sdiff.mp (e m)).2 (by simp)
  have hj : j ∉ X := fun m => (mem_sdiff.mp (e m)).2 (by simp)
  have ht : 1 ≤ r-1 := by omega
  unfold nested
  rw [avg_insert X j hj _ ht, avg_insert X i hi _ ht]
  apply add_le_add_left
  refine mul_le_mul_of_nonneg_left (avg_mono ?_) (by positivity)
  intro Y hY
  have sub := (mem_powersetCard.mp hY).1
  exact h.compare lt (fun m => hi (sub m)) (fun m => hj (sub m))
theorem Pair.ordered (h : Pair k r G H) (hr : 2 ≤ r) (hn : r < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : Antitone (price r G H a b t) := by
  have mono : ShiftMono r (blend r G H a b) := by
    intro i j lt X hx
    exact add_le_add (mul_le_mul_of_nonneg_left ((decreasing_ind h.shifted).mono r i j lt X hx) ha)
      (mul_le_mul_of_nonneg_left (h.dec.lift hr i j lt X hx) hb)
  have hp := coeff_antitone (by omega : 0 < r) (by rwa [Fintype.card_fin]) mono
  exact fun _ _ hij => div_le_div_of_nonneg_right (hp hij) ht
theorem price_sum (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b t : ℝ) :
    ∑ i, price r G H a b t i = 0 := by
  simp only [price, ← sum_div, sum_coeff, zero_div]
theorem Pair.cross (h : Pair k r G H) (hr : 2 ≤ r) (hn : r < n) :
    0 ≤ linearGram r (ind G) (nested (r-1) H) := by
  have pos : 0 < r := by omega
  have size : r < Fintype.card (Fin n) := by simpa
  have g := coeff_antitone pos size ((decreasing_ind h.shifted).mono r)
  have l := coeff_antitone pos size (h.dec.lift hr)
  have prod := (g.monovary l).sum_mul_sum_le_card_mul_sum
  rw [sum_coeff,zero_mul] at prod
  have cp : (0 : ℝ) < Fintype.card (Fin n) := by
    exact_mod_cast pos.trans size
  have e := nonneg_of_mul_nonneg_right prod cp
  have u := van_rest pos size (ind G)
  have v := (u.lin_mul (coeff r (nested (r-1) H))).mean (by decide)
  unfold linearGram linPart ip dot space
  unfold rest linPart at v
  simp only [sub_mul, avg_sub, avg_mul_left, avg_lin size.le (sum_coeff _ _), mul_zero,
    sub_zero, avg_mul_lin pos size (ind G) (sum_coeff _ _), sub_eq_zero] at v
  rw [← v]
  apply mul_nonneg (kap_pos_nat pos size).le
  simpa only [mul_comm] using e
theorem Pair.insert (h : Pair k r G H) {Y : Row n} (hy : 0 < H Y)
    {i : Fin n} (hi : i ∉ Y) : insert i Y ∈ G := by
  classical
  exact (mem_filter.mp (h.support Y hy)).2.1 i hi
theorem Pair.off (h : Pair k r G H) {X : Row n} (hx : X ∉ G)
    {i : Fin n} (hi : i ∈ X) : H (X.erase i) = 0 := by
  refine le_antisymm (le_of_not_gt fun p => hx ?_) (h.range _).1
  simpa only [insert_erase hi] using h.insert p (notMem_erase i X)
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordDensity
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r q : ℕ} {G : Family n} {H : Row n → ℝ} {X : Row n}
def target (k r : ℕ) : ℝ :=
  (Twin.star (k*r-1) (k-1) (r-1) : ℝ) / (k*r-1).choose (r-1)
def failure (k r : ℕ) : ℝ :=
  (((k*r-1)-(k-1)).choose r : ℝ) / (k*r-1).choose r
def lowWeight (k r : ℕ) : ℝ := failure k r / (target k r + failure k r)
def upWeight (k r : ℕ) : ℝ := 1 - lowWeight k r
def Score (k r : ℕ) (g h : ℝ) :=
  upWeight k r * g + lowWeight k r * h
def Comparison (k r : ℕ) : Prop :=
  let q := k*r-1
  ∀ u v : ℕ, u * Twin.star q (k-1) (r-1) + v * (q-(k-1)).choose r ≤
      q.choose r * Twin.star q (k-1) (r-1) →
    Score k r ((u:ℝ) / q.choose r) ((v:ℝ) / q.choose (r-1)) ≤ upWeight k r
def upperTest (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  blend r G H (upWeight k r) (lowWeight k r)
def Positives (H : Row n → ℝ) : Family n := univ.filter (fun Y => 0 < H Y)
theorem target_nonneg (k r : ℕ) : 0 ≤ target k r := by unfold target; positivity
theorem failure_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < failure k r := by
  have room := ChordCut.room hk hr rfl
  exact div_pos (by exact_mod_cast Nat.choose_pos room)
    (by exact_mod_cast Nat.choose_pos (room.trans (Nat.sub_le _ _)))
theorem low_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < lowWeight k r :=
  div_pos (failure_pos hk hr) (add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr))
theorem up_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    upWeight k r = target k r / (target k r + failure k r) := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr)
  rw [upWeight,lowWeight,one_sub_div pos.ne',add_sub_cancel_right]
theorem up_nonneg (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 ≤ upWeight k r := by
  rw [up_eq hk hr]
  exact div_nonneg (target_nonneg k r) (add_nonneg (target_nonneg k r) (failure_pos hk hr).le)
theorem comparison (hk : 2 ≤ k) (hr : 2 ≤ r) : Comparison k r := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr)
  have size := (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have a : (0:ℝ) < (k*r-1).choose r := by exact_mod_cast Nat.choose_pos size
  have b : (0:ℝ) < (k*r-1).choose (r-1) := by
    exact_mod_cast Nat.choose_pos (show r-1 ≤ k*r-1 by omega)
  dsimp only [Comparison]
  intro u v h
  have le : (u:ℝ) * Twin.star (k*r-1) (k-1) (r-1) + v * ((k*r-1)-(k-1)).choose r ≤
      ((k*r-1).choose r : ℝ) * Twin.star (k*r-1) (k-1) (r-1) := by exact_mod_cast h
  rw [Score, up_eq hk hr, lowWeight]
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_add, ← mul_assoc, ← mul_assoc _ (_ / (target _ _ + failure _ _)),
    mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne']
  unfold target failure
  field_simp
  linarith only [le]
theorem Pair.pos_sub (h : Pair k r G H) : Positives H ⊆ Twin.eligible k r G :=
  fun _ m => h.support _ (mem_filter.mp m).2
theorem Pair.pos_uniform (h : Pair k r G H) : ∀ Y ∈ Positives H, Y.card = r-1 := by
  classical
  exact fun _ m => Twin.in_layer.mp (mem_filter.mp (h.pos_sub m)).1
theorem Pair.dom (h : Pair k r G H) (Y) : H Y ≤ ind (Positives H) Y := by
  by_cases p : 0 < H Y
  · rw [ind, ite_eq_left (show Y ∈ Positives H from mem_filter.mpr ⟨mem_univ _,p⟩)]
    exact (h.range Y).2
  rw [ind, ite_eq_right (show Y ∉ Positives H from fun m => p (mem_filter.mp m).2)]
  exact le_of_not_gt p
theorem K_count (ug : ∀ Y ∈ G, Y.card = r) (X : Row n) :
    K r univ (ind G) X = ((G.filter (Disjoint X)).card : ℝ) / Xᶜ.card.choose r := by
  have eq : ((univ \ X).powersetCard r).filter (· ∈ G) = G.filter (Disjoint X) := by
    ext Y
    rw [mem_filter, mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm]
    exact ⟨fun h => ⟨h.2,h.1.1.2⟩,fun h => ⟨⟨⟨subset_univ _,h.2⟩,ug _ h.1⟩,h.1⟩⟩
  rw [K,avg]
  simp only [ind, ← sum_filter, layer, eq, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
  rfl
theorem K_nested {S : Finset (Fin n)} (hr : r ≤ (S \ X).card) (H : Row n → ℝ) :
    K r S (nested (r-1) H) X = K (r-1) S H X :=
  avg_inc_marginal hr (Nat.sub_le _ _) H
theorem K_test (hr : r ≤ Xᶜ.card) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    K r univ (upperTest k r G H) X = Score k r (K r univ (ind G) X) (K (r-1) univ H X) := by
  unfold upperTest blend Score
  rw [K, avg_add, avg_mul_left, avg_mul_left]
  exact congrArg (fun z => upWeight k r * K r univ (ind G) X + lowWeight k r * z)
    (K_nested (X := X) (S := univ) hr H)
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordSplit
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {q d n r : ℕ} {G H : Family n}
def density (r : ℕ) (G : Family n) := (G.card : ℝ) / n.choose r
def LinkBound (q d : ℕ) : Prop :=
  ∀ (G H : Family (q+1)), (∀ X ∈ G, X.card = d+1) → (∀ Y ∈ H, Y.card = d) →
    Twin.Completes G H → density d H ≤ density d (Twin.part G true)
theorem density_mean (u : ∀ X ∈ G, X.card = r) :
    density r G = avg (space r (Fin n)) (ind G) := by
  simpa [K, density, space] using (K_count u ∅).symm
theorem completes_superset (h : Twin.Completes G H) {X Y : Row n}
    (hy : Y ∈ H) (sub : Y ⊆ X) (num : X.card = Y.card+1) : X ∈ G := by
  have ne : ¬ X ⊆ Y := fun v => by have := card_le_card v; omega
  obtain ⟨i,hi,off⟩ := not_subset.mp ne
  have eq := eq_of_subset_of_card_le (insert_subset hi sub)
    (by rw [card_insert_of_notMem off,num])
  exact eq ▸ h _ hy i off
theorem density_shadow (hr : 1 ≤ r) (hn : r ≤ n)
    (u : ∀ X ∈ G, X.card = r) (v : ∀ Y ∈ H, Y.card = r-1) (h : Twin.Completes G H) :
    density (r-1) H ≤ density r G := by
  have e : r ≤ (univ : Finset (Fin n)).card := by simpa
  rw [density_mean u, density_mean v, space, ← avg_inc_marginal e (Nat.sub_le r 1)]
  refine avg_mono fun X hx => ?_
  have size := (mem_powersetCard.mp hx).2
  have ne : (layer (r-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (ind G X)]
  refine avg_mono fun Y hy => ?_
  by_cases hh : Y ∈ H
  · have g := completes_superset h hh (mem_powersetCard.mp hy).1
      (by rw [size,v _ hh,Nat.sub_add_cancel hr])
    simp [ind,hh,g]
  simp [ind,hh]
  split <;> norm_num
theorem completes_sections {G H : Family (q+1)} (ins : Twin.Completes G H) :
    Twin.part H false ⊆ Twin.part G true ∧
    Twin.Completes (Twin.part G true) (Twin.part H true) := by
  constructor
  · intro Y hy
    exact Twin.mem_part.mpr (ins _ (Twin.mem_part.mp hy) (Fin.last q) (by simp [Twin.liftEdge]))
  intro Y hy i off
  have h := ins _ (Twin.mem_part.mp hy) i.castSucc (by rwa [Twin.old])
  rw [Twin.mem_part]
  simp only [Twin.liftEdge, ↓reduceIte, map_insert, insert_comm (Fin.last q)] at h ⊢
  exact h
theorem link_bound (hd : 1 ≤ d) (hq : d ≤ q) : LinkBound q d := by
  intro G H ug uh ins
  obtain ⟨inc,com⟩ := completes_sections ins
  have g := Twin.link_uniform ug
  have h : ∀ Y ∈ Twin.part H true, Y.card = d-1 :=
    Twin.link_uniform (by rwa [Nat.sub_add_cancel hd])
  have sh := density_shadow hd hq g h com
  have c := card_le_card inc
  have v : ((Twin.part H false).card : ℝ) ≤ (Twin.part G true).card := by exact_mod_cast c
  have p : (0 : ℝ) < q.choose d := by exact_mod_cast Nat.choose_pos hq
  have t : (0 : ℝ) < q.choose (d-1) := by exact_mod_cast Nat.choose_pos (show d-1 ≤ q by omega)
  have size : (q+1).choose d = q.choose (d-1) + q.choose d := by
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hd] using Nat.choose_succ_succ q (d-1)
  unfold density at sh ⊢
  rw [Twin.split_card H,size,Nat.cast_add,Nat.cast_add]
  rw [div_le_div_iff₀ t p] at sh
  rw [div_le_div_iff₀ (add_pos t p) p]
  linarith only [mul_le_mul_of_nonneg_right v p.le,sh]
theorem density_split {G : Family (q+1)} (hd : 1 ≤ d) (hq : d ≤ q) :
    density d G = (1 - (d:ℝ)/(q+1)) * density d (Twin.part G false) +
      (d:ℝ)/(q+1) * density (d-1) (Twin.part G true) := by
  have p : (0 : ℝ) < q.choose d := by exact_mod_cast Nat.choose_pos hq
  have t : (0 : ℝ) < q.choose (d-1) := by exact_mod_cast Nat.choose_pos (show d-1 ≤ q by omega)
  have y : (0 : ℝ) < (q+1).choose d := by exact_mod_cast Nat.choose_pos (show d ≤ q+1 by omega)
  have sum : ((q+1).choose d : ℝ) = q.choose (d-1) + (q.choose d : ℝ) := by
    exact_mod_cast (show (q+1).choose d = q.choose (d-1) + q.choose d by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hd] using Nat.choose_succ_succ q (d-1))
  have link : (q+1:ℝ) * (q.choose (d-1) : ℝ) = (d:ℝ) * (q+1).choose d := by
    exact_mod_cast (show (q+1)*q.choose (d-1) = d * (q+1).choose d by
      rw [Nat.mul_comm d]
      simpa only [Nat.sub_add_cancel hd] using Nat.add_one_mul_choose_eq q (d-1))
  have e : (d:ℝ)/(q+1) = q.choose (d-1) / ((q+1).choose d : ℝ) :=
    (div_eq_div_iff (by positivity) y.ne').mpr (by linarith only [link])
  have e' : 1 - (d:ℝ)/(q+1) = q.choose d / ((q+1).choose d : ℝ) := by
    rw [e,one_sub_div y.ne',sum,add_sub_cancel_left]
  rw [e',e]
  unfold density
  rw [Twin.split_card G,Nat.cast_add]
  field_simp
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordShare
section
open Finset
noncomputable section
namespace Erdos1020.Slice
variable {n k r s : ℕ}
def PointShare (k r : ℕ) := (1:ℝ) / k ≤ lowWeight k r
theorem union_count (hs : s ≤ n) (hr : 1 ≤ r) :
    Twin.star n s r ≤ s * (n-1).choose (r-1) := by
  induction s with
  | zero => simp [Twin.star]
  | succ s ih =>
    have u := ih (by omega)
    have h : (n-s).choose r =
        (n-(s+1)).choose (r-1) + (n-(s+1)).choose r := by
      simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hr,
        show n-(s+1)+1 = n-s by omega] using Nat.choose_succ_succ (n-(s+1)) (r-1)
    have le := Nat.choose_le_choose (r-1) (show n-(s+1) ≤ n-1 by omega)
    unfold Twin.star at u ⊢
    rw [Nat.succ_mul]
    omega
theorem union_prob (hs : s ≤ n) (hr : 1 ≤ r) (hn : r ≤ n) :
    (n:ℝ) * ((Twin.star n s r : ℝ) / n.choose r) ≤ (s:ℝ)*r := by
  have pos : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hn
  rw [← mul_div_assoc,div_le_iff₀ pos]
  have count : n * (n-1).choose (r-1) = n.choose r * r := by
    simpa only [Nat.sub_add_cancel hr,Nat.sub_add_cancel (hr.trans hn)] using
      Nat.add_one_mul_choose_eq (n-1) (r-1)
  have he : n * Twin.star n s r ≤ s*r*n.choose r := calc
    _ ≤ n * (s * (n-1).choose (r-1)) := Nat.mul_le_mul_left n (union_count hs hr)
    _ = s * (n * (n-1).choose (r-1)) := by ac_rfl
    _ = _ := by rw [count]; ac_rfl
  exact_mod_cast he
theorem point_share (hk : 2 ≤ k) (hr : 2 ≤ r) : PointShare k r := by
  let q := k*r-1
  have nr : r ≤ q := (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have ns : k-1 ≤ q := by
    have := Nat.mul_le_mul_left k (by omega : 1 ≤ r)
    rw [Nat.mul_one] at this
    unfold q
    omega
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have pos : (0:ℝ) < q.choose r := by exact_mod_cast Nat.choose_pos nr
  have star : (Twin.star q (k-1) r : ℝ) / q.choose r = 1 - failure k r := by
    unfold failure
    rw [Twin.star,Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _)),sub_div,div_self pos.ne']
  have u := union_prob ns (by omega : 1 ≤ r) nr
  have v := union_prob ns (by omega : 1 ≤ r-1) (show r-1 ≤ q by omega)
  rw [star,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at u
  change (q:ℝ) * target k r ≤ _ at v
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at v
  have eq : (q:ℝ) = (k:ℝ)*r - 1 := by
    unfold q
    rw [Nat.cast_sub (by nlinarith : 1 ≤ k*r),Nat.cast_mul,Nat.cast_one]
  have h : (r:ℝ)-1 ≤ (q:ℝ)*failure k r := by linarith only [eq,u]
  have p := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega) : (1:ℝ) ≤ k))
  rw [PointShare, lowWeight, div_le_div_iff₀ kp
    (add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr))]
  apply (mul_le_mul_iff_right₀ qp).mp
  linarith only [p,v]
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordBoundary
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {ι : Type*} [Fintype ι] {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
  {c : Fin n → ℝ} {U : Row n → ℝ} {X : Row n} {i j : Fin n}
abbrev Kernel (n : ℕ) := Row n → Fin n → Fin n → ℝ
def Sym (q : Kernel n) : Prop := ∀ X i j, q X i j = q X j i
def flux (H : Row n → ℝ) (c : Fin n → ℝ) (X : Row n) (i j : Fin n) :=
  H (X.erase i) * (c j - c i)
def boundary (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ)
    (q : Kernel n) (F : ι → Kernel n) (a b : ι) :=
  avg (space r (Fin n)) fun X =>
    (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j * q X i j * (F a X i j * F b X i j)) / r
def Boundary (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) (F : ι → Kernel n) :=
  ∀ q, Sym q → (∀ X i j, 0 ≤ q X i j) → (∀ a, Sym (F a)) → Positive (boundary r H c U q F)
theorem Decreasing.erase (h : Decreasing H) (hi : i ∈ X) (hj : j ∈ X) (le : i ≤ j) :
    H (X.erase i) ≤ H (X.erase j) := by
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  have x := h (X.erase i) i j lt (mem_erase.mpr ⟨lt.ne.symm,hj⟩) (notMem_erase i X)
  rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨lt.ne,hi⟩)] at x
  exact x
theorem flux_add (h : Decreasing H) (hc : Antitone c) (hi : i ∈ X) (hj : j ∈ X) :
    0 ≤ flux H c X i j + flux H c X j i := by
  unfold flux
  rcases le_total i j with le | le
  · linarith only [mul_nonneg (sub_nonneg.mpr (h.erase hi hj le)) (sub_nonneg.mpr (hc le))]
  linarith only [mul_nonneg (sub_nonneg.mpr (h.erase hj hi le)) (sub_nonneg.mpr (hc le))]
theorem Pair.with_field (h : Pair k r G H) (hc : Antitone c)
    (hu : ∀ X ∈ G, 0 ≤ U X) (hi : i ∈ X) (hj : j ∈ X) :
    0 ≤ U X * ((flux H c X i j + flux H c X j i)/2) := by
  by_cases hx : X ∈ G
  · exact mul_nonneg (hu X hx) (div_nonneg (flux_add h.dec hc hi hj) (by norm_num))
  simp [flux,h.off hx hi,h.off hx hj]
theorem symmetrize (X : Row n) (w : Fin n → Fin n → ℝ) :
    (∑ i ∈ X, ∑ j ∈ X, w i j) = ∑ i ∈ X, ∑ j ∈ X, (w i j + w j i) / 2 := by
  simp only [← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun i j => w j i)]
  ring
theorem Pair.boundary (h : Pair k r G H) (hc : Antitone c)
    (hu : ∀ X ∈ G, 0 ≤ U X) (F : ι → Kernel n) : Boundary r H c U F := by
  intro q hq nz sym
  unfold Slice.boundary
  refine Positive.avg (space r (Fin n)) (fun X a b =>
    (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j * q X i j * (F a X i j * F b X i j)) / r) ?_
  intro X _
  let M := fun (i j : Fin n) (a b : ι) =>
    (U X * ((flux H c X i j + flux H c X j i)/2) * q X i j) *
      (F a X i j * F b X i j)
  have he (a b : ι) :
      (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j * q X i j * (F a X i j * F b X i j)) / r =
        (r:ℝ)⁻¹ * ∑ i ∈ X, ∑ j ∈ X, M i j a b := by
    rw [div_eq_inv_mul, symmetrize X (fun i j =>
      U X * flux H c X i j * q X i j * (F a X i j * F b X i j))]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold M
    rw [hq X j i, sym a X j i, sym b X j i]
    ring
  simp_rw [he]
  refine Positive.smul (Positive.sum X (fun i a b => ∑ j ∈ X, M i j a b) ?_) (by positivity)
  intro i hi
  refine Positive.sum X (M i) (fun j hj => ?_)
  exact (Positive.outer (fun a => F a X i j)).smul
    (mul_nonneg (h.with_field hc hu hi hj) (nz X i j))
theorem Pair.priced_boundary (h : Pair k r G H) (hr : 2 ≤ r) (hn : r < n)
    {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hu : ∀ X ∈ G, 0 ≤ U X) (F : ι → Kernel n) :
    Boundary r H (price r G H a b t) U F :=
  h.boundary (h.ordered hr hn ha hb ht) hu F
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordUpper
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {X : Row n}
def rate (n r : ℕ) := (r:ℝ) / (n-r:ℕ)
def slack (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (upWeight k r - K r univ (upperTest k r G H) X) / (rate n r * lowWeight (k+1) r)
def label (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  price r G H (upWeight k r) (lowWeight k r) (lowWeight (k+1) r)
def Localizes (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ∀ X ∈ G, 0 ≤ slack k r G H X ∧
    K r univ (nested (r-1) H) X ≤ target k r ∧
    rate n r * lowWeight (k+1) r * slack k r G H X ≤ upWeight k r
theorem off_size (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    n-r = k*r-1 ∧ r < n ∧ 2*r ≤ n := by
  have cap := (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  rw [Nat.succ_mul] at pop
  omega
theorem rate_pos (hr : 2 ≤ r) (hn : r < n) : 0 < rate n r :=
  div_pos (by exact_mod_cast (show 0 < r by omega)) (by exact_mod_cast Nat.sub_pos_of_lt hn)
theorem Pair.off_upper (h : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (hx : X ∈ G) :
    K r univ (upperTest k r G H) X ≤ upWeight k r ∧
    K r univ (nested (r-1) H) X ≤ target k r := by
  have eq : Xᶜ.card = k*r-1 := by
    rw [card_compl,Fintype.card_fin,h.uniform _ hx,(off_size hk hr pop).1]
  have size : r ≤ Xᶜ.card := by rw [eq]; exact (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have sup : K (r-1) univ H X ≤ K (r-1) univ (ind (Positives H)) X :=
    avg_mono fun Y _ => h.dom Y
  rw [K_count h.pos_uniform,eq] at sup
  rw [K_test size, K_count h.uniform, eq, K_nested (S := univ) (X := X) size]
  constructor
  · have u := comparison hk hr _ _
      (row_bound hk (by omega) pop ls h.shifted h.uniform h.pos_sub hx)
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left sup (low_pos hk hr).le) _) u
  exact sup.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast row_lower hk hr pop ls h.shifted h.uniform h.pos_sub hx)
    (Nat.cast_nonneg _))
theorem Pair.localizes (h : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) : Localizes k r G H := by
  intro X hx
  obtain ⟨le,t⟩ := h.off_upper hk hr pop ls hx
  have pos := mul_pos (rate_pos hr (off_size hk hr pop).2.1) (low_pos (by omega : 2 ≤ k+1) hr)
  refine ⟨div_nonneg (sub_nonneg.mpr le) pos.le,t,?_⟩
  rw [slack, mul_div_cancel₀ _ pos.ne']
  refine sub_le_self _ (div_nonneg (sum_nonneg fun Z _ => ?_) (Nat.cast_nonneg _))
  apply add_nonneg
  · apply mul_nonneg (up_nonneg hk hr)
    unfold ind
    split <;> norm_num
  apply mul_nonneg (low_pos hk hr).le
  exact div_nonneg (sum_nonneg fun Y _ => (h.range Y).1) (Nat.cast_nonneg _)
theorem Pair.boundary_test {ι : Type*} [Fintype ι] (h : Pair (k+1) r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (F : ι → Kernel n) :
    Boundary r H (label k r G H) (slack k r G H) F ∧
    Boundary r H (label k r G H) (fun _ => 1) F := by
  have e {U : Row n → ℝ} := h.priced_boundary (ι := ι) (U := U) hr (off_size hk hr pop).2.1 (up_nonneg hk hr)
    (low_pos hk hr).le (low_pos (by omega : 2 ≤ k+1) hr).le
  exact ⟨e (U := slack k r G H) (fun X hx => (h.localizes hk hr pop ls X hx).1) F,
    e (U := fun _ => 1) (fun _ _ => zero_le_one) F⟩
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordOutside
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r q : ℕ} {G : Family n} {H : Row n → ℝ} {Y : Row n}
def LowerBound (k r : ℕ) (g h : ℝ) :=
  Score k r g h ≤ upWeight k r - (1:ℝ)/k * (upWeight k r - h)
def Away (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ∀ Y, 0 < H Y → LowerBound k r (K r univ (ind G) Y) (K (r-1) univ H Y)
theorem lower_arithmetic (hk : 2 ≤ k) (hr : 2 ≤ r) {d c g h : ℝ}
    (score : Score k r d c ≤ upWeight k r) (sub : h ≤ c)
    (split : g = (1-1/(k:ℝ))*d + 1/(k:ℝ)*c) : LowerBound k r g h := by
  have one : (1:ℝ)/k ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (show 1 ≤ k by omega)) (by positivity)
  have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (point_share hk hr :
    (1:ℝ)/k ≤ lowWeight k r)) (sub_nonpos.mpr sub)
  have f := mul_le_mul_of_nonneg_left score (sub_nonneg.mpr one)
  rw [LowerBound,split]
  unfold Score upWeight at f ⊢
  linarith only [e,f]
theorem diagonal_lower {G L : Family (q+1)} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (size : q = k*r-1) (ls : LSStatement k r)
    (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = r)
    (ul : ∀ Y ∈ L, Y.card = r-1) (free : ¬ G.HasHypergraphMatching k)
    (ins : Twin.Completes G L) {h : ℝ} (le : h ≤ density (r-1) L) :
    LowerBound k r (density r G) h := by
  have room : r ≤ q := (ChordCut.room hk hr size).trans (Nat.sub_le _ _)
  have link := link_bound (by omega : 1 ≤ r-1) (by omega : r-1 ≤ q) G L
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)]) ul ins
  have rank : r-1+1 = r := by omega
  have elig : Twin.part G true ⊆ Twin.eligible k r (Twin.part G false) := by
    have e := Twin.first_link (by omega : 1 ≤ k) sh (r := r-1) (by rwa [rank]) free
    rwa [rank] at e
  have del := Twin.delete_uniform ug
  have posk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have posr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have share : (r:ℝ)/(q+1) = 1/(k:ℝ) := by
    have e : (q:ℝ)+1 = (k:ℝ)*r := by
      exact_mod_cast (show q+1 = k*r by omega)
    rw [e]
    field_simp
  refine lower_arithmetic hk hr (d := density r (Twin.part G false)) ?_ (le.trans link) ?_
  · subst q
    apply comparison hk hr
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card elig)) _)
      (ls _ (Twin.part_shifted sh false) del)
  rw [density_split (by omega : 1 ≤ r) room,share]
theorem restrict_completes {L : Family n} (e : Fin q ↪o Fin n) (ins : Twin.Completes G L) :
    Twin.Completes (restrict e G) (restrict e L) := by
  intro X hx i off
  rw [mem_restrict,map_insert]
  exact ins _ (mem_restrict.mp hx) _ (by rwa [mem_map'])
theorem density_restrict {e : Fin q ↪o Fin n} (im : univ.map e.toEmbedding = Yᶜ)
    (ug : ∀ X ∈ G, X.card = r) :
    density r (restrict e G) = K r univ (ind G) Y := by
  have e' : Yᶜ.card = q := by rw [← im,card_map,card_univ,Fintype.card_fin]
  rw [K_count ug,e',density,restrict_card im]
theorem Pair.off_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) : Away k r G H := by
  classical
  intro Y hy
  obtain ⟨my,_,free⟩ := mem_filter.mp (p.support Y hy)
  have size := Twin.in_layer.mp my
  rw [Nat.add_sub_cancel] at free
  let q := k*r-1
  have sz : Yᶜ.card = q+1 := by
    rw [card_compl,Fintype.card_fin,size,pop,Nat.succ_mul]
    unfold q
    have : 1 ≤ k*r := by nlinarith
    omega
  let e := Yᶜ.orderEmbOfFin sz
  have im : univ.map e.toEmbedding = Yᶜ := map_orderEmbOfFin_univ _ _
  have sup : K (r-1) univ H Y ≤ K (r-1) univ (ind (Positives H)) Y :=
    avg_mono fun Z _ => p.dom Z
  have ins : Twin.Completes G (Positives H) := fun _ h _ a => p.insert (mem_filter.mp h).2 a
  rw [← density_restrict im p.uniform]
  apply diagonal_lower hk hr rfl ls (restrict_shifted e p.shifted) (restrict_uniform e p.uniform)
    (restrict_uniform e p.pos_uniform) (restrict_free im free) (restrict_completes e ins)
  rwa [density_restrict im p.pos_uniform]
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordExtend
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {Y : Row n}
def extend (Y : Row n) (f : Row n → ℝ) :=
  avg (layer 1 Yᶜ) (fun I => f (Y ∪ I))
def secondField (r : ℕ) (H : Row n → ℝ) (X : Row n) :=
  (mean (r-1) H - K r univ (nested (r-1) H) X) / rate n r
def LowerLocalizes (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ∀ Y, 0 < H Y →
    1/(k:ℝ) / (rate n r * lowWeight (k+1) r) *
      (upWeight k r - mean (r-1) H + rate n r * extend Y (secondField r H))
        ≤ extend Y (slack k r G H)
theorem outside_union (Y I : Row n) : univ \ (Y ∪ I) = Yᶜ \ I := by
  ext x
  simp [not_or]
theorem extend_K (h : 1+r ≤ Yᶜ.card) (f : Row n → ℝ) :
    extend Y (K r univ f) = K r univ f Y := by
  unfold extend K
  simp_rw [outside_union]
  exact avg_disj_marginal Yᶜ 1 r h f
theorem extend_affine (h : 1+r ≤ Yᶜ.card) (f : Row n → ℝ) (a b : ℝ) :
    extend Y (fun X => (a - K r univ f X)/b) = (a - K r univ f Y)/b := by
  rw [← extend_K h f]
  unfold extend
  have ne : (layer 1 Yᶜ).Nonempty := powersetCard_nonempty.mpr (by omega)
  simp_rw [div_eq_mul_inv]
  rw [avg_mul_right,avg_sub,avg_const ne]
theorem Pair.off_size_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (hy : 0 < H Y) : Yᶜ.card = k*r ∧ 1+r ≤ Yᶜ.card := by
  have card : Y.card = r-1 := p.pos_uniform Y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  rw [card_compl,Fintype.card_fin,card,pop,Nat.succ_mul]
  have : 1+r ≤ k*r := by nlinarith
  omega
theorem Pair.lower_localizes (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) : LowerLocalizes k r G H := by
  intro Y hy
  have room := (p.off_size_lower hk hr pop hy).2
  have c : r ≤ Yᶜ.card := by omega
  have pos := rate_pos hr (off_size hk hr pop).2.1
  have lb := low_pos (by omega : 2 ≤ k+1) hr
  have h := p.off_lower hk hr pop ls Y hy
  unfold LowerBound at h
  unfold secondField slack
  rw [extend_affine room,extend_affine room,K_test c,K_nested (S := univ) (X := Y) c,
    mul_div_cancel₀ _ pos.ne',div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right (mul_pos pos lb)).mpr (by linarith only [h])
theorem weighted_extend (room : 1+r ≤ Yᶜ.card) (u : Fin n → ℝ) (f : Row n → ℝ) :
    (avg (layer 1 Yᶜ) fun I => lin u I * K r univ f (Y ∪ I)) =
      avg (layer r Yᶜ) (fun Z => f Z * ((lin u Yᶜ - lin u Z) / (Yᶜ.card-r:ℕ))) := by
  have e := avg_disj_comm Yᶜ 1 r (fun I Z => lin u I * f Z)
  simp only [avg_mul_left,avg_mul_right] at e
  unfold K
  simp_rw [outside_union]
  rw [e]
  apply avg_congr
  intro Z hZ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hZ
  have card : (Yᶜ \ Z).card = Yᶜ.card-r := by rw [card_sdiff_of_subset sub,sz]
  have big : 1 ≤ (Yᶜ \ Z).card := by omega
  have sum : lin u (Yᶜ \ Z) = lin u Yᶜ - lin u Z := by
    exact eq_sub_of_add_eq (sum_sdiff sub)
  rw [EMC.Spec.restricted_lin _ big, card,sum, Nat.cast_one]
  ring
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordCoupling
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {α : Type*} [DecidableEq α] {s : Finset α} {n t r : ℕ}
def JointAvg (r : ℕ) (f : Row n → Row n → ℝ) :=
  avg (space r (Fin n)) fun X => avg (layer (r-1) X) (f X)
def Couples (n r : ℕ) : Prop :=
  ∀ f : Row n → Row n → ℝ,
    JointAvg r f = avg (space (r-1) (Fin n)) (fun Y => extend Y (fun X => f X Y))
theorem complement (h : r+t = s.card) (f : Finset α → ℝ) :
    avg (layer r s) (fun X => f (s \ X)) = avg (layer t s) f := by
  rw [← avg_disj_marginal _ _ _ h.le]
  refine avg_congr fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have e : (s \ X).card = t := by rw [card_sdiff_of_subset sub,sz]; omega
  rw [← e,layer,powersetCard_self,avg,sum_singleton,card_singleton,Nat.cast_one,div_one]
theorem couples (hr : 1 ≤ r) (hn : r ≤ n) : Couples n r := by
  intro f
  let S := (univ : Finset (Fin n))
  have sz : n-r+r = S.card := by simp [S, Nat.sub_add_cancel hn]
  have e := avg_disj_comm S (n-r) (r-1) (fun C Y => f (S \ C) Y)
  unfold JointAvg space
  rw [← complement sz (fun X => avg (layer (r-1) X) (f X)), e]
  refine avg_congr fun Y hy => ?_
  have size := (mem_powersetCard.mp hy).2
  have cap : 1 + (n-r) = (S \ Y).card := by
    rw [card_sdiff_of_subset (subset_univ Y),size,card_univ,Fintype.card_fin]; omega
  rw [← complement cap]
  apply avg_congr
  intro I _
  have split : S \ ((S \ Y) \ I) = Y ∪ I := by
    ext x
    by_cases h : x ∈ Y <;> simp [S,h]
  rw [split]
theorem adj_extend (hr : 1 ≤ r) (hn : r ≤ n) (H f : Row n → ℝ) :
    ip r (nested (r-1) H) f = ip (r-1) H (fun Y => extend Y f) := by
  have h := couples hr hn (fun X Y => H Y * f X)
  unfold JointAvg extend at h
  simp only [avg_mul_right,avg_mul_left] at h
  exact h
theorem lower_identity (hn : r ≤ n) (H : Row n → ℝ) :
    mean r (nested (r-1) H) = mean (r-1) H :=
  avg_inc_marginal (by simpa using hn : r ≤ (univ : Finset (Fin n)).card) (Nat.sub_le r 1) H
theorem extend_constant {Y : Row n} (room : 1 ≤ Yᶜ.card) (a : ℝ) :
    extend Y (fun _ => a) = a := avg_const (powersetCard_nonempty.mpr room) a
theorem extend_lin {Y : Row n} (room : 1 ≤ Yᶜ.card) (c : Fin n → ℝ) :
    extend Y (lin c) = lin c Y + lin c Yᶜ / Yᶜ.card := by
  have e : extend Y (lin c) = avg (layer 1 Yᶜ) (fun I => lin c Y + lin c I) := by
    apply avg_congr
    intro I hI
    have d := subset_compl_iff_disjoint_left.mp (mem_powersetCard.mp hI).1
    exact sum_union d
  rw [e,avg_add,avg_const (powersetCard_nonempty.mpr room),EMC.Spec.restricted_lin _ room,
    Nat.cast_one,one_div,div_eq_inv_mul]
theorem off_conditional {k : ℕ} {G : Family n} {H : Row n → ℝ}
    (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (q : Row n → ℝ) (hq : ∀ Y, 0 ≤ q Y) :
    0 ≤ JointAvg r (fun X Y => H Y * q Y * (slack k r G H X -
      1/(k:ℝ) / (rate n r * lowWeight (k+1) r) *
        (upWeight k r - mean (r-1) H + rate n r * secondField r H X))) := by
  rw [couples (by omega : 1 ≤ r) (off_size hk hr pop).2.1.le]
  refine div_nonneg (sum_nonneg fun Y _ => ?_) (Nat.cast_nonneg _)
  unfold extend
  rw [avg_mul_left]
  by_cases hy : 0 < H Y
  · have h := p.lower_localizes hk hr pop ls Y hy
    have cap : 1 ≤ Yᶜ.card := le_trans (Nat.le_add_right _ _) (p.off_size_lower hk hr pop hy).2
    rw [avg_sub,avg_mul_left,avg_add,avg_const (powersetCard_nonempty.mpr cap),avg_mul_left]
    exact mul_nonneg (mul_nonneg hy.le (hq _)) (sub_nonneg.mpr h)
  have he := le_antisymm (le_of_not_gt hy) (p.range Y).1
  simp [he]
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordTransport
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n r : ℕ} {Y : Row n}
def Transport (n r : ℕ) : Prop :=
  ∀ (u : Fin n → ℝ) (Q f : Row n → ℝ),
    ((n-(r-1)-r:ℕ):ℝ) * JointAvg r
      (fun X Y => Q Y * (lin u X - lin u Y) * K r univ f X) =
    ip (r-1) (fun Y => Q Y * (lin u univ - lin u Y)) (K r univ f) -
      ip (r-1) Q (K r univ (fun Z => f Z * lin u Z))
theorem spare (hr : 1 ≤ r) (hn : 2*r ≤ n) (hy : Y ∈ space (r-1) (Fin n)) :
    1+r ≤ Yᶜ.card ∧ Yᶜ.card-r = n-(r-1)-r := by
  rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hy).2]
  omega
theorem conditional_transport (room : 1+r ≤ Yᶜ.card) (u : Fin n → ℝ)
    (a : ℝ) (f : Row n → ℝ) :
    ((Yᶜ.card-r:ℕ):ℝ) * extend Y (fun X => a * (lin u X - lin u Y) * K r univ f X) =
    a * (lin u univ - lin u Y) * K r univ f Y -
      a * K r univ (fun Z => f Z * lin u Z) Y := by
  have pos : (0:ℝ) < (Yᶜ.card-r:ℕ) := by exact_mod_cast (show 0 < Yᶜ.card-r by omega)
  have e : extend Y (fun X => a * (lin u X - lin u Y) * K r univ f X) =
      avg (layer 1 Yᶜ) (fun I => a * (lin u I * K r univ f (Y ∪ I))) := by
    refine avg_congr fun I hI => ?_
    have d := subset_compl_iff_disjoint_left.mp (mem_powersetCard.mp hI).1
    dsimp only
    rw [show lin u (Y ∪ I) = lin u Y + lin u I from sum_union d,add_sub_cancel_left,mul_assoc]
  have sum : lin u Yᶜ = lin u univ - lin u Y := sum_outside u Y
  rw [e,avg_mul_left,weighted_extend room u f,sum]
  change _ = _ * avg (layer r Yᶜ) f -
    a * avg (layer r Yᶜ) (fun Z => f Z * lin u Z)
  rw [← mul_assoc, ← avg_mul_left, ← avg_mul_left, ← avg_mul_left, ← avg_sub]
  refine avg_congr fun Z _ => ?_
  field_simp
theorem transport (hr : 1 ≤ r) (hn : 2*r ≤ n) : Transport n r := by
  intro u Q f
  rw [couples hr (by omega : r ≤ n)]
  unfold ip EMC.Spec.dot
  rw [← avg_mul_left, ← avg_sub]
  refine avg_congr fun Y hy => ?_
  obtain ⟨room,e⟩ := spare hr hn hy
  rw [← e]
  exact conditional_transport room u (Q Y) f
theorem joint_K (hr : 1 ≤ r) (hn : 2*r ≤ n) (Q f : Row n → ℝ) :
    JointAvg r (fun X Y => Q Y * K r univ f X) =
      ip (r-1) Q (K r univ f) := by
  rw [couples hr (by omega : r ≤ n)]
  refine avg_congr fun Y hy => ?_
  unfold extend
  rw [avg_mul_left]
  exact congrArg (Q Y * ·) (extend_K (spare hr hn hy).1 f)
theorem weighted_nested (hr : 1 ≤ r) (hn : 2*r ≤ n) (Q f : Row n → ℝ) :
    ip r (nested (r-1) Q) (K r univ f) = ip (r-1) Q (K r univ f) := by
  rw [adj_extend hr (by omega : r ≤ n)]
  exact avg_congr fun _ hy => congrArg (_ * ·) (extend_K (spare hr hn hy).1 f)
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordTransfer
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n r : ℕ}
def Transferred (n r : ℕ) : Prop :=
  ∀ (u : Fin n → ℝ) (Q f : Row n → ℝ),
    ((n-(r-1)-r:ℕ):ℝ) * JointAvg r
      (fun X Y => Q Y * (lin u X - lin u Y) * K r univ f X) =
    JointAvg r (fun X Y => Q Y * (lin u univ - lin u Y) * K r univ f X) -
    mean (r-1) Q * mean r (fun Z => f Z * lin u Z) +
    rate n r * ip r (secondField r Q) (fun Z => f Z * lin u Z)
theorem second_eq (hn : r ≤ n) (Q : Row n → ℝ) :
    secondField r Q = D r (nested (r-1) Q) := by
  ext X
  rw [D,Fintype.card_fin,ratio_one,lower_identity hn]
  rfl
theorem upper_to_lower (hr : 1 ≤ r) (hn : 2*r ≤ n) (Q f : Row n → ℝ) :
    ip (r-1) Q (K r univ f) = mean (r-1) Q * mean r f -
      rate n r * ip r (secondField r Q) f := by
  have pos : 0 < rate n r := div_pos (by positivity)
    (by exact_mod_cast (show 0 < n-r by omega))
  rw [← weighted_nested hr hn]
  unfold ip space
  rw [comm _ _ (K r univ f), dotK]
  unfold dot secondField mean
  simp only [← avg_mul_left,← avg_sub,space]
  refine avg_congr fun X _ => ?_
  field_simp
  ring
theorem transferred (hr : 1 ≤ r) (hn : 2*r ≤ n) : Transferred n r := by
  intro u Q f
  rw [transport hr hn u Q f,
    ← joint_K hr hn (fun Y => Q Y * (lin u univ - lin u Y)) f,
    upper_to_lower hr hn]
  ring
theorem arbitrary_linear (hr : 1 ≤ r) (hn : r < n) (T : Row n → ℝ) (u : Fin n → ℝ) :
    ip r T (lin u) =
    (r:ℝ) / n * mean r T * lin u univ + kap n r * ∑ i, u i * coeff r T i := by
  have size : r < Fintype.card (Fin n) := by simpa
  unfold ip mean dot space
  rw [avg_mul_lin_sum]
  simp_rw [avg_mul_coord hr size, Fintype.card_fin, mul_add, sum_add_distrib,
    ← sum_mul, lin, mul_sum]
  congr 1
  · rw [← mul_sum]; ring
  exact sum_congr rfl fun i _ => by ring
theorem linear_mean (hn : r ≤ n) (u : Fin n → ℝ) :
    mean r (lin u) = (r:ℝ) / n * lin u univ := by
  have h := avg_mul_lin_sum r (fun _ : Row n => (1:ℝ)) u
  unfold mean space lin
  simpa only [one_mul,mul_one,avg_coord (show r ≤ Fintype.card (Fin n) by simpa),
    Fintype.card_fin,← sum_mul, mul_comm,lin] using h
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordContraction
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
def charge (k r : ℕ) (G : Family n) (H : Row n → ℝ) (Z : Row n) :=
  (upWeight k r - upperTest k r G H Z) / (rate n r * lowWeight (k+1) r)
def avgSlack (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  (upWeight k r - mean r (upperTest k r G H)) / (rate n r * lowWeight (k+1) r)
def mixed (k r : ℕ) (G : Family n) (H Q : Row n → ℝ) (u : Fin n → ℝ) :=
  ip r (secondField r Q)
    (fun Z => (upWeight k r - upperTest k r G H Z) * lin u Z) / lowWeight (k+1) r
def Contraction (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop :=
  ∀ (u : Fin n → ℝ) (Q : Row n → ℝ),
    ((n-(r-1)-r:ℕ):ℝ) * JointAvg r
      (fun X Y => Q Y * (lin u X - lin u Y) * slack k r G H X) =
    JointAvg r (fun X Y => Q Y * (lin u univ - lin u Y) * slack k r G H X) -
    mean (r-1) Q * (avgSlack k r G H * ((r:ℝ) / n) * lin u univ -
        kap n r * (∑ i, u i * label k r G H i) / rate n r) + mixed k r G H Q u
theorem charge_K (hn : 2*r ≤ n) {X : Row n} (hx : X ∈ space r (Fin n)) :
    K r univ (charge k r G H) X = slack k r G H X := by
  have room : r ≤ (univ \ X).card := by
    rw [card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp hx).2,
      card_univ,Fintype.card_fin]; omega
  unfold charge slack K
  simp only [div_eq_mul_inv,avg_mul_right,avg_sub,avg_const (powersetCard_nonempty.mpr room)]
theorem charge_product (hn : 2*r ≤ n) (W : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => W X Y * K r univ (charge k r G H) X) =
      JointAvg r (fun X Y => W X Y * slack k r G H X) :=
  avg_congr fun _ hx => avg_congr fun _ _ => congrArg (_ * ·) (charge_K hn hx)
theorem charge_mean (hr : 1 ≤ r) (hn : r < n)
    (G : Family n) (H : Row n → ℝ) (k : ℕ) (u : Fin n → ℝ) :
    mean r (fun Z => charge k r G H Z * lin u Z) =
      avgSlack k r G H * ((r:ℝ) / n) * lin u univ -
        kap n r * (∑ i, u i * label k r G H i) / rate n r := by
  have av : mean r (fun Z => charge k r G H Z * lin u Z) =
      (upWeight k r * mean r (lin u) - ip r (upperTest k r G H) (lin u)) /
        (rate n r * lowWeight (k+1) r) := by
    unfold charge ip dot mean
    simp only [div_mul_eq_mul_div]
    rw [← avg_mul_left,← avg_sub,div_eq_mul_inv,← avg_mul_right]
    exact avg_congr fun _ _ => by simp only [div_eq_mul_inv, sub_mul]
  rw [av,linear_mean hn.le,arbitrary_linear hr hn,avgSlack]
  have la : ∑ i, u i * label k r G H i =
      (∑ i, u i * coeff r (upperTest k r G H) i) / lowWeight (k+1) r := by
    simp only [label,price,upperTest,← mul_div_assoc,← sum_div]
  rw [la]
  simp only [div_eq_mul_inv,mul_inv]
  ring
theorem charge_mixed (hr : 2 ≤ r) (hn : r < n) (Q : Row n → ℝ) (u : Fin n → ℝ) :
    rate n r * ip r (secondField r Q) (fun Z => charge k r G H Z * lin u Z) =
      mixed k r G H Q u := by
  unfold mixed ip dot charge
  rw [← avg_mul_left,div_eq_mul_inv,← avg_mul_right]
  refine avg_congr fun X _ => ?_
  dsimp only
  have h := rate_pos hr hn
  rw [div_eq_mul_inv,mul_inv]
  field_simp
theorem contraction (hr : 2 ≤ r) (hn : 2*r ≤ n) : Contraction k r G H := by
  intro u Q
  have pos : 1 ≤ r := by omega
  have size : r < n := by omega
  have h := transferred pos hn u Q (charge k r G H)
  rw [charge_product hn (fun X Y => Q Y * (lin u X - lin u Y)),
    charge_product hn (fun _ Y => Q Y * (lin u univ - lin u Y)),
    charge_mean pos size, charge_mixed hr size] at h
  exact h
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordFlux
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H U : Row n → ℝ} {c : Fin n → ℝ}
def moment (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) (a : ℝ) :=
  JointAvg r (fun X Y => H Y * (lin c X - a * (lin c X - lin c Y)) * U X)
def deleted (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) :=
  JointAvg r (fun X Y => H Y * (lin c X - lin c Y) * U X)
def variance (r : ℕ) (c : Fin n → ℝ) := kap n r * ∑ i, c i ^ 2
theorem variance_eq (hr : 1 ≤ r) (hn : r < n) (hc : ∑ i, c i = 0) :
    variance r c = mean r (fun X => lin c X ^ 2) := by
  simpa only [variance, mean, space, Fintype.card_fin] using
    (avg_lin_sq hr (show r < Fintype.card (Fin n) by simpa) hc).symm
theorem delete_avg {X : Row n} (hr : 1 ≤ r) (hx : X.card = r) (q : Row n → ℝ) :
    avg (layer (r-1) X) q = (∑ i ∈ X, q (X.erase i)) / r := by
  rw [← complement (show 1+(r-1) = X.card by omega),layer,powersetCard_one,avg,
    card_map,hx,sum_map]
  simp [sdiff_singleton_eq_erase]
theorem flux_eq (hr : 1 ≤ r) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) :
    moment r H c U r = avg (space r (Fin n)) fun X =>
        (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j) / r := by
  refine avg_congr fun X hx => ?_
  have h := (mem_powersetCard.mp hx).2
  rw [delete_avg hr h]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have e : lin c X - lin c (X.erase i) = c i := by
    unfold lin
    rw [sum_erase_eq_sub hi]
    ring
  dsimp only
  rw [e]
  unfold flux lin
  rw [← mul_sum, ← mul_sum, sum_sub_distrib,sum_const,nsmul_eq_mul,h]
  ring
theorem Pair.moment_nonneg (p : Pair k r G H) (hr : 1 ≤ r)
    (hc : Antitone c) (hu : ∀ X ∈ G, 0 ≤ U X) :
    0 ≤ moment r H c U r := by
  rw [flux_eq hr]
  refine div_nonneg (sum_nonneg fun X _ => div_nonneg ?_ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  rw [symmetrize X (fun i j => U X * flux H c X i j)]
  refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
  rw [← mul_add, mul_div_assoc]
  exact p.with_field hc hu hi hj
theorem moment_affine (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) (a : ℝ) :
    moment r H c U a = moment r H c U 0 - a * deleted r H c U := by
  unfold moment deleted JointAvg
  simp only [← avg_mul_left,← avg_sub]
  exact avg_congr fun _ _ => avg_congr fun _ _ => by ring
theorem neg_lower (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ)
    (hc : ∑ i, c i = 0) :
    JointAvg r (fun X Y => H Y * (lin c univ - lin c Y) * U X) =
      deleted r H c U - moment r H c U 0 := by
  unfold moment deleted JointAvg
  rw [← avg_sub]
  refine avg_congr fun _ _ => ?_
  rw [← avg_sub]
  refine avg_congr fun _ _ => ?_
  dsimp only
  rw [show lin c univ = 0 from hc]
  ring
end Erdos1020.Slice
end
end

