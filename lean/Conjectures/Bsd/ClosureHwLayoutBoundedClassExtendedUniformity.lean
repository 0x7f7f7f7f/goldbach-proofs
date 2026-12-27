import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

/- Bounded-class uniformity over all layouts for the HW Budgets
assembly. Fix uniform input parameters: a slot and step count cap
n, a scalar cap K0 at least one, and a positive grid step delta0
at most one. Every layout, of any slot and step shape and in any
family whatsoever, whose slot and step counts are at most n,
whose slot b, m, length and taxLog, cover, cost, return prime
and step primes are all capped by K0 in absolute value, and
whose slot length, b and m lie on the delta0 integer grid,
satisfies one explicit uniform conclusion with
K = (n+1) * (K0^4 + K0^2 + K0 + 1) and delta = delta0^2:
all slot products, b, m, lengths and taxLogs, cover, cost,
return and step primes are capped by K, distinct slot lengths
number at most the slot count, delta separates distinct slot
lengths and floors every nonzero slot length, product, b and m,
cover and cost obey the ratio bounds, and the aggregate sums
of slot products, squared slot products, absolute b, m, length
and taxLog, step primes, and return plus step primes are all
capped by K. This is the bounded-parameter form of uniformity
over all layouts needed by Budgets and pillar proofs: the cap
and floor depend only on the uniform input parameters, not on
the family. It does not prove that actual layouts satisfy the
bounded-class hypotheses, nor uniform Budgets, nor any pillar. -/

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly

theorem Conjectures.Bsd.ClosureHwLayoutBoundedClassExtendedUniformity :
    (∀ {α : Type} {I E : α → Type} [∀ a, Fintype (I a)] [∀ a, Fintype (E a)] (L : ∀ a, OAI.NumberTheory.RankCircuits.Assembly.Layout (I a) (E a)) (n : ℕ) (K0 δ0 : ℝ), 1 ≤ K0 → 0 < δ0 → δ0 ≤ 1 → (∀ a, ((Finset.univ : Finset (I a × Bool)).card ≤ n ∧ (Finset.univ : Finset (E a)).card ≤ n ∧ (∀ j : I a × Bool, |((L a).slot j).b| ≤ K0 ∧ |((L a).slot j).m| ≤ K0 ∧ |((L a).slot j).ℓ| ≤ K0 ∧ |((L a).slot j).taxLog (L a).d| ≤ K0 ∧ (∃ u : ℤ, ((L a).slot j).ℓ = (u : ℝ) * δ0) ∧ (∃ u : ℤ, ((L a).slot j).b = (u : ℝ) * δ0) ∧ (∃ u : ℤ, ((L a).slot j).m = (u : ℝ) * δ0)) ∧ |(L a).cover| ≤ K0 ∧ |(L a).cost| ≤ K0 ∧ ((L a).ret.p.val : ℝ) ≤ K0 ∧ (∀ x : E a, (((L a).step x).q.1.val : ℝ) ≤ K0) ∧ |(L a).d.η| ≤ K0 ∧ ((L a).d.N : ℝ) ≤ K0 ∧ (∃ u : ℤ, (L a).d.η = (u : ℝ) * δ0))) → ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ K = ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) ∧ δ = δ0 ^ 2 ∧ ∀ a, ((∀ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m ≤ K ∧ ((L a).slot j).b ≤ K ∧ ((L a).slot j).m ≤ K ∧ |((L a).slot j).ℓ| ≤ K ∧ ((L a).slot j).taxLog (L a).d ≤ K) ∧ (L a).cover ≤ K ∧ (L a).cost ≤ K ∧ ((L a).ret.p.val : ℝ) ≤ K ∧ (∀ x : E a, (((L a).step x).q.1.val : ℝ) ≤ K) ∧ ((Finset.univ.image (fun j : I a × Bool => ((L a).slot j).ℓ)).card : ℝ) ≤ ((Finset.univ : Finset (I a × Bool)).card : ℝ) ∧ (∀ j1 j2 : I a × Bool, ((L a).slot j1).ℓ ≠ ((L a).slot j2).ℓ → δ ≤ |((L a).slot j1).ℓ - ((L a).slot j2).ℓ|) ∧ (∀ j : I a × Bool, ((L a).slot j).ℓ ≠ 0 → δ ≤ |((L a).slot j).ℓ|) ∧ (∀ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m ≠ 0 → δ ≤ |((L a).slot j).b * ((L a).slot j).m|) ∧ (∀ j : I a × Bool, ((L a).slot j).b ≠ 0 → δ ≤ |((L a).slot j).b|) ∧ (∀ j : I a × Bool, ((L a).slot j).m ≠ 0 → δ ≤ |((L a).slot j).m|) ∧ (L a).cover ≤ K * (|(L a).cost| + 1) ∧ (L a).cost ≤ K * (|(L a).cover| + 1) ∧ (∑ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m) ≤ K ∧ (∑ j : I a × Bool, (((L a).slot j).b * ((L a).slot j).m) ^ 2) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).b|) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).m|) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).ℓ|) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).taxLog (L a).d|) ≤ K ∧ (∑ x : E a, (((L a).step x).q.1.val : ℝ)) ≤ K ∧ ((L a).ret.p.val : ℝ) + (∑ x : E a, (((L a).step x).q.1.val : ℝ)) ≤ K ∧ |(L a).d.η| ≤ K ∧ ((L a).d.N : ℝ) ≤ K ∧ ((L a).d.η ≠ 0 → δ ≤ |(L a).d.η|) ∧ |(L a).cover| ≤ K ∧ |(L a).cost| ≤ K)) := by
  intro α I E _ _ L n K0 δ0 hK0 hδ0 hδ01 h
  have hK0nn : (0 : ℝ) ≤ K0 := by linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hB1 : (1 : ℝ) ≤ K0 ^ 4 + K0 ^ 2 + K0 + 1 := by
    nlinarith [sq_nonneg K0, pow_nonneg hK0nn 4]
  have hBK0 : K0 ≤ K0 ^ 4 + K0 ^ 2 + K0 + 1 := by
    nlinarith [sq_nonneg K0, pow_nonneg hK0nn 4]
  have hBK2 : K0 ^ 2 ≤ K0 ^ 4 + K0 ^ 2 + K0 + 1 := by
    nlinarith [pow_nonneg hK0nn 4]
  have hBK4 : K0 ^ 4 ≤ K0 ^ 4 + K0 ^ 2 + K0 + 1 := by
    nlinarith [sq_nonneg K0]
  have hK1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) :=
    le_trans hB1 (le_mul_of_one_le_left (by linarith) (by linarith))
  have hKK0 : K0 ≤ ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) :=
    le_trans hBK0 (le_mul_of_one_le_left (by linarith) (by linarith))
  have hnK : ∀ c : ℝ, 0 ≤ c → c ≤ K0 ^ 4 + K0 ^ 2 + K0 + 1 →
      (n : ℝ) * c ≤ ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) := by
    intro c hc hcB
    exact mul_le_mul (by linarith) hcB hc (by linarith)
  have hδδ0 : δ0 ^ 2 ≤ δ0 := by nlinarith
  have hgrid : ∀ x : ℝ, (∃ u : ℤ, x = (u : ℝ) * δ0) → x ≠ 0 →
      δ0 ≤ |x| := by
    intro x ⟨u, hu⟩ hx
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
      exact hx hu
    have h1 : (1 : ℝ) ≤ |(u : ℝ)| := by
      have hzi : (1 : ℤ) ≤ |u| := by
        rcases lt_or_gt_of_ne hu0 with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      exact_mod_cast hzi
    rw [hu, abs_mul, abs_of_pos hδ0]
    calc δ0 = 1 * δ0 := by ring
      _ ≤ |(u : ℝ)| * δ0 :=
        mul_le_mul_of_nonneg_right h1 hδ0.le
  have hsum : ∀ {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ),
      0 ≤ c → (∀ i, f i ≤ c) →
      (Finset.univ : Finset ι).card ≤ n →
      (∑ i, f i) ≤ (n : ℝ) * c := by
    intro ι _ f c hc hf hcard
    calc (∑ i, f i) ≤ ∑ _i : ι, c :=
          Finset.sum_le_sum fun i _ => hf i
      _ = ((Finset.univ : Finset ι).card : ℝ) * c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * c :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc
  refine ⟨((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1), δ0 ^ 2, hK1, by positivity, by nlinarith, rfl, rfl,
    fun a => ?_⟩
  obtain ⟨hcardI, hcardE, hslot, hcover0, hcost0, hret0, hstep0, hη0, hN0, hηgrid⟩ := h a
  have hbm : ∀ j : I a × Bool,
      ((L a).slot j).b * ((L a).slot j).m ≤ K0 ^ 2 := by
    intro j
    obtain ⟨hb, hm, -, -, -, -, -⟩ := hslot j
    calc ((L a).slot j).b * ((L a).slot j).m
        ≤ |((L a).slot j).b * ((L a).slot j).m| := le_abs_self _
      _ = |((L a).slot j).b| * |((L a).slot j).m| := abs_mul _ _
      _ ≤ K0 * K0 := mul_le_mul hb hm (abs_nonneg _) hK0nn
      _ = K0 ^ 2 := by ring
  have hbmsq : ∀ j : I a × Bool,
      (((L a).slot j).b * ((L a).slot j).m) ^ 2 ≤ K0 ^ 4 := by
    intro j
    obtain ⟨hb, hm, -, -, -, -, -⟩ := hslot j
    have habs : |((L a).slot j).b * ((L a).slot j).m| ≤ K0 ^ 2 := by
      rw [abs_mul]
      calc |((L a).slot j).b| * |((L a).slot j).m|
          ≤ K0 * K0 := mul_le_mul hb hm (abs_nonneg _) hK0nn
        _ = K0 ^ 2 := by ring
    calc (((L a).slot j).b * ((L a).slot j).m) ^ 2
        = |((L a).slot j).b * ((L a).slot j).m| ^ 2 := by
          rw [sq_abs]
      _ ≤ (K0 ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = K0 ^ 4 := by ring
  have hstep_sum : (∑ x : E a, (((L a).step x).q.1.val : ℝ)) ≤
      ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) :=
    le_trans (hsum _ K0 hK0nn hstep0 hcardE)
      (hnK K0 hK0nn hBK0)
  refine ⟨fun j => ?_, le_trans (le_trans (le_abs_self _) hcover0) hKK0,
    le_trans (le_trans (le_abs_self _) hcost0) hKK0,
    le_trans hret0 hKK0, fun x => le_trans (hstep0 x) hKK0,
    by exact_mod_cast Finset.card_image_le, fun j1 j2 hjne => ?_,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    ?_, ?_,
    le_trans (hsum _ (K0 ^ 2) (by positivity) hbm hcardI)
      (hnK (K0 ^ 2) (by positivity) hBK2),
    le_trans (hsum _ (K0 ^ 4) (by positivity) hbmsq hcardI)
      (hnK (K0 ^ 4) (by positivity) hBK4),
    le_trans (hsum _ K0 hK0nn (fun j => (hslot j).1) hcardI)
      (hnK K0 hK0nn hBK0),
    le_trans (hsum _ K0 hK0nn (fun j => (hslot j).2.1) hcardI)
      (hnK K0 hK0nn hBK0),
    le_trans (hsum _ K0 hK0nn (fun j => (hslot j).2.2.1) hcardI)
      (hnK K0 hK0nn hBK0),
    le_trans (hsum _ K0 hK0nn (fun j => (hslot j).2.2.2.1) hcardI)
      (hnK K0 hK0nn hBK0),
    hstep_sum, ?_, le_trans hη0 hKK0, le_trans hN0 hKK0,
      fun hne => le_trans hδδ0 (hgrid _ hηgrid hne),
      le_trans hcover0 hKK0, le_trans hcost0 hKK0⟩
  · obtain ⟨hb, hm, hℓ, htax, -, -, -⟩ := hslot j
    exact ⟨le_trans (hbm j) (le_trans hBK2
        (le_mul_of_one_le_left (by linarith) (by linarith))),
      le_trans (le_trans (le_abs_self _) hb) hKK0,
      le_trans (le_trans (le_abs_self _) hm) hKK0,
      le_trans hℓ hKK0,
      le_trans (le_trans (le_abs_self _) htax) hKK0⟩
  · obtain ⟨-, -, -, -, ⟨u1, hu1⟩, -, -⟩ := hslot j1
    obtain ⟨-, -, -, -, ⟨u2, hu2⟩, -, -⟩ := hslot j2
    apply le_trans hδδ0
    apply hgrid
    · exact ⟨u1 - u2, by rw [hu1, hu2]; push_cast; ring⟩
    · exact sub_ne_zero.mpr hjne
  · exact le_trans hδδ0 (hgrid _ (hslot j).2.2.2.2.1 hj)
  · obtain ⟨-, -, -, -, -, hgb, hgm⟩ := hslot j
    have hb0 : ((L a).slot j).b ≠ 0 :=
      fun hb => hj (by rw [hb]; ring)
    have hm0 : ((L a).slot j).m ≠ 0 :=
      fun hm => hj (by rw [hm]; ring)
    calc δ0 ^ 2 = δ0 * δ0 := by ring
      _ ≤ |((L a).slot j).b| * |((L a).slot j).m| :=
          mul_le_mul (hgrid _ hgb hb0) (hgrid _ hgm hm0)
            hδ0.le (abs_nonneg _)
      _ = |((L a).slot j).b * ((L a).slot j).m| := (abs_mul _ _).symm
  · exact le_trans hδδ0 (hgrid _ (hslot j).2.2.2.2.2.1 hj)
  · exact le_trans hδδ0 (hgrid _ (hslot j).2.2.2.2.2.2 hj)
  · have h1 : (L a).cover ≤ ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) :=
      le_trans (le_trans (le_abs_self _) hcover0) hKK0
    have h2 : (0 : ℝ) ≤ ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) * |(L a).cost| :=
      mul_nonneg (by linarith) (abs_nonneg _)
    have hexp : ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) * (|(L a).cost| + 1) =
        ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) * |(L a).cost| + ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) := by ring
    rw [hexp]
    linarith
  · have h1 : (L a).cost ≤ ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) :=
      le_trans (le_trans (le_abs_self _) hcost0) hKK0
    have h2 : (0 : ℝ) ≤ ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) * |(L a).cover| :=
      mul_nonneg (by linarith) (abs_nonneg _)
    have hexp : ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) * (|(L a).cover| + 1) =
        ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) * |(L a).cover| + ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) := by ring
    rw [hexp]
    linarith
  · calc ((L a).ret.p.val : ℝ) +
          (∑ x : E a, (((L a).step x).q.1.val : ℝ))
        ≤ K0 + (n : ℝ) * K0 := by
          have := hsum _ K0 hK0nn hstep0 hcardE
          linarith
      _ = ((n : ℝ) + 1) * K0 := by ring
      _ ≤ ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) :=
          mul_le_mul_of_nonneg_left hBK0 (by linarith)
