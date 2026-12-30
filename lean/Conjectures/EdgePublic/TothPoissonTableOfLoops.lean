import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiNash
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiHeatKernel
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision2
import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling
import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling2
import Conjectures.EdgePublic.TothPoissonTableOfLoops.PathLaws
import Conjectures.EdgePublic.TothPoissonTableOfLoops.Bonferroni
import Conjectures.EdgePublic.TothPoissonTableOfLoops.DHTTail
import Conjectures.EdgePublic.TothPoissonTableOfLoops.FactorialTV
import Conjectures.EdgePublic.TothPoissonTableOfLoops.FactorialTV2

section Helpers

open Classical
open MeasureTheory

private lemma measurable_orbitI {d : ℕ} {β : ℝ} (I : TothPTL.InterchangeData d β) :
    ∀ (n : ℕ) (x : TothPTL.Lat d), Measurable (fun ω => TothPTL.orbitI I ω n x) := by
  intro n
  induction n with
  | zero => intro x; exact measurable_const
  | succ n ih =>
    intro x S hS
    have heq : (fun ω => TothPTL.orbitI I ω (n + 1) x) ⁻¹' S =
        ⋃ z : TothPTL.Lat d,
          ((fun ω => TothPTL.orbitI I ω n x) ⁻¹' {z} ∩ (fun ω => I.π β ω z) ⁻¹' S) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨TothPTL.orbitI I ω n x, rfl, ?_⟩
        simpa [TothPTL.orbitI, Function.iterate_succ_apply'] using h
      · rintro ⟨z, hz, hy⟩
        rw [TothPTL.orbitI, Function.iterate_succ_apply', ← TothPTL.orbitI, hz]; exact hy
    rw [heq]
    exact MeasurableSet.iUnion fun z =>
      ((ih x) (MeasurableSet.singleton z)).inter ((I.hπ_meas β z) hS)

private lemma measurableSet_hitI_singleton {d : ℕ} {β : ℝ} (I : TothPTL.InterchangeData d β)
    (x : TothPTL.Lat d) (n : ℕ) :
    MeasurableSet {ω | TothPTL.hitI I ω {x} x x (n + 1)} := by
  have heq : {ω | TothPTL.hitI I ω {x} x x (n + 1)} =
      ((fun ω => TothPTL.orbitI I ω (n + 1) x) ⁻¹' {x}) ∩
      ⋂ k ∈ Finset.Ioo 0 (n + 1), ((fun ω => TothPTL.orbitI I ω k x) ⁻¹' {x})ᶜ := by
    ext ω; simp [TothPTL.hitI, Finset.mem_Ioo]
  rw [heq]
  exact ((measurable_orbitI I (n + 1) x) (MeasurableSet.singleton x)).inter
    (Finset.measurableSet_biInter (Finset.Ioo 0 (n + 1)) fun k _ =>
      ((measurable_orbitI I k x) (MeasurableSet.singleton x)).compl)

private lemma measurable_recXI {d : ℕ} {β : ℝ} (I : TothPTL.InterchangeData d β)
    (x : TothPTL.Lat d) (j : ℕ) :
    Measurable (fun ω => TothPTL.recXI I ω x j) := by
  refine measurable_const.prodMk (measurable_pi_iff.mpr fun u => ?_)
  let t : ℝ := min (j : ℝ) (max 0 (u : ℝ))
  intro S hS
  have heq : (fun ω => I.π ((t - (⌊t⌋₊ : ℝ)) * β) ω (TothPTL.orbitI I ω ⌊t⌋₊ x)) ⁻¹' S =
      ⋃ z : TothPTL.Lat d,
        ((fun ω => TothPTL.orbitI I ω ⌊t⌋₊ x) ⁻¹' {z} ∩
          (fun ω => I.π ((t - (⌊t⌋₊ : ℝ)) * β) ω z) ⁻¹' S) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hz, hy⟩ => by rw [hz]; exact hy⟩
  rw [heq]
  exact MeasurableSet.iUnion fun z =>
    ((measurable_orbitI I ⌊t⌋₊ x) (MeasurableSet.singleton z)).inter ((I.hπ_meas _ z) hS)

private lemma measurable_countAtLeI {d m : ℕ} {β : ℝ} (I : TothPTL.InterchangeData d β)
    (B : Finset (TothPTL.Lat d)) (D : Fin m → Set (ℕ × (ℚ → TothPTL.Lat d)))
    (hDm : ∀ i, MeasurableSet (D i)) (l : ℕ) (i : Fin m) :
    Measurable (fun ω => TothPTL.countAtLeI I B D l ω i) := by
  unfold TothPTL.countAtLeI
  refine Finset.measurable_sum B fun x _ => Finset.measurable_sum (Finset.range l) fun n _ => ?_
  refine Measurable.ite ((measurableSet_hitI_singleton I x n).inter ((measurable_recXI I x (n + 1)) (hDm i))) ?_ measurable_const
  exact measurable_const.div
    ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      ((TothPTL.measurable_hitsB B).comp (measurable_recXI I x (n + 1))))

private lemma measurable_floor_countAtLeI {d m : ℕ} {β : ℝ} (I : TothPTL.InterchangeData d β)
    (B : Finset (TothPTL.Lat d)) (D : Fin m → Set (ℕ × (ℚ → TothPTL.Lat d)))
    (hDm : ∀ i, MeasurableSet (D i)) (l : ℕ) :
    Measurable (fun ω (i : Fin m) => ⌊TothPTL.countAtLeI I B D l ω i⌋₊) :=
  measurable_pi_iff.mpr fun i => Nat.measurable_floor.comp (measurable_countAtLeI I B D hDm l i)

private lemma single_site_long_prob_eq {d : ℕ} {β : ℝ} (I : TothPTL.InterchangeData d β)
    (x : TothPTL.Lat d) (l : ℕ) :
    (I.μ {ω | ∃ n : ℕ, l ≤ n ∧ TothPTL.hitI I ω {x} x x (n + 1)}).toReal =
      (1 - (I.μ {ω | TothPTL.freeI I ω x}).toReal) -
        ∑ n ∈ Finset.range l, (I.μ {ω | TothPTL.hitI I ω {x} x x (n + 1)}).toReal := by
  let S_short : Set I.Ω := ⋃ n ∈ Finset.range l, {ω | TothPTL.hitI I ω {x} x x (n + 1)}
  let S_long : Set I.Ω := {ω | ∃ n : ℕ, l ≤ n ∧ TothPTL.hitI I ω {x} x x (n + 1)}
  have hSlong_eq : S_long = ⋃ n : ℕ, {ω | TothPTL.hitI I ω {x} x x (n + l + 1)} := by
    ext ω; simp only [S_long, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨n, hln, h⟩ => ⟨n - l, by rwa [Nat.sub_add_cancel hln]⟩,
      fun ⟨k, h⟩ => ⟨k + l, by omega, h⟩⟩
  have hSlong_meas : MeasurableSet S_long := by
    rw [hSlong_eq]; exact MeasurableSet.iUnion fun n => measurableSet_hitI_singleton I x (n + l)
  have hfree_compl : {ω | TothPTL.freeI I ω x}ᶜ = S_short ∪ S_long := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, TothPTL.freeI, Set.mem_union,
      S_short, S_long, Set.mem_iUnion, Finset.mem_range]
    push Not
    constructor
    · rintro ⟨k, hk0, hkx⟩
      have hex : ∃ m : ℕ, 0 < m ∧ TothPTL.orbitI I ω m x = x := ⟨k, hk0, hkx⟩
      let m₀ := Nat.find hex
      have hm₀ := Nat.find_spec hex
      have hhit : TothPTL.hitI I ω {x} x x (m₀ - 1 + 1) := by
        rw [Nat.sub_add_cancel hm₀.1]
        refine ⟨hm₀.1, hm₀.2, fun j hj0 hjlt hjmem => ?_⟩
        exact Nat.find_min hex hjlt ⟨hj0, Finset.mem_singleton.mp hjmem⟩
      by_cases hlt : m₀ - 1 < l
      · exact Or.inl ⟨m₀ - 1, hlt, hhit⟩
      · exact Or.inr ⟨m₀ - 1, Nat.le_of_not_lt hlt, hhit⟩
    · rintro (⟨n, _, hhit⟩ | ⟨n, _, hhit⟩)
      · exact ⟨n + 1, Nat.succ_pos n, hhit.2.1⟩
      · exact ⟨n + 1, Nat.succ_pos n, hhit.2.1⟩
  have hdisj_SL : Disjoint S_short S_long := by
    rw [Set.disjoint_left]; intro ω hs hl
    obtain ⟨n1, hn1, h1⟩ := Set.mem_iUnion₂.mp hs
    obtain ⟨n2, hn2, h2⟩ := hl
    have heq := TothPTL.hitI_unique I ω h1 h2
    have hlt := Finset.mem_range.mp hn1
    omega
  have hfree_meas : MeasurableSet {ω | TothPTL.freeI I ω x} := by
    have heq : {ω | TothPTL.freeI I ω x} = ⋂ k : ℕ, ((fun ω => TothPTL.orbitI I ω (k + 1) x) ⁻¹' {x})ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, TothPTL.freeI, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h k => h (k + 1) (Nat.succ_pos k),
        fun h k hk => by cases k with | zero => omega | succ k => exact h k⟩
    rw [heq]; exact MeasurableSet.iInter fun k => ((measurable_orbitI I (k + 1) x) (MeasurableSet.singleton x)).compl
  have hdisj_short : ((Finset.range l : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun n => {ω | TothPTL.hitI I ω {x} x x (n + 1)}) := by
    intro n1 _ n2 _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    exact hne (by have := TothPTL.hitI_unique I ω h1 h2; omega)
  have hshort_eq : (I.μ S_short).toReal =
      ∑ n ∈ Finset.range l, (I.μ {ω | TothPTL.hitI I ω {x} x x (n + 1)}).toReal :=
    TothPTL.measure_toReal_biUnion_finset hdisj_short (fun n _ => measurableSet_hitI_singleton I x n)
  have hcompl_eq : (I.μ {ω | TothPTL.freeI I ω x}ᶜ).toReal = 1 - (I.μ {ω | TothPTL.freeI I ω x}).toReal :=
    TothPTL.measure_toReal_compl hfree_meas
  rw [hfree_compl, measure_union hdisj_SL hSlong_meas,
    ENNReal.toReal_add (measure_ne_top I.μ _) (measure_ne_top I.μ _), hshort_eq] at hcompl_eq
  linarith

private lemma sum_pow_div_factorial_le_exp (a : ℝ) (ha : 0 ≤ a) (M : ℕ) :
    (∑ s ∈ Finset.range (M + 1), a ^ s / (s.factorial : ℝ)) ≤ Real.exp a := by
  have hhas : HasSum (fun s : ℕ => a ^ s / (s.factorial : ℝ)) (Real.exp a) := by
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a
    rw [← Real.exp_eq_exp_ℝ] at h1
    refine h1.congr_fun fun s => ?_
    simp [div_eq_inv_mul]
  exact hhas.summable.sum_le_tsum (Finset.range (M + 1)) (fun _ _ => by positivity) |>.trans_eq hhas.tsum_eq

/-- Piece 1: Real interchange length-cutoff truncation bound (`≤ ε / 4`). -/
private lemma poisson_piece1_long {d m l : ℕ} {C ε β C_dht : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hβ0 : 0 < β) (hl1 : 1 ≤ l)
    (I : TothPTL.InterchangeData d β) (R : TothPTL.RWData d)
    (B : Finset (TothPTL.Lat d)) (hB : (B.card : ℝ) ≤ C * β ^ ((d : ℝ) / 2))
    (D : Fin m → Set (ℕ × (ℚ → TothPTL.Lat d)))
    (hshift : ∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ TothPTL.shiftA a j ∈ D i))
    (hDHT_cut_bd : C * C_dht * (l : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) ≤ ε / 8)
    (hdht_all : ∀ x : TothPTL.Lat d,
      β ^ ((d : ℝ) / 2) *
        |(1 - (I.μ {ω | TothPTL.freeI I ω x}).toReal) -
          ∑ j ∈ Finset.Icc 1 l, (R.ν {ξ | TothPTL.rwPos R x ξ ((j : ℝ) * β) = x}).toReal| ≤
        C_dht * (l : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + ε / (16 * C))
    (hret_all : ∀ (n : Fin l) (x : TothPTL.Lat d),
      β ^ ((d : ℝ) / 2) *
        |(I.μ {ω | TothPTL.hitI I ω {x} x x (n.1 + 1)}).toReal -
          (R.ν {ξ | TothPTL.rwPos R x ξ (((n.1 : ℝ) + 1) * β) = x}).toReal| ≤ ε / (16 * C * (l : ℝ)))
    (S : Set (Fin m → ℕ)) :
    |(I.μ {ω | ∃ k ∈ S, ∀ i, TothPTL.countAtI I B D ω i = (k i : ℝ)}).toReal -
      (I.μ {ω | (fun i => ⌊TothPTL.countAtLeI I B D l ω i⌋₊) ∈ S}).toReal| ≤ ε / 4 := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  let N_tr : I.Ω → Fin m → ℕ := fun ω i => ⌊TothPTL.countAtLeI I B D l ω i⌋₊
  have hN_tr_eq_ae : ∀ ω ∈ TothPTL.PathOK I, N_tr ω = TothPTL.countNatLe I B D l ω := fun ω hOK => by
    funext i; dsimp only [N_tr]
    rw [(TothPTL.countAtI_eq_countNat I B D hshift hOK i).2 l, Nat.floor_natCast]
  let Long : Set I.Ω := ⋃ x ∈ B, {ω | ∃ n : ℕ, l ≤ n ∧ TothPTL.hitI I ω {x} x x (n + 1)}
  have hLong_bd : (I.μ Long).toReal ≤ ε / 4 := by
    have hLong_le : (I.μ Long).toReal ≤ ∑ x ∈ B, (I.μ {ω | ∃ n : ℕ, l ≤ n ∧ TothPTL.hitI I ω {x} x x (n + 1)}).toReal := by
      have h1 := measure_biUnion_finset_le (μ := I.μ) B (fun x => {ω | ∃ n : ℕ, l ≤ n ∧ TothPTL.hitI I ω {x} x x (n + 1)})
      have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top I.μ _) h1
      rwa [ENNReal.toReal_sum fun _ _ => measure_ne_top I.μ _] at h2
    have hper_x : ∀ x : TothPTL.Lat d,
        (I.μ {ω | ∃ n : ℕ, l ≤ n ∧ TothPTL.hitI I ω {x} x x (n + 1)}).toReal ≤
          β ^ (-((d : ℝ) / 2)) * (ε / (4 * C)) := fun x => by
      have hdht_x := hdht_all x
      have hIcc_eq : (∑ j ∈ Finset.Icc 1 l, (R.ν {ξ | TothPTL.rwPos R x ξ ((j : ℝ) * β) = x}).toReal) =
          ∑ n ∈ Finset.range l, (R.ν {ξ | TothPTL.rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal := by
        refine Finset.sum_bij (fun j _ => j - 1)
          (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun j1 hj1 j2 hj2 h => by have := Finset.mem_Icc.mp hj1; have := Finset.mem_Icc.mp hj2; omega)
          (fun n hn => ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩, by omega⟩)
          (fun j hj => by
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hcast : (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj1
            rw [hcast])
      rw [hIcc_eq] at hdht_x
      have hsum_ret : β ^ ((d : ℝ) / 2) *
          |(∑ n ∈ Finset.range l, (I.μ {ω | TothPTL.hitI I ω {x} x x (n + 1)}).toReal) -
           (∑ n ∈ Finset.range l, (R.ν {ξ | TothPTL.rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal)| ≤
          ε / (16 * C) := by
        rw [← Finset.sum_sub_distrib]
        calc β ^ ((d : ℝ) / 2) * |∑ n ∈ Finset.range l, _|
            ≤ β ^ ((d : ℝ) / 2) * ∑ n ∈ Finset.range l, |(I.μ {ω | TothPTL.hitI I ω {x} x x (n + 1)}).toReal -
                (R.ν {ξ | TothPTL.rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.rpow_nonneg hβ0.le _)
          _ = ∑ n ∈ Finset.range l, (β ^ ((d : ℝ) / 2) * |(I.μ {ω | TothPTL.hitI I ω {x} x x (n + 1)}).toReal -
                (R.ν {ξ | TothPTL.rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal|) := Finset.mul_sum _ _ _
          _ = ∑ n : Fin l, (β ^ ((d : ℝ) / 2) * |(I.μ {ω | TothPTL.hitI I ω {x} x x (n.1 + 1)}).toReal -
                (R.ν {ξ | TothPTL.rwPos R x ξ (((n.1 : ℝ) + 1) * β) = x}).toReal|) := (Fin.sum_univ_eq_sum_range _ l).symm
          _ ≤ ∑ _n : Fin l, (ε / (16 * C * (l : ℝ))) :=
              Finset.sum_le_sum fun n _ => hret_all n x
          _ = (l : ℝ) * (ε / (16 * C * (l : ℝ))) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ε / (16 * C) := by field_simp [hl_pos.ne', hC.ne']
      have hlong_eq := single_site_long_prob_eq I x l
      have hscaled : β ^ ((d : ℝ) / 2) * (I.μ {ω | ∃ n : ℕ, l ≤ n ∧ TothPTL.hitI I ω {x} x x (n + 1)}).toReal ≤
          C_dht * (l : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + ε / (16 * C) + ε / (16 * C) := by
        have hrew : (1 - (I.μ {ω | TothPTL.freeI I ω x}).toReal) -
              ∑ n ∈ Finset.range l, (I.μ {ω | TothPTL.hitI I ω {x} x x (n + 1)}).toReal =
            ((1 - (I.μ {ω | TothPTL.freeI I ω x}).toReal) -
              ∑ n ∈ Finset.range l, (R.ν {ξ | TothPTL.rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal) -
            ((∑ n ∈ Finset.range l, (I.μ {ω | TothPTL.hitI I ω {x} x x (n + 1)}).toReal) -
              ∑ n ∈ Finset.range l, (R.ν {ξ | TothPTL.rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal) := by ring
        have h1 : β ^ ((d : ℝ) / 2) * ((1 - (I.μ {ω | TothPTL.freeI I ω x}).toReal) -
            ∑ n ∈ Finset.range l, (R.ν {ξ | TothPTL.rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal) ≤
            C_dht * (l : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + ε / (16 * C) := by
          have := (abs_le.mp (by rwa [← abs_of_nonneg (Real.rpow_nonneg hβ0.le ((d : ℝ) / 2)), ← abs_mul] at hdht_x)).2
          exact this
        have h2 : -(ε / (16 * C)) ≤ β ^ ((d : ℝ) / 2) *
            ((∑ n ∈ Finset.range l, (I.μ {ω | TothPTL.hitI I ω {x} x x (n + 1)}).toReal) -
             (∑ n ∈ Finset.range l, (R.ν {ξ | TothPTL.rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal)) := by
          have := (abs_le.mp (by rwa [← abs_of_nonneg (Real.rpow_nonneg hβ0.le ((d : ℝ) / 2)), ← abs_mul] at hsum_ret)).1
          exact this
        rw [hlong_eq, hrew, mul_sub]; linarith
      have hC_bound : C_dht * (l : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) + ε / (16 * C) + ε / (16 * C) ≤ ε / (4 * C) := by
        have h1 : C_dht * (l : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) ≤ ε / (8 * C) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [show C * C_dht * (l : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) * 8 ≤ ε by linarith]
        have h2 : ε / (8 * C) + ε / (16 * C) + ε / (16 * C) = ε / (4 * C) := by field_simp [hC.ne']; ring
        linarith
      have hcancel : β ^ (-((d : ℝ) / 2)) * β ^ ((d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hβ0, neg_add_cancel, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_left (hscaled.trans hC_bound) (Real.rpow_nonneg hβ0.le (-((d : ℝ) / 2)))
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    calc (I.μ Long).toReal ≤ ∑ x ∈ B, (I.μ {ω | ∃ n : ℕ, l ≤ n ∧ TothPTL.hitI I ω {x} x x (n + 1)}).toReal := hLong_le
      _ ≤ ∑ _x ∈ B, (β ^ (-((d : ℝ) / 2)) * (ε / (4 * C))) := Finset.sum_le_sum fun x _ => hper_x x
      _ = (B.card : ℝ) * (β ^ (-((d : ℝ) / 2)) * (ε / (4 * C))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * β ^ ((d : ℝ) / 2)) * (β ^ (-((d : ℝ) / 2)) * (ε / (4 * C))) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = ε / 4 := by
          have hcancel : β ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2)) = 1 := by
            rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero]
          have hne : C ≠ 0 := hC.ne'
          calc (C * β ^ ((d : ℝ) / 2)) * (β ^ (-((d : ℝ) / 2)) * (ε / (4 * C)))
              = (β ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2))) * (C * (ε / (4 * C))) := by ring
            _ = 1 * (ε / 4) := by rw [hcancel]; field_simp [hne]
            _ = ε / 4 := one_mul _
  let E1 : Set I.Ω := {ω | ∃ k ∈ S, ∀ i, TothPTL.countAtI I B D ω i = (k i : ℝ)}
  let E2 : Set I.Ω := {ω | N_tr ω ∈ S}
  have hiff_ok : ∀ ω ∈ TothPTL.PathOK I, ω ∉ Long → (ω ∈ E1 ↔ ω ∈ E2) := by
    intro ω hOK hnotL
    have hcnt_eq : ∀ i : Fin m, TothPTL.countNat I B D ω i = TothPTL.countNatLe I B D l ω i := fun i => by
      unfold TothPTL.countNat TothPTL.countNatLe
      congr 1; ext C0; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hC, hD⟩ => ⟨hC, ?_, hD⟩, fun ⟨hC, _, hD⟩ => ⟨hC, hD⟩⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨hxB, n, hhit⟩ := Finset.mem_filter.mp hx
      rw [(TothPTL.orbitFin_spec I ω hhit).2]
      by_contra hgt
      exact hnotL (Set.mem_iUnion₂.mpr ⟨x, hxB, n, by omega, hhit⟩)
    have hN_eq : ∀ i : Fin m, TothPTL.countAtI I B D ω i = (N_tr ω i : ℝ) := fun i => by
      rw [hN_tr_eq_ae ω hOK, ← hcnt_eq i]
      exact (TothPTL.countAtI_eq_countNat I B D hshift hOK i).1
    constructor
    · rintro ⟨k, hkS, hk⟩
      have heq : N_tr ω = k := funext fun i => by
        have : (N_tr ω i : ℝ) = (k i : ℝ) := (hN_eq i).symm.trans (hk i)
        exact_mod_cast this
      simpa [E2, heq] using hkS
    · intro h2; exact ⟨N_tr ω, h2, hN_eq⟩
  have hsub1 : E1 ⊆ E2 ∪ Long ∪ (TothPTL.PathOK I)ᶜ := fun ω h1 => by
    by_cases hOK : ω ∈ TothPTL.PathOK I
    · by_cases hL : ω ∈ Long
      · exact Or.inl (Or.inr hL)
      · exact Or.inl (Or.inl ((hiff_ok ω hOK hL).mp h1))
    · exact Or.inr hOK
  have hsub2 : E2 ⊆ E1 ∪ Long ∪ (TothPTL.PathOK I)ᶜ := fun ω h2 => by
    by_cases hOK : ω ∈ TothPTL.PathOK I
    · by_cases hL : ω ∈ Long
      · exact Or.inl (Or.inr hL)
      · exact Or.inl (Or.inl ((hiff_ok ω hOK hL).mpr h2))
    · exact Or.inr hOK
  have hnull := TothPTL.PathOK_compl_null hβ0.le I
  have hle1 : (I.μ E1).toReal ≤ (I.μ E2).toReal + (I.μ Long).toReal := by
    have h1 : I.μ E1 ≤ I.μ E2 + I.μ Long + I.μ (TothPTL.PathOK I)ᶜ :=
      (measure_mono hsub1).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    rw [hnull, add_zero] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top I.μ _, measure_ne_top I.μ _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top I.μ _) (measure_ne_top I.μ _)] at h2
  have hle2 : (I.μ E2).toReal ≤ (I.μ E1).toReal + (I.μ Long).toReal := by
    have h1 : I.μ E2 ≤ I.μ E1 + I.μ Long + I.μ (TothPTL.PathOK I)ᶜ :=
      (measure_mono hsub2).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    rw [hnull, add_zero] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top I.μ _, measure_ne_top I.μ _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top I.μ _) (measure_ne_top I.μ _)] at h2
  rw [abs_le]; constructor <;> linarith [hLong_bd]

/-- Piece 2: Bonferroni TV bound comparing truncated `N_tr` against `poisVec (rateLeR R β B D l)` (`≤ 3 * ε / 8`). -/
private lemma poisson_piece2_bonf {d m l M h : ℕ} {ε β C_rate δ_mom : ℝ}
    (hβ0 : 0 < β) (hCr_pos : 0 < C_rate) (hδm_pos : 0 < δ_mom) (hδm_le1 : δ_mom ≤ 1)
    (hM_bd : (2 * C_rate + 1) / ((M + 1 : ℕ) : ℝ) ≤ ε / 8)
    (hh_bd : 2 * Real.exp (C_rate + 1) * ((C_rate + 1) ^ (h + 1) / ((h + 1).factorial : ℝ)) ≤ ε / 8)
    (hδm_bd : (((M + 1) * (h + 1) : ℕ) : ℝ) * δ_mom ≤ ε / 8)
    (I : TothPTL.InterchangeData d β) (R : TothPTL.RWData d)
    (B : Finset (TothPTL.Lat d))
    (D : Fin m → Set (ℕ × (ℚ → TothPTL.Lat d)))
    (hDm : ∀ i, MeasurableSet (D i))
    (hshift : ∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ TothPTL.shiftA a j ∈ D i))
    (hrl_nn : ∀ i, 0 ≤ TothPTL.rateLeR R β B D l i)
    (hrl_sum : ∑ i : Fin m, TothPTL.rateLeR R β B D l i ≤ C_rate)
    (hmom_all : ∀ p : Fin (M + h + 1),
      ∑ c : Fin (p.1 + 1) → Fin m,
        |(∫ ω, (TothPTL.ordCount (TothPTL.countNatLe I B D l ω) c : ℝ) ∂I.μ) -
          ∏ a : Fin (p.1 + 1), TothPTL.rateLeR R β B D l (c a)| ≤ δ_mom)
    (S : Set (Fin m → ℕ)) :
    |(I.μ {ω | (fun i => ⌊TothPTL.countAtLeI I B D l ω i⌋₊) ∈ S}).toReal -
      ∑' k : S, TothPTL.poisVec (TothPTL.rateLeR R β B D l) k.1| ≤ 3 * ε / 8 := by
  let N_tr : I.Ω → Fin m → ℕ := fun ω i => ⌊TothPTL.countAtLeI I B D l ω i⌋₊
  have hN_tr_meas : Measurable N_tr := measurable_floor_countAtLeI I B D hDm l
  have hN_tr_eq_ae : ∀ ω ∈ TothPTL.PathOK I, N_tr ω = TothPTL.countNatLe I B D l ω := fun ω hOK => by
    funext i; dsimp only [N_tr]
    rw [(TothPTL.countAtI_eq_countNat I B D hshift hOK i).2 l, Nat.floor_natCast]
  have hrl_sum_nn : 0 ≤ ∑ i : Fin m, TothPTL.rateLeR R β B D l i :=
    Finset.sum_nonneg fun i _ => hrl_nn i
  have hint_Ntr : ∀ p ≤ M + h + 1, ∀ c : Fin p → Fin m,
      Integrable (fun ω => (TothPTL.ordCount (N_tr ω) c : ℝ)) I.μ := fun p _ c => by
    have hord_le : ∀ ω ∈ TothPTL.PathOK I, (TothPTL.ordCount (N_tr ω) c : ℝ) ≤ ((B.card ^ p : ℕ) : ℝ) := fun ω hOK => by
      rw [hN_tr_eq_ae ω hOK]
      have hsum_le : ∀ i : Fin m, TothPTL.countNatLe I B D l ω i ≤ B.card := fun i =>
        (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (Finset.card_filter_le _ _))
      have h1 : TothPTL.ordCount (TothPTL.countNatLe I B D l ω) c ≤ B.card ^ p := by
        unfold TothPTL.ordCount
        have hdf : ∀ i : Fin m, TothPTL.descFact (TothPTL.countNatLe I B D l ω i) (TothPTL.colorHist c i) ≤ B.card ^ (TothPTL.colorHist c i) := fun i => by
          have hle : ∀ n r : ℕ, TothPTL.descFact n r ≤ n ^ r := fun n r => by
            induction r with
            | zero => simp [TothPTL.descFact_zero]
            | succ r ih => rw [TothPTL.descFact_succ, pow_succ]; exact Nat.mul_le_mul ih (Nat.sub_le n r)
          exact (hle _ _).trans (Nat.pow_le_pow_left (hsum_le i) _)
        calc ∏ i : Fin m, TothPTL.descFact (TothPTL.countNatLe I B D l ω i) (TothPTL.colorHist c i)
            ≤ ∏ i : Fin m, B.card ^ (TothPTL.colorHist c i) := Finset.prod_le_prod fun i _ => hdf i
          _ = B.card ^ (∑ i : Fin m, TothPTL.colorHist c i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ = B.card ^ p := by rw [TothPTL.sum_colorHist]
      exact_mod_cast h1
    have hord_meas : Measurable (fun ω => (TothPTL.ordCount (N_tr ω) c : ℝ)) := by
      have heq : (fun ω => (TothPTL.ordCount (N_tr ω) c : ℝ)) =
          fun ω => ∏ i : Fin m, (TothPTL.descFact (N_tr ω i) (TothPTL.colorHist c i) : ℝ) := by
        funext ω; unfold TothPTL.ordCount; push_cast; rfl
      rw [heq]
      exact Finset.measurable_prod Finset.univ fun i _ =>
        (measurable_from_top (f := fun k : ℕ => (TothPTL.descFact k (TothPTL.colorHist c i) : ℝ))).comp
          ((measurable_pi_apply i).comp hN_tr_meas)
    refine Integrable.of_bound hord_meas.aestronglyMeasurable ((B.card ^ p : ℕ) : ℝ) ?_
    filter_upwards [compl_mem_ae_iff.mpr (TothPTL.PathOK_compl_null hβ0.le I)] with ω hOK
    have hOK' : ω ∈ TothPTL.PathOK I := not_not.mp hOK
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hord_le ω hOK'
  have hmom_Ntr : ∀ (p : ℕ), 1 ≤ p → p ≤ M + h + 1 →
      ∑ c : Fin p → Fin m,
        |(∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) - ∏ a : Fin p, TothPTL.rateLeR R β B D l (c a)| ≤ δ_mom := by
    intro p hp1 hple
    cases p with
    | zero => omega
    | succ p' =>
      have hint_eq : ∀ c : Fin (p' + 1) → Fin m,
          (∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) =
            ∫ ω, (TothPTL.ordCount (TothPTL.countNatLe I B D l ω) c : ℝ) ∂I.μ := fun c => by
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (TothPTL.PathOK_compl_null hβ0.le I)] with ω hOK
        have hOK' : ω ∈ TothPTL.PathOK I := not_not.mp hOK
        rw [hN_tr_eq_ae ω hOK']
      simp_rw [hint_eq]
      exact hmom_all ⟨p', by omega⟩
  have hmom0 : ∑ c : Fin 0 → Fin m,
      |(∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) - ∏ a : Fin 0, TothPTL.rateLeR R β B D l (c a)| = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have hord1 : ∀ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) = 1 := fun ω => by
      unfold TothPTL.ordCount
      have h0 : ∀ i : Fin m, TothPTL.colorHist c i = 0 := fun i => by unfold TothPTL.colorHist; simp
      simp [h0, TothPTL.descFact_zero]
    simp_rw [hord1]; simp
  have hBonf := TothPTL.bonferroni_tv_bound I.μ N_tr hN_tr_meas (TothPTL.rateLeR R β B D l) hrl_nn M h hint_Ntr S
  have hB_term1 : ((∑ c : Fin 1 → Fin m, ∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) +
      ∑ i : Fin m, TothPTL.rateLeR R β B D l i) / ((M + 1 : ℕ) : ℝ) ≤ ε / 8 := by
    have h1 : (∑ c : Fin 1 → Fin m, ∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) ≤
        (∑ i : Fin m, TothPTL.rateLeR R β B D l i) + δ_mom := by
      have hdiff := hmom_Ntr 1 le_rfl (by omega)
      have hle : (∑ c : Fin 1 → Fin m, ∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) -
          (∑ c : Fin 1 → Fin m, ∏ a : Fin 1, TothPTL.rateLeR R β B D l (c a)) ≤ δ_mom := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.sum_le_sum fun c _ => le_abs_self _).trans hdiff
      rw [TothPTL.sum_prod_rate_eq_pow, pow_one] at hle; linarith
    calc _ ≤ (2 * C_rate + 1) / ((M + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ ε / 8 := hM_bd
  have hB_term2 : (∑ s ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (h + 1),
      (∑ c : Fin (s + j) → Fin m,
        |(∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) - ∏ a : Fin (s + j), TothPTL.rateLeR R β B D l (c a)|) /
        ((s.factorial : ℝ) * (j.factorial : ℝ))) ≤ ε / 8 := by
    have hterm : ∀ s ∈ Finset.range (M + 1), ∀ j ∈ Finset.range (h + 1),
        (∑ c : Fin (s + j) → Fin m,
          |(∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) - ∏ a : Fin (s + j), TothPTL.rateLeR R β B D l (c a)|) /
          ((s.factorial : ℝ) * (j.factorial : ℝ)) ≤ δ_mom := fun s hs j hj => by
      have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hjh : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hden : (1 : ℝ) ≤ (s.factorial : ℝ) * (j.factorial : ℝ) := by
        have h1 : (1 : ℝ) ≤ (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
        have h2 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
        nlinarith
      by_cases h0 : s + j = 0
      · have hs0 : s = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hs0; subst hj0; rw [hmom0, zero_div]; exact hδm_pos.le
      · exact (div_le_self (Finset.sum_nonneg fun _ _ => abs_nonneg _) hden).trans
          (hmom_Ntr (s + j) (by omega) (by omega))
    calc _ ≤ ∑ _s ∈ Finset.range (M + 1), ∑ _j ∈ Finset.range (h + 1), δ_mom :=
          Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun j hj => hterm s hs j hj
      _ = (((M + 1) * (h + 1) : ℕ) : ℝ) * δ_mom := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ε / 8 := hδm_bd
  have hB_term3 : (∑ s ∈ Finset.range (M + 1),
      ((∑ c : Fin (s + (h + 1)) → Fin m, ∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) +
        (∑ i : Fin m, TothPTL.rateLeR R β B D l i) ^ (s + (h + 1))) /
        ((s.factorial : ℝ) * ((h + 1).factorial : ℝ))) ≤ ε / 8 := by
    have hterm : ∀ s ∈ Finset.range (M + 1),
        ((∑ c : Fin (s + (h + 1)) → Fin m, ∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) +
          (∑ i : Fin m, TothPTL.rateLeR R β B D l i) ^ (s + (h + 1))) /
          ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) ≤
        (2 * ((C_rate + 1) ^ (h + 1) / ((h + 1).factorial : ℝ))) * ((C_rate + 1) ^ s / (s.factorial : ℝ)) := fun s hs => by
      have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hdiff := hmom_Ntr (s + (h + 1)) (by omega) (by omega)
      have hle_mu : (∑ c : Fin (s + (h + 1)) → Fin m, ∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) ≤
          (∑ i : Fin m, TothPTL.rateLeR R β B D l i) ^ (s + (h + 1)) + δ_mom := by
        have h1 : (∑ c : Fin (s + (h + 1)) → Fin m, ∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) -
            (∑ c : Fin (s + (h + 1)) → Fin m, ∏ a : Fin (s + (h + 1)), TothPTL.rateLeR R β B D l (c a)) ≤ δ_mom := by
          rw [← Finset.sum_sub_distrib]
          exact (Finset.sum_le_sum fun c _ => le_abs_self _).trans hdiff
        rw [TothPTL.sum_prod_rate_eq_pow] at h1; linarith
      have hpow_le : (∑ i : Fin m, TothPTL.rateLeR R β B D l i) ^ (s + (h + 1)) ≤ C_rate ^ (s + (h + 1)) :=
        pow_le_pow_left₀ hrl_sum_nn hrl_sum _
      have hnum : (∑ c : Fin (s + (h + 1)) → Fin m, ∫ ω, (TothPTL.ordCount (N_tr ω) c : ℝ) ∂I.μ) +
          (∑ i : Fin m, TothPTL.rateLeR R β B D l i) ^ (s + (h + 1)) ≤ 2 * (C_rate + 1) ^ (s + (h + 1)) := by
        have h1 : C_rate ^ (s + (h + 1)) + 1 ≤ (C_rate + 1) ^ (s + (h + 1)) := by
          have hbin : ∀ n : ℕ, 1 ≤ n → C_rate ^ n + 1 ≤ (C_rate + 1) ^ n := fun n hn => by
            induction n with
            | zero => omega
            | succ k ih =>
              cases k with
              | zero => simp
              | succ k' =>
                have hk := ih (Nat.succ_pos k')
                rw [pow_succ C_rate (k' + 1), pow_succ (C_rate + 1) (k' + 1)]
                nlinarith [pow_nonneg hCr_pos.le (k' + 1)]
          exact hbin (s + (h + 1)) (by omega)
        have h2 : C_rate ^ (s + (h + 1)) ≤ (C_rate + 1) ^ (s + (h + 1)) :=
          pow_le_pow_left₀ hCr_pos.le (by linarith) _
        linarith
      calc _ ≤ (2 * (C_rate + 1) ^ (s + (h + 1))) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (2 * ((C_rate + 1) ^ (h + 1) / ((h + 1).factorial : ℝ))) * ((C_rate + 1) ^ s / (s.factorial : ℝ)) := by
            rw [pow_add]; ring
    calc _ ≤ ∑ s ∈ Finset.range (M + 1), (2 * ((C_rate + 1) ^ (h + 1) / ((h + 1).factorial : ℝ))) *
            ((C_rate + 1) ^ s / (s.factorial : ℝ)) := Finset.sum_le_sum hterm
      _ = (2 * ((C_rate + 1) ^ (h + 1) / ((h + 1).factorial : ℝ))) *
            ∑ s ∈ Finset.range (M + 1), (C_rate + 1) ^ s / (s.factorial : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * ((C_rate + 1) ^ (h + 1) / ((h + 1).factorial : ℝ))) * Real.exp (C_rate + 1) :=
          mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_exp (C_rate + 1) (by positivity) M) (by positivity)
      _ = 2 * Real.exp (C_rate + 1) * ((C_rate + 1) ^ (h + 1) / ((h + 1).factorial : ℝ)) := by ring
      _ ≤ ε / 8 := hh_bd
  linarith [hBonf, hB_term1, hB_term2, hB_term3]

/-- Main assembly lemma in terms of `InterchangeData` and `RWData`. -/
private lemma poisson_table_core (d : ℕ) (hd : 3 ≤ d) (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ ∀ (β : ℝ), b ≤ β →
      ∀ (I : TothPTL.InterchangeData d β) (R : TothPTL.RWData d)
        (B : Finset (TothPTL.Lat d)), (B.card : ℝ) ≤ C * β ^ ((d : ℝ) / 2) →
      ∀ (m : ℕ) (D : Fin m → Set (ℕ × (ℚ → TothPTL.Lat d))),
        (∀ i, MeasurableSet (D i)) →
        (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
        (∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ TothPTL.shiftA a j ∈ D i)) →
      ∀ S : Set (Fin m → ℕ),
        |(I.μ {ω | ∃ k ∈ S, ∀ i, TothPTL.countAtI I B D ω i = (k i : ℝ)}).toReal -
          ∑' k : S, TothPTL.poisVec (TothPTL.rateR R β B D) k.1| ≤ ε := by
  obtain ⟨C_rate, hCr_pos, hrate_sum⟩ := TothPTL.rateR_sum_bound d hd C hC
  obtain ⟨C_tr, hCtr_pos, hrate_tr⟩ := TothPTL.rateR_sub_rateLeR_sum_le d hd C hC
  obtain ⟨C_dht, hCdht_pos, hdht⟩ := TothPTL.delayed_heat_truncation_any_site d hd
  let K_l : ℝ := max (4 * C_tr / ε) (8 * C * C_dht / ε)
  have hKl_pos : 0 < K_l := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let l : ℕ := max 1 (Nat.ceil (K_l ^ 4))
  have hl1 : 1 ≤ l := le_max_left _ _
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl1
  have hl_pow : (l : ℝ) ^ (-(1 / 4 : ℝ)) ≤ K_l⁻¹ := by
    have hge : K_l ^ (4 : ℝ) ≤ (l : ℝ) := by
      have h1 : K_l ^ 4 ≤ (Nat.ceil (K_l ^ 4) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (K_l ^ 4) : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (K_l ^ 4)))
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h1.trans h2
    calc (l : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (K_l ^ (4 : ℝ)) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
      _ = K_l ^ ((4 : ℝ) * -(1 / 4 : ℝ)) := (Real.rpow_mul hKl_pos.le _ _).symm
      _ = K_l⁻¹ := by rw [show (4 : ℝ) * -(1 / 4 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hPois_cut_bd : C_tr * (l : ℝ) ^ ((1 : ℝ) - (d : ℝ) / 2) ≤ ε / 4 := by
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hexp : (1 : ℝ) - (d : ℝ) / 2 ≤ -(1 / 4 : ℝ) := by linarith
    have h1 : (l : ℝ) ^ ((1 : ℝ) - (d : ℝ) / 2) ≤ K_l⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le hl_ge1 hexp).trans hl_pow
    have h2 : K_l⁻¹ ≤ ε / (4 * C_tr) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hKl_pos (by positivity)]
      have hle := le_max_left (4 * C_tr / ε) (8 * C * C_dht / ε)
      have hle' := (div_le_iff₀ hε).mp hle
      linarith
    calc C_tr * (l : ℝ) ^ ((1 : ℝ) - (d : ℝ) / 2) ≤ C_tr * (ε / (4 * C_tr)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hCtr_pos.le
      _ = ε / 4 := by field_simp [hCtr_pos.ne']
  have hDHT_cut_bd : C * C_dht * (l : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) ≤ ε / 8 := by
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hexp : ((2 : ℝ) - (d : ℝ)) / 4 ≤ -(1 / 4 : ℝ) := by linarith
    have h1 : (l : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) ≤ K_l⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le hl_ge1 hexp).trans hl_pow
    have h2 : K_l⁻¹ ≤ ε / (8 * C * C_dht) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hKl_pos (by positivity)]
      have hle := le_max_right (4 * C_tr / ε) (8 * C * C_dht / ε)
      have hle' := (div_le_iff₀ hε).mp hle
      linarith
    calc C * C_dht * (l : ℝ) ^ (((2 : ℝ) - (d : ℝ)) / 4) ≤ C * C_dht * (ε / (8 * C * C_dht)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = ε / 8 := by field_simp [hC.ne', hCdht_pos.ne']
  let M : ℕ := Nat.ceil (8 * (2 * C_rate + 1) / ε)
  have hM_bd : (2 * C_rate + 1) / ((M + 1 : ℕ) : ℝ) ≤ ε / 8 := by
    have hM_ge : 8 * (2 * C_rate + 1) / ε ≤ ((M + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil (8 * (2 * C_rate + 1) / ε); push_cast; linarith
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos M)) (by norm_num)]
    have := (div_le_iff₀ hε).mp hM_ge
    linarith
  have hh_ex : ∃ h : ℕ, 2 * Real.exp (C_rate + 1) * ((C_rate + 1) ^ (h + 1) / ((h + 1).factorial : ℝ)) ≤ ε / 8 := by
    have hhas : HasSum (fun s : ℕ => (C_rate + 1) ^ s / (s.factorial : ℝ)) (Real.exp (C_rate + 1)) := by
      have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (C_rate + 1)
      rw [← Real.exp_eq_exp_ℝ] at h1
      exact h1.congr_fun fun s => by simp [div_eq_inv_mul]
    have htend : Filter.Tendsto (fun s : ℕ => (C_rate + 1) ^ s / (s.factorial : ℝ)) Filter.atTop (nhds 0) :=
      hhas.summable.tendsto_atTop_zero
    obtain ⟨H, hH⟩ := (Metric.tendsto_atTop.mp htend) (ε / (16 * Real.exp (C_rate + 1))) (by positivity)
    refine ⟨H, ?_⟩
    have h1 := hH (H + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    calc 2 * Real.exp (C_rate + 1) * ((C_rate + 1) ^ (H + 1) / ((H + 1).factorial : ℝ))
        ≤ 2 * Real.exp (C_rate + 1) * (ε / (16 * Real.exp (C_rate + 1))) :=
          mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ = ε / 8 := by field_simp [(Real.exp_pos _).ne']; ring
  obtain ⟨h, hh_bd⟩ := hh_ex
  let δ_mom : ℝ := min 1 (ε / (8 * (((M + 1) * (h + 1) : ℕ) : ℝ)))
  have hδm_pos : 0 < δ_mom := lt_min one_pos (div_pos hε (by positivity))
  have hδm_le1 : δ_mom ≤ 1 := min_le_left _ _
  have hδm_bd : (((M + 1) * (h + 1) : ℕ) : ℝ) * δ_mom ≤ ε / 8 := by
    have h1 : δ_mom ≤ ε / (8 * (((M + 1) * (h + 1) : ℕ) : ℝ)) := min_le_right _ _
    have hpos : (0 : ℝ) < (((M + 1) * (h + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    calc _ ≤ (((M + 1) * (h + 1) : ℕ) : ℝ) * (ε / (8 * (((M + 1) * (h + 1) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = ε / 8 := by field_simp [hpos.ne']
  obtain ⟨b_dht, hb_dht1, hb_dht⟩ := hdht l hl1 (ε / (16 * C)) (by positivity)
  have hret_ex : ∀ n : Fin l, ∃ b_n : ℝ, 1 < b_n ∧ ∀ (β : ℝ), b_n ≤ β →
      ∀ (I : TothPTL.InterchangeData d β) (R : TothPTL.RWData d) (x : TothPTL.Lat d),
        β ^ ((d : ℝ) / 2) *
          |(I.μ {ω | TothPTL.hitI I ω {x} x x (n.1 + 1)}).toReal -
            (R.ν {ξ | TothPTL.rwPos R x ξ (((n.1 : ℝ) + 1) * β) = x}).toReal| ≤ ε / (16 * C * (l : ℝ)) :=
    fun n => TothPTL.single_site_return_converge d hd n.1 (ε / (16 * C * (l : ℝ))) (by positivity)
  choose b_ret hb_ret1 hb_ret using hret_ex
  have hmom_ex : ∀ p : Fin (M + h + 1), ∃ b_p : ℝ, 1 < b_p ∧ ∀ (β : ℝ), b_p ≤ β →
      ∀ (I : TothPTL.InterchangeData d β) (R : TothPTL.RWData d) (B : Finset (TothPTL.Lat d)),
        (B.card : ℝ) ≤ C * β ^ ((d : ℝ) / 2) →
        ∀ (m : ℕ) (D : Fin m → Set (ℕ × (ℚ → TothPTL.Lat d))),
          (∀ i, MeasurableSet (D i)) → (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
          (∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ TothPTL.shiftA a j ∈ D i)) →
          ∑ c : Fin (p.1 + 1) → Fin m,
            |(∫ ω, (TothPTL.ordCount (TothPTL.countNatLe I B D l ω) c : ℝ) ∂I.μ) -
              ∏ a : Fin (p.1 + 1), TothPTL.rateLeR R β B D l (c a)| ≤ δ_mom :=
    fun p => TothPTL.factorial_moment_tv_converge d hd C hC (p.1 + 1) l (Nat.succ_pos _) hl1 δ_mom hδm_pos
  choose b_mom hb_mom1 hb_mom using hmom_ex
  let b : ℝ := max 2 (max b_dht
    (max ((Finset.univ : Finset (Fin l)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ b_ret)
         ((Finset.univ : Finset (Fin (M + h + 1))).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ b_mom)))
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  refine ⟨b, hb1, fun β hβ I R B hB m D hDm hDdisj hshift S => ?_⟩
  have hβ1 : 1 ≤ β := (le_of_lt hb1).trans hβ
  have hβ0 : 0 < β := by linarith
  have hβ_dht : b_dht ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβ_ret : ∀ n : Fin l, b_ret n ≤ β := fun n =>
    (Finset.le_sup' b_ret (Finset.mem_univ n)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ)))
  have hβ_mom : ∀ p : Fin (M + h + 1), b_mom p ≤ β := fun p =>
    (Finset.le_sup' b_mom (Finset.mem_univ p)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ)))
  have hPiece1 := poisson_piece1_long hC hε hβ0 hl1 I R B hB D hshift hDHT_cut_bd
    (fun x => hb_dht β hβ_dht I.Ω I.μ I.bells I.hbells_mem I.hcount_meas I.hcount_law
      I.π I.hπ_meas I.hπ_path R.Ξ R.ν R.N R.hN_meas R.hN0 R.hN_law x)
    (fun n x => hb_ret n β (hβ_ret n) I R x) S
  obtain ⟨_, hr_sum⟩ := hrate_sum β hβ1 R B hB m D hDm hDdisj
  obtain ⟨hrl_bounds, hrl_diff⟩ := hrate_tr β hβ1 R B hB m D hDm hDdisj l hl1
  have hrl_sum : ∑ i : Fin m, TothPTL.rateLeR R β B D l i ≤ C_rate :=
    (Finset.sum_le_sum fun i _ => (hrl_bounds i).2).trans hr_sum
  have hPiece2 := poisson_piece2_bonf hβ0 hCr_pos hδm_pos hδm_le1 hM_bd hh_bd hδm_bd
    I R B D hDm hshift (fun i => (hrl_bounds i).1) hrl_sum
    (fun p => hb_mom p β (hβ_mom p) I R B hB m D hDm hDdisj hshift) S
  have hPiece3 : |(∑' k : S, TothPTL.poisVec (TothPTL.rateLeR R β B D l) k.1) -
      ∑' k : S, TothPTL.poisVec (TothPTL.rateR R β B D) k.1| ≤ ε / 4 := by
    rw [abs_sub_comm]
    exact (TothPTL.poisVec_tv_sub_le (fun i => (hrl_bounds i).1) (fun i => (hrl_bounds i).2) S).trans
      (hrl_diff.trans hPois_cut_bd)
  have h1 := abs_sub_le ((I.μ {ω | ∃ k ∈ S, ∀ i, TothPTL.countAtI I B D ω i = (k i : ℝ)}).toReal)
    ((I.μ {ω | (fun i => ⌊TothPTL.countAtLeI I B D l ω i⌋₊) ∈ S}).toReal)
    (∑' k : S, TothPTL.poisVec (TothPTL.rateR R β B D) k.1)
  have h2 := abs_sub_le ((I.μ {ω | (fun i => ⌊TothPTL.countAtLeI I B D l ω i⌋₊) ∈ S}).toReal)
    (∑' k : S, TothPTL.poisVec (TothPTL.rateLeR R β B D l) k.1)
    (∑' k : S, TothPTL.poisVec (TothPTL.rateR R β B D) k.1)
  linarith

/-- Bridge from arbitrary `Decidable` instances (`by classical` vs `open Classical`) to `poisson_table_core`. -/
private lemma poisson_table_bridge {d : ℕ} {C ε β : ℝ}
    (hcore : ∀ (I : TothPTL.InterchangeData d β) (R : TothPTL.RWData d)
      (B : Finset (TothPTL.Lat d)), (B.card : ℝ) ≤ C * β ^ ((d : ℝ) / 2) →
      ∀ (m : ℕ) (D : Fin m → Set (ℕ × (ℚ → TothPTL.Lat d))),
        (∀ i, MeasurableSet (D i)) →
        (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
        (∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ TothPTL.shiftA a j ∈ D i)) →
      ∀ S : Set (Fin m → ℕ),
        |(I.μ {ω | ∃ k ∈ S, ∀ i, TothPTL.countAtI I B D ω i = (k i : ℝ)}).toReal -
          ∑' k : S, TothPTL.poisVec (TothPTL.rateR R β B D) k.1| ≤ ε)
    (Ω : Type) [instM : MeasurableSpace Ω] (μ : Measure Ω) [instP : IsProbabilityMeasure μ]
    (bells : TothPTL.Edge d → Ω → Finset ℝ)
    (count' : TothPTL.Edge d → ℝ → ℝ → Ω → ℕ)
    (hcount'_eq : ∀ e s t ω, count' e s t ω = ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card)
    (hbells_mem : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_meas' : ∀ e s t, Measurable (count' e s t))
    (hcount_law' : ∀ (n : ℕ) (edge : Fin n → TothPTL.Edge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, count' (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (touches' : TothPTL.Edge d → TothPTL.Lat d → Prop)
    (step' : Ω → ℝ × TothPTL.Lat d → ℝ × TothPTL.Lat d → Prop)
    (htouches'_eq : ∀ e x, touches' e x ↔ TothPTL.edgeTouches e x)
    (hstep'_eq : ∀ ω p r, step' ω p r ↔ TothPTL.interchangeStep bells ω p r)
    (π : ℝ → Ω → Equiv.Perm (TothPTL.Lat d))
    (hπ_meas : ∀ t x, Measurable (fun ω => π t ω x))
    (hπ_path' : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step' ω) (0, x) (a, y) ∧
         ∀ e, touches' e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (Ξ : Type) [instMΞ : MeasurableSpace Ξ] (ν : Measure Ξ) [instPΞ : IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hN0_meas : ∀ i, Measurable (Nproc i 0))
    (hN_meas : ∀ i t, Measurable (Nproc i t))
    (hN0 : ∀ i ξ, Nproc i 0 ξ = 0)
    (hN_mono : ∀ i ξ, Monotone (fun t => Nproc i t ξ))
    (hN_law : ∀ (n : ℕ) (e : Fin n → Fin d × Bool) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (B : Finset (TothPTL.Lat d)) (hB : (B.card : ℝ) ≤ C * β ^ ((d : ℝ) / 2))
    (m : ℕ) (D : Fin m → Set (ℕ × (ℚ → TothPTL.Lat d)))
    (hDm : ∀ i, MeasurableSet (D i))
    (hDdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hshift : ∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ TothPTL.shiftA a j ∈ D i))
    (countAt' : Ω → Fin m → ℝ) (rate' : Fin m → ℝ)
    (hcountAt'_eq : ∀ ω i, countAt' ω i =
      ∑ x ∈ B, ∑' n : ℕ,
        if (0 < n + 1 ∧ Nat.iterate (π β ω : TothPTL.Lat d → TothPTL.Lat d) (n + 1) x = x ∧
            ∀ k : ℕ, 0 < k → k < n + 1 → Nat.iterate (π β ω : TothPTL.Lat d → TothPTL.Lat d) k x ∉ ({x} : Finset _)) ∧
           (n + 1, fun u : ℚ =>
             let t := min ((n + 1 : ℕ) : ℝ) (max 0 (u : ℝ))
             π ((t - (⌊t⌋₊ : ℝ)) * β) ω (Nat.iterate (π β ω : TothPTL.Lat d → TothPTL.Lat d) ⌊t⌋₊ x)) ∈ D i
        then (1 : ℝ) / (((Finset.range (n + 1)).filter (fun j : ℕ =>
          let t := min ((n + 1 : ℕ) : ℝ) (max 0 ((j : ℚ) : ℝ))
          π ((t - (⌊t⌋₊ : ℝ)) * β) ω (Nat.iterate (π β ω : TothPTL.Lat d → TothPTL.Lat d) ⌊t⌋₊ x) ∈ B)).card : ℝ)
        else 0)
    (hrate'_eq : ∀ i, rate' i =
      ∑ x ∈ B, ∑' n : ℕ, ∫ ξ,
        if (fun j => x j + (Nproc (j, true) (((n : ℝ) + 1) * β) ξ : ℤ) - Nproc (j, false) (((n : ℝ) + 1) * β) ξ) = x ∧
           (n + 1, fun u : ℚ => fun j => x j +
             (Nproc (j, true) (min ((n + 1 : ℕ) : ℝ) (max 0 (u : ℝ)) * β) ξ : ℤ) -
             Nproc (j, false) (min ((n + 1 : ℕ) : ℝ) (max 0 (u : ℝ)) * β) ξ) ∈ D i
        then (1 : ℝ) / (((Finset.range (n + 1)).filter (fun j : ℕ =>
          (fun r => x r + (Nproc (r, true) (min ((n + 1 : ℕ) : ℝ) (max 0 ((j : ℚ) : ℝ)) * β) ξ : ℤ) -
            Nproc (r, false) (min ((n + 1 : ℕ) : ℝ) (max 0 ((j : ℚ) : ℝ)) * β) ξ) ∈ B)).card : ℝ)
        else 0 ∂ν)
    (S : Set (Fin m → ℕ)) :
    |(μ {ω | ∃ k ∈ S, ∀ i, countAt' ω i = (k i : ℝ)}).toReal -
      ∑' k : S, ∏ i, Real.exp (-rate' i) * (rate' i) ^ (k.val i) / ((k.val i).factorial : ℝ)| ≤ ε := by
  have hcm : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card) := fun e s t => by
    have heq : (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card) = count' e s t :=
      funext fun ω => (hcount'_eq e s t ω).symm
    rw [heq]; exact hcount_meas' e s t
  have hcl : ∀ (n : ℕ) (edge : Fin n → TothPTL.Edge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) := fun n edge a b k hab hdisj => by
    have hset : {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i} =
        {ω | ∀ i, count' (edge i) (a i) (b i) ω = k i} := by
      ext ω; simp only [Set.mem_ofPred_eq, hcount'_eq]
    rw [hset]; exact hcount_law' n edge a b k hab hdisj
  have hpp : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (TothPTL.interchangeStep bells ω) (0, x) (a, y) ∧
         ∀ e, TothPTL.edgeTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0 := fun t ht0 htβ => by
    have hset : {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (TothPTL.interchangeStep bells ω) (0, x) (a, y) ∧
         ∀ e, TothPTL.edgeTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} =
        {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step' ω) (0, x) (a, y) ∧
         ∀ e, touches' e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      have hst : TothPTL.interchangeStep bells ω = step' ω := funext fun p => funext fun r => propext (hstep'_eq ω p r).symm
      rw [hst]; simp_rw [htouches'_eq]
    rw [hset]; exact hπ_path' t ht0 htβ
  let I : TothPTL.InterchangeData d β := ⟨Ω, instM, μ, instP, bells, hbells_mem, hcm, hcl, π, hπ_meas, hpp⟩
  let R : TothPTL.RWData d := ⟨Ξ, instMΞ, ν, instPΞ, Nproc, hN0_meas, hN_meas, hN0, hN_mono, hN_law⟩
  have hres := hcore I R B hB m D hDm hDdisj hshift S
  have hc_eq : ∀ ω i, countAt' ω i = TothPTL.countAtI I B D ω i := fun ω i => by
    rw [hcountAt'_eq ω i]
    dsimp only [TothPTL.countAtI, TothPTL.hitI, TothPTL.orbitI, TothPTL.recXI, TothPTL.hitsB, I]
    refine Finset.sum_congr rfl fun x _ => tsum_congr fun n => ?_
    by_cases hP : (0 < n + 1 ∧ Nat.iterate (π β ω : TothPTL.Lat d → TothPTL.Lat d) (n + 1) x = x ∧
        ∀ k : ℕ, 0 < k → k < n + 1 → Nat.iterate (π β ω : TothPTL.Lat d → TothPTL.Lat d) k x ∉ ({x} : Finset _)) ∧
        (n + 1, fun u : ℚ =>
          let t := min ((n + 1 : ℕ) : ℝ) (max 0 (u : ℝ))
          π ((t - (⌊t⌋₊ : ℝ)) * β) ω (Nat.iterate (π β ω : TothPTL.Lat d → TothPTL.Lat d) ⌊t⌋₊ x)) ∈ D i
    · simp only [hP]
    · simp only [hP, ↓reduceIte]
  have hr_eq : ∀ i, rate' i = TothPTL.rateR R β B D i := fun i => by
    rw [hrate'_eq i]
    have hrw : ∀ x ξ t, TothPTL.rwPos R x ξ t = fun j => x j + (Nproc (j, true) t ξ : ℤ) - Nproc (j, false) t ξ :=
      fun _ _ _ => rfl
    dsimp only [TothPTL.rateR, TothPTL.recYR, TothPTL.hitsB]
    simp_rw [hrw]
    dsimp only [R]
  have hset_eq : {ω | ∃ k ∈ S, ∀ i, countAt' ω i = (k i : ℝ)} =
      {ω | ∃ k ∈ S, ∀ i, TothPTL.countAtI I B D ω i = (k i : ℝ)} := by
    ext ω
    change (∃ k ∈ S, ∀ i, countAt' ω i = (k i : ℝ)) ↔ (∃ k ∈ S, ∀ i, TothPTL.countAtI I B D ω i = (k i : ℝ))
    simp_rw [hc_eq]
  have hrhs_eq : (∑' k : S, ∏ i, Real.exp (-rate' i) * (rate' i) ^ (k.val i) / ((k.val i).factorial : ℝ)) =
      ∑' k : S, TothPTL.poisVec (TothPTL.rateR R β B D) k.1 := by
    refine tsum_congr fun k => Finset.prod_congr rfl fun i _ => ?_
    rw [hr_eq i]; rfl
  rw [hset_eq, hrhs_eq]
  exact hres

end Helpers

theorem Conjectures.EdgePublic.TothPoissonTableOfLoops : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let Dir := Fin d × Bool
∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
 (N : Dir → ℝ → Ξ → ℕ),
(∀ i, Measurable (N i 0)) → (∀ i t, Measurable (N i t)) →
(∀ i ξ, N i 0 ξ = 0) → (∀ i ξ, Monotone (fun t => N i t ξ)) →
(∀ (n : ℕ) (e : Fin n → Dir) (a b : Fin n → ℝ) (k : Fin n → ℕ),
 (∀ i, 0 ≤ a i ∧ a i < b i) →
 (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
 (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
 ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
let rw := fun (x : X) ξ t i => x i + (N (i,true) t ξ : ℤ) - N (i,false) t ξ
let G := fun (x y : X) => ∑' i : ℕ, (ν {ξ | rw x ξ (((i:ℝ)+1)*β) = y}).toReal

let A := ℕ × (ℚ → X)
let recX := fun (ω : Ω) (x : X) (j : ℕ) => (j,fun u : ℚ =>
 let t := min (j : ℝ) (max 0 (u:ℝ))
 π ((t - (⌊t⌋₊:ℝ))*β) ω (orbit ω ⌊t⌋₊ x))
let recY := fun (ξ : Ξ) (x : X) (j : ℕ) => (j,fun u : ℚ =>
 rw x ξ (min (j : ℝ) (max 0 (u:ℝ))*β))
let realM := fun (T : Finset X) x y (infOnly : Bool) (B : Set A) =>
 (μ {ω | (infOnly = true → free ω x) ∧
    ∃ j, hit ω T x y j ∧ recX ω x j ∈ B}).toReal
let refM := fun (x y : X) (B : Set A) => ∑' i : ℕ,
 (ν {ξ | rw x ξ (((i:ℝ)+1)*β) = y ∧ recY ξ x (i+1) ∈ B}).toReal

∀ (B : Finset X), (B.card:ℝ) ≤ C*β^((d:ℝ)/2) →
let hits := fun (a : A) => ((Finset.range a.1).filter (fun i : ℕ => a.2 (i:ℚ) ∈ B)).card
let shift := fun (a : A) (j : ℕ) => (a.1, fun t : ℚ =>
 let u := min (a.1:ℚ) (max 0 t)+j
 a.2 (u - (⌊u / (a.1:ℚ)⌋₊:ℚ)*a.1))
∀ (m : ℕ) (D : Fin m → Set A), (∀ i, MeasurableSet (D i)) →
 (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
 (∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ shift a j ∈ D i)) →
let countAt := fun ω i => ∑ x ∈ B, ∑' n : ℕ,
 if hit ω {x} x x (n+1) ∧ recX ω x (n+1) ∈ D i then (1:ℝ)/hits (recX ω x (n+1)) else 0
let rate := fun i => ∑ x ∈ B, ∑' n : ℕ, ∫ ξ,
 if rw x ξ (((n:ℝ)+1)*β) = x ∧ recY ξ x (n+1) ∈ D i then
 (1:ℝ)/hits (recY ξ x (n+1)) else 0 ∂ν
∀ S : Set (Fin m → ℕ),
 |(μ {ω | ∃ k ∈ S, ∀ i, countAt ω i = (k i:ℝ)}).toReal -
  ∑' k : S, ∏ i, Real.exp (-rate i)*(rate i)^(k.val i)/((k.val i).factorial:ℝ)| ≤ ε)) := by
  classical
  intro d hd C hC ε hε
  obtain ⟨b, hb1, hb⟩ := poisson_table_core d hd C hC ε hε
  refine ⟨b, hb1, ?_⟩
  intro β hβ X E tip touches Ω instM μ instP bells count hbells_mem hcount_meas hcount_law
    quiet step π hπ_meas hπ_path orbit hit free Dir Ξ instMΞ ν instPΞ Nproc hN0_meas hN_meas hN0 hN_mono hN_law
    rw_fn G A recX recY realM refM B hB hits shift m D hDm hDdisj hshift countAt rate S
  have htip : ∀ e : E, tip e = TothPTL.edgeTip e := fun e => funext fun j => rfl
  have htouch : ∀ e x, touches e x ↔ TothPTL.edgeTouches e x := fun e x => by
    dsimp only [touches, TothPTL.edgeTouches]; rw [htip e]
  refine poisson_table_bridge (hb β hβ) Ω μ bells count
    (fun _ _ _ _ => rfl)
    hbells_mem hcount_meas hcount_law touches step htouch
    (fun ω p r => by
      dsimp only [step, quiet, TothPTL.interchangeStep, TothPTL.interchangeQuiet]
      simp_rw [htouch, htip]; rfl)
    π hπ_meas hπ_path Ξ ν Nproc hN0_meas hN_meas hN0 hN_mono hN_law B hB m D hDm hDdisj hshift countAt rate
    (fun _ _ => rfl)
    (fun _ => rfl)
    S
