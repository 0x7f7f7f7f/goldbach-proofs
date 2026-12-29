import Mathlib
import Conjectures.CaccettaHaggkvist.FirstSubdiagonalOrder.Core

namespace FirstSubdiagonalOrderPort
open Finset
open scoped BigOperators Classical
section LCC2
variable {V : Type*} [Fintype V]

theorem realWeighted_local_seedBall_subdiagonal_allQ
    {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (j : ℕ) (hj1 : 1 ≤ j) (hjq : j ≤ q) (h2 : j = 1 ∨ δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ)) :
    ∀ (G : Digraph V), QFree G q →
      ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
      ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
      (∀ u ∈ seedBall G R (j - 1), δ ≤ wOutDeg G w u) →
      ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤
        wSet w (seedBall G R j) + lightCharge G w q δ (seedBall G R (j - 1)) := by
  induction j with
  | zero => omega
  | succ j' ih_j =>
    cases j' with
    | zero =>
      intro G _ w _ R s _ _ hsR _
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, seedBall_one, seedBall_zero,
        lightCharge_empty]
      linarith [le_trans (min_le_left s (2 * ((q - 1 + 1 : ℕ) : ℝ))) hsR]
    | succ j'' =>
      let j : ℕ := j'' + 2
      have hj2 : 2 ≤ j := by omega
      have hj_pos : 1 ≤ j - 1 := by omega
      have hδ_prev : δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ) := by
        rcases h2 with h | h
        · omega
        · exact h
      have ih_prev :
          ∀ (G : Digraph V), QFree G q →
            ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
            ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
            (∀ u ∈ seedBall G R (j - 2), δ ≤ wOutDeg G w u) →
            ((j - 2 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 2 : ℕ) : ℝ)) ≤
              wSet w (seedBall G R (j - 1)) + lightCharge G w q δ (seedBall G R (j - 2)) := by
        have h2_prev : j'' + 1 = 1 ∨ δ ≤ 2 * ((q - (j'' + 1) + 2 : ℕ) : ℝ) := by
          right
          have hle : q - j + 2 ≤ q - (j'' + 1) + 2 := by omega
          have hcast : ((q - j + 2 : ℕ) : ℝ) ≤ ((q - (j'' + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hle
          linarith
        have hstep := ih_j (by omega) (by omega) h2_prev
        intro G hQ w hw R s hs_pos hs_δ hs_R hdeg
        simpa [j, show q - (j'' + 1) + 1 = q - j + 2 by omega] using
          hstep G hQ w hw R s hs_pos hs_δ hs_R (by simpa [j] using hdeg)
      suffices hstrong : ∀ m : ℕ,
          ∀ (G : Digraph V), QFree G q →
            ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
            ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
            (∀ u ∈ seedBall G R (j - 1), δ ≤ wOutDeg G w u) →
            (seedBall G R (j - 1)).card = m →
            ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤
              wSet w (seedBall G R j) + lightCharge G w q δ (seedBall G R (j - 1)) by
        intro G hQ w hw R s hs_pos hs_δ hs_R hdeg
        exact hstrong (seedBall G R (j - 1)).card G hQ w hw R s hs_pos hs_δ hs_R hdeg rfl
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih_m =>
        intro G₀ hQ₀ w hw R₀ s hs_pos hs_δ hs_R₀ hdeg₀ hcard₀
        by_contra hfail
        push Not at hfail
        -- Step 1: Trim `R₀` to an inclusion-minimal subset `R ⊆ R₀` with `s ≤ wSet w R`.
        let cand : Finset (Finset V) := R₀.powerset.filter (fun R' => s ≤ wSet w R')
        have hcand_ne : cand.Nonempty := ⟨R₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Subset.rfl, hs_R₀⟩⟩
        rcases Finset.exists_min_image cand Finset.card hcand_ne with ⟨R, hRcand, hRmin⟩
        have hRsub : R ⊆ R₀ := Finset.mem_powerset.1 (Finset.mem_filter.1 hRcand).1
        have hs_R : s ≤ wSet w R := (Finset.mem_filter.1 hRcand).2
        have hXsub : seedBall G₀ R (j - 1) ⊆ seedBall G₀ R₀ (j - 1) :=
          seedBall_mono_seed G₀ hRsub (j - 1)
        have hYsub : seedBall G₀ R j ⊆ seedBall G₀ R₀ j :=
          seedBall_mono_seed G₀ hRsub j
        have hdegR : ∀ u ∈ seedBall G₀ R (j - 1), δ ≤ wOutDeg G₀ w u :=
          fun u hu => hdeg₀ u (hXsub hu)
        have hY_le : wSet w (seedBall G₀ R j) ≤ wSet w (seedBall G₀ R₀ j) :=
          wSet_mono_dp hYsub fun v _ => le_trans zero_le_one (hw v)
        have hN_le : lightCharge G₀ w q δ (seedBall G₀ R (j - 1)) ≤
            lightCharge G₀ w q δ (seedBall G₀ R₀ (j - 1)) :=
          lightCharge_mono G₀ w q δ hXsub
        have hfailR : wSet w (seedBall G₀ R j) + lightCharge G₀ w q δ (seedBall G₀ R (j - 1)) <
            ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) := by linarith
        have hXcard_le : (seedBall G₀ R (j - 1)).card ≤ m := hcard₀ ▸ Finset.card_le_card hXsub
        have hXcard_eq : (seedBall G₀ R (j - 1)).card = m := by
          rcases Nat.eq_or_lt_of_le hXcard_le with heq | hlt
          · exact heq
          · exact absurd (ih_m _ hlt G₀ hQ₀ w hw R s hs_pos hs_δ hs_R hdegR rfl) (not_le_of_gt hfailR)
        have hR_ne : R.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp] at hs_R
          simp only [wSet, Finset.sum_empty] at hs_R
          linarith
        have hR_card_le : R.card ≤ q + 1 := by
          by_contra hgt
          rcases hR_ne with ⟨x, hxR⟩
          have herase_card : q + 1 ≤ (R.erase x).card := by
            rw [Finset.card_erase_of_mem hxR]; omega
          have herase_w : s ≤ wSet w (R.erase x) := by
            have h1 : ((R.erase x).card : ℝ) ≤ wSet w (R.erase x) :=
              card_le_wSet_of_one_le fun v _ => hw v
            have h2 : ((q + 1 : ℕ) : ℝ) ≤ ((R.erase x).card : ℝ) := by exact_mod_cast herase_card
            linarith
          have herase_cand : R.erase x ∈ cand :=
            Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Subset.trans (Finset.erase_subset _ _) hRsub), herase_w⟩
          have hle := hRmin (R.erase x) herase_cand
          rw [Finset.card_erase_of_mem hxR] at hle
          omega
        -- Step 2: Row restriction `G := restrictOut G₀ X`.
        let X : Finset V := seedBall G₀ R (j - 1)
        let Y : Finset V := seedBall G₀ R j
        let G : Digraph V := restrictOut G₀ X
        have hQ : QFree G q := qFree_restrictOut hQ₀ X
        have hseed_eq : ∀ r : ℕ, r ≤ j → seedBall G R r = seedBall G₀ R r := fun r hr =>
          seedBall_restrictOut_eq G₀ R X Subset.rfl r (by omega)
        have hX_eq : seedBall G R (j - 1) = X := hseed_eq (j - 1) (by omega)
        have hY_eq : seedBall G R j = Y := hseed_eq j le_rfl
        have hRX : R ⊆ X := subset_seedBall_of_pos G₀ R hj_pos
        have hXY : X ⊆ Y := seedBall_mono_radius G₀ R (by omega)
        have hdeg : ∀ u ∈ X, δ ≤ wOutDeg G w u := fun u hu => by
          rw [restrictOut_wOutDeg_of_mem G₀ X w hu]
          exact hdegR u hu
        have hno_out : ∀ u v : V, G.adj u v → u ∈ X := fun _ _ h => h.1
        have hfailG : wSet w Y + lightCharge G w q δ X <
            ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) := by
          rwa [lightCharge_restrictOut G₀ w q δ Subset.rfl]
        -- Reusable outer IH at any root `c ∈ R`.
        have hroot_ball : ∀ c ∈ R,
            ((j - 1 : ℕ) : ℝ) * δ ≤
              wSet w (puncturedOutBall G c (j - 1)) + lightCharge G w q δ X := by
          intro c hcR
          have hcX : c ∈ X := hRX hcR
          have hsub_prev : seedBall G (G.outN {c}) (j - 2) ⊆ X := by
            rw [← hX_eq]
            simpa [show j - 2 + 1 = j - 1 by omega] using seedBall_outN_pt_subset G hcR (j - 2)
          have hdeg_c : ∀ u ∈ seedBall G (G.outN {c}) (j - 2), δ ≤ wOutDeg G w u :=
            fun u hu => hdeg u (hsub_prev hu)
          have hih := ih_prev G hQ w hw (G.outN {c}) δ hδ_pos le_rfl (hdeg c hcX) hdeg_c
          rw [seedBall_outN_eq_puncturedOutBall hQ c (by omega), min_eq_left hδ_prev] at hih
          have hN_sub := lightCharge_mono G w q δ hsub_prev
          have hj_cast : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
            have : j - 1 = (j - 2) + 1 := by omega
            exact_mod_cast this
          rw [hj_cast, add_mul, one_mul]
          linarith
        -- Step 3: `2 ≤ R.card`.
        have hR_card_ge2 : 2 ≤ R.card := by
          by_contra hlt
          have hR1 : R.card = 1 := by
            have := Finset.card_pos.2 hR_ne
            omega
          rcases Finset.card_eq_one.1 hR1 with ⟨c, hReq⟩
          have hcR : c ∈ R := hReq ▸ Finset.mem_singleton_self c
          have hwc : s ≤ w c := by
            rw [hReq] at hs_R
            simpa [wSet] using hs_R
          have hH_sub : puncturedOutBall G c (j - 1) ⊆ Y := by
            rw [← hY_eq, ← seedBall_outN_eq_puncturedOutBall hQ c (by omega)]
            simpa [show j - 1 + 1 = j by omega] using seedBall_outN_pt_subset G hcR (j - 1)
          have hdisj : Disjoint ({c} : Finset V) (puncturedOutBall G c (j - 1)) := by
            rw [Finset.disjoint_singleton_left]
            exact notMem_puncturedOutBall_self G c (j - 1)
          have hunion_sub : {c} ∪ puncturedOutBall G c (j - 1) ⊆ Y :=
            Finset.union_subset (Finset.singleton_subset_iff.2 (hXY (hRX hcR))) hH_sub
          have hsum_le : w c + wSet w (puncturedOutBall G c (j - 1)) ≤ wSet w Y := by
            have h1 := wSet_mono_dp hunion_sub (fun v _ => le_trans zero_le_one (hw v))
            unfold wSet at h1 ⊢
            rw [Finset.sum_union hdisj, Finset.sum_singleton] at h1
            exact h1
          have hball := hroot_ball c hcR
          have hmin : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ s := min_le_left _ _
          linarith
        -- Step 4: Every `v ∈ X` has a parent in `X`.
        have hpred : ∀ v ∈ X, ∃ p ∈ X, G.adj p v := by
          intro v hvX
          by_cases hvR : v ∈ R
          · by_contra hno_p
            push Not at hno_p
            have hno_in : ∀ a : V, ¬ G.adj a v := fun a hav => hno_p a (hno_out a v hav) hav
            have hne_other : (R.erase v).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hvR]; omega
            rcases hne_other with ⟨z, hz_er⟩
            have hzv : z ≠ v := (Finset.mem_erase.1 hz_er).1
            have hzR : z ∈ R := (Finset.mem_erase.1 hz_er).2
            let G' := transferGraph G v z
            let w' := transferWeight w v z
            let R' := R.erase v
            have hsubG' : Subdigraph G' G :=
              transferGraph_subdigraph_of_parents fun a hav => absurd hav (hno_in a)
            have hQ' : QFree G' q := qFree_mono hsubG' hQ
            have hw' : ∀ x, (1 : ℝ) ≤ w' x := one_le_transferWeight hw v z
            have hs_R' : s ≤ wSet w' R' := by
              rwa [wSet_transfer_erase_eq w hvR hzR hzv.symm]
            have hX'_sub : seedBall G' R' (j - 1) ⊆ X.erase v := by
              intro x hx
              have hxX : x ∈ X := hX_eq ▸ seedBall_mono_graph hsubG' R (j - 1)
                (seedBall_mono_seed G' (Finset.erase_subset v R) (j - 1) hx)
              have hxv : x ≠ v := fun heq =>
                notMem_seedBall_transfer G (Finset.notMem_erase v R) (j - 1) (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxv, hxX⟩
            have hY'_sub : seedBall G' R' j ⊆ Y.erase v := by
              intro x hx
              have hxY : x ∈ Y := hY_eq ▸ seedBall_mono_graph hsubG' R j
                (seedBall_mono_seed G' (Finset.erase_subset v R) j hx)
              have hxv : x ≠ v := fun heq =>
                notMem_seedBall_transfer G (Finset.notMem_erase v R) j (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxv, hxY⟩
            have hdeg' : ∀ x ∈ seedBall G' R' (j - 1), δ ≤ wOutDeg G' w' x := by
              intro x hx
              have hx_er := hX'_sub hx
              exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
                (wOutDeg_le_transfer G (fun y => le_trans zero_le_one (hw y))
                  hzv.symm (hno_in z) (Finset.mem_erase.1 hx_er).1)
            have hcard_lt : (seedBall G' R' (j - 1)).card < m := by
              rw [← hXcard_eq]
              exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem hvX)
            have hIH := ih_m _ hcard_lt G' hQ' w' hw' R' s hs_pos hs_δ hs_R' hdeg' rfl
            have hY'_le : wSet w' (seedBall G' R' j) ≤ wSet w Y := by
              calc
                wSet w' (seedBall G' R' j) ≤ wSet w' (Y.erase v) :=
                  wSet_mono_dp hY'_sub fun y _ => le_trans zero_le_one (hw' y)
                _ = wSet w Y := wSet_transfer_erase_eq w (hXY hvX) (hXY (hRX hzR)) hzv.symm
            have hN'_le : lightCharge G' w' q δ (seedBall G' R' (j - 1)) ≤ lightCharge G w q δ X := by
              calc
                lightCharge G' w' q δ (seedBall G' R' (j - 1))
                    ≤ lightCharge G' w' q δ (X.erase v) := lightCharge_mono G' w' q δ hX'_sub
                _ ≤ lightCharge G w q δ (X.erase v) :=
                    lightCharge_transfer_le (by omega) hQ' hw hδ_le hzv.symm (hno_in z)
                      (Finset.notMem_erase v X) (fun x hx => hdeg x (Finset.mem_erase.1 hx).2)
                _ ≤ lightCharge G w q δ X := lightCharge_mono G w q δ (Finset.erase_subset v X)
            linarith
          · rcases exists_parent_in_seedBall_of_notMem (hX_eq.symm ▸ hvX) hvR with ⟨p, hp, hpv⟩
            exact ⟨p, hX_eq ▸ hp, hpv⟩
        -- Step 5: No nonseed `v ∈ X \ R` of weight `< δ` has a unique parent in `X`.
        have hno_uniq : ∀ v ∈ X, v ∉ R → w v < δ →
            ∀ p ∈ X, (∀ a ∈ X, G.adj a v → a = p) → False := by
          intro v hvX hvR hwv p hpX huniq
          have hdeg_p : δ ≤ wSet w (G.outN {p}) := hdeg p hpX
          have hex_z : ∃ z ∈ G.outN {p}, z ≠ v := by
            by_contra hall
            push Not at hall
            have hsub_v : G.outN {p} ⊆ {v} := fun z hz => Finset.mem_singleton.2 (hall z hz)
            have hle : wSet w (G.outN {p}) ≤ w v := by
              have h1 := wSet_mono_dp hsub_v (fun y _ => le_trans zero_le_one (hw y))
              simpa [wSet] using h1
            linarith
          rcases hex_z with ⟨z, hzO, hzv⟩
          have hpz : G.adj p z := by
            rcases G.mem_outN.1 hzO with ⟨x, hx, hxz⟩
            rw [Finset.mem_singleton] at hx
            exact hx ▸ hxz
          have hzY : z ∈ Y := by
            rw [← hY_eq]
            exact outN_subset_seedBall_succ G R hj_pos (hX_eq.symm ▸ hpX) hzO
          have hzv_nadj : ¬ G.adj z v := fun h => by
            have hzp : z = p := huniq z (hno_out z v h) h
            exact G.loopless p (hzp ▸ hpz)
          let G' := transferGraph G v z
          let w' := transferWeight w v z
          have hsubG' : Subdigraph G' G :=
            transferGraph_subdigraph_of_parents fun a hav => by
              have hap : a = p := huniq a (hno_out a v hav) hav
              exact hap ▸ hpz
          have hQ' : QFree G' q := qFree_mono hsubG' hQ
          have hw' : ∀ x, (1 : ℝ) ≤ w' x := one_le_transferWeight hw v z
          have hs_R' : s ≤ wSet w' R := by
            refine le_trans hs_R (Finset.sum_le_sum fun x hxR => ?_)
            exact transferWeight_ge_of_ne (fun y => le_trans zero_le_one (hw y))
              (fun heq => hvR (heq ▸ hxR))
          have hX'_sub : seedBall G' R (j - 1) ⊆ X.erase v := by
            intro x hx
            have hxX : x ∈ X := hX_eq ▸ seedBall_mono_graph hsubG' R (j - 1) hx
            have hxv : x ≠ v := fun heq => notMem_seedBall_transfer G hvR (j - 1) (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxv, hxX⟩
          have hY'_sub : seedBall G' R j ⊆ Y.erase v := by
            intro x hx
            have hxY : x ∈ Y := hY_eq ▸ seedBall_mono_graph hsubG' R j hx
            have hxv : x ≠ v := fun heq => notMem_seedBall_transfer G hvR j (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxv, hxY⟩
          have hdeg' : ∀ x ∈ seedBall G' R (j - 1), δ ≤ wOutDeg G' w' x := by
            intro x hx
            have hx_er := hX'_sub hx
            exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
              (wOutDeg_le_transfer G (fun y => le_trans zero_le_one (hw y))
                hzv.symm hzv_nadj (Finset.mem_erase.1 hx_er).1)
          have hcard_lt : (seedBall G' R (j - 1)).card < m := by
            rw [← hXcard_eq]
            exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem hvX)
          have hIH := ih_m _ hcard_lt G' hQ' w' hw' R s hs_pos hs_δ hs_R' hdeg' rfl
          have hY'_le : wSet w' (seedBall G' R j) ≤ wSet w Y := by
            calc
              wSet w' (seedBall G' R j) ≤ wSet w' (Y.erase v) :=
                wSet_mono_dp hY'_sub fun y _ => le_trans zero_le_one (hw' y)
              _ = wSet w Y := wSet_transfer_erase_eq w (hXY hvX) hzY hzv.symm
          have hN'_le : lightCharge G' w' q δ (seedBall G' R (j - 1)) ≤ lightCharge G w q δ X := by
            calc
              lightCharge G' w' q δ (seedBall G' R (j - 1))
                  ≤ lightCharge G' w' q δ (X.erase v) := lightCharge_mono G' w' q δ hX'_sub
              _ ≤ lightCharge G w q δ (X.erase v) :=
                  lightCharge_transfer_le (by omega) hQ' hw hδ_le hzv.symm hzv_nadj
                    (Finset.notMem_erase v X) (fun x hx => hdeg x (Finset.mem_erase.1 hx).2)
              _ ≤ lightCharge G w q δ X := lightCharge_mono G w q δ (Finset.erase_subset v X)
          linarith
        -- Step 6: Extract anchor `c ∈ R` with an outside parent `u₀ ∈ X \ R` and either
        -- `W 1 ∩ R = ∅` (acyclic source case) or `2 ≤ (W 1).card` (cyclic entry case).
        have hanchor : ∃ c ∈ R,
            (∃ u₀ ∈ backLayer G X c 1, u₀ ∉ R) ∧
            ((∀ u ∈ backLayer G X c 1, u ∉ R) ∨ 2 ≤ (backLayer G X c 1).card) := by
          by_cases hsrc : ∃ c ∈ R, ∀ x ∈ R, ¬ G.adj x c
          · rcases hsrc with ⟨c, hcR, hc_src⟩
            have hcX : c ∈ X := hRX hcR
            have hW1_disj : ∀ u ∈ backLayer G X c 1, u ∉ R := by
              intro u huW1 huR
              rcases Finset.mem_sdiff.1 huW1 with ⟨huB1, huB0⟩
              have huB1' : u ∈ backBall G X c 0 ∪ (G.inN (backBall G X c 0) ∩ X) := huB1
              rcases Finset.mem_union.1 huB1' with hu0 | hu_in
              · exact huB0 hu0
              · rcases G.mem_inN.1 (Finset.mem_inter.1 hu_in).1 with ⟨v, hv0, huv⟩
                exact hc_src u huR ((mem_backBall_zero.1 hv0).2 ▸ huv)
            rcases hpred c hcX with ⟨u₀, hu₀X, hu₀c⟩
            have hu₀W1 : u₀ ∈ backLayer G X c 1 := by
              refine Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj hu₀X
                (mem_backBall_zero.2 ⟨hcX, rfl⟩) hu₀c, ?_⟩
              intro hu0
              exact G.loopless c ((mem_backBall_zero.1 hu0).2 ▸ hu₀c)
            exact ⟨c, hcR, ⟨u₀, hu₀W1, hW1_disj u₀ hu₀W1⟩, Or.inl hW1_disj⟩
          · push Not at hsrc
            have hRcyc := isDirCycleSet_of_no_source_card_le_succ hQ hR_ne hR_card_le hsrc
            by_cases hentry : ∃ c ∈ R, ∃ u₀ ∈ X, u₀ ∉ R ∧ G.adj u₀ c
            · rcases hentry with ⟨c, hcR, u₀, hu₀X, hu₀R, hu₀c⟩
              have hcX : c ∈ X := hRX hcR
              rcases hsrc c hcR with ⟨p_in, hp_inR, hp_inc⟩
              have hu₀W1 : u₀ ∈ backLayer G X c 1 := by
                refine Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj hu₀X
                  (mem_backBall_zero.2 ⟨hcX, rfl⟩) hu₀c, ?_⟩
                intro hu0
                exact G.loopless c ((mem_backBall_zero.1 hu0).2 ▸ hu₀c)
              have hpinW1 : p_in ∈ backLayer G X c 1 := by
                refine Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj (hRX hp_inR)
                  (mem_backBall_zero.2 ⟨hcX, rfl⟩) hp_inc, ?_⟩
                intro hp0
                exact G.loopless c ((mem_backBall_zero.1 hp0).2 ▸ hp_inc)
              have hne_pu : p_in ≠ u₀ := fun heq => hu₀R (heq ▸ hp_inR)
              have hcard2 : 2 ≤ (backLayer G X c 1).card :=
                Finset.one_lt_card.2 ⟨p_in, hpinW1, u₀, hu₀W1, hne_pu⟩
              exact ⟨c, hcR, ⟨u₀, hu₀W1, hu₀R⟩, Or.inr hcard2⟩
            · -- Cyclic `R` with NO outside entry from `X \ R`: closed by outer IH on `B = O(R) \ R`!
              exfalso
              push Not at hentry
              let B_ext : Finset V := outBoundary G R
              by_cases hBemp : B_ext = ∅
              · -- Every vertex of `R` has all successors inside `R`, hence unique successor of weight `≥ δ`.
                rcases hRcyc.2 with ⟨_, hcardR, f, hinj, hmem, hadj⟩
                have hfw : ∀ i : Fin (q + 1), δ ≤ w (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := by
                  intro i
                  have hsub := isDirCycleSet_outN_subset hQ hcardR hinj hmem hadj i
                  change G.outN {f i} ⊆ insert _ B_ext at hsub
                  rw [hBemp] at hsub
                  have hsub' : G.outN {f i} ⊆ {f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩} := by
                    simpa using hsub
                  have hle : wOutDeg G w (f i) ≤ w (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := by
                    have h1 := wSet_mono_dp hsub' (fun v _ => le_trans zero_le_one (hw v))
                    simpa [wOutDeg, wSet] using h1
                  linarith [hdeg (f i) (hRX (hmem i))]
                have hR_ge : ((q + 1 : ℕ) : ℝ) * δ ≤ wSet w R := by
                  have hsum : ∑ i : Fin (q + 1), δ ≤
                      ∑ i : Fin (q + 1), w (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) :=
                    Finset.sum_le_sum fun i _ => hfw i
                  have hlhs : ∑ _i : Fin (q + 1), δ = ((q + 1 : ℕ) : ℝ) * δ := by
                    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                  let σ : Fin (q + 1) ≃ Fin (q + 1) :=
                    { toFun := fun i => ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
                      invFun := fun i => ⟨(i.1 + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
                      left_inv := fun i => by
                        apply Fin.ext; simp only [Nat.mod_add_mod]
                        rw [show i.1 + 1 + q = i.1 + (q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
                      right_inv := fun i => by
                        apply Fin.ext; simp only [Nat.mod_add_mod]
                        rw [show i.1 + q + 1 = i.1 + (q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
                  have hrhs : ∑ i : Fin (q + 1), w (f (σ i)) = wSet w R := by
                    rw [Fintype.sum_equiv σ (fun i => w (f (σ i))) (fun i => w (f i)) (fun _ => rfl)]
                    unfold wSet
                    rw [← isDirCycleSet_image_eq hcardR hinj hmem, Finset.sum_image (fun _ _ _ _ h => hinj h)]
                  change ∑ i : Fin (q + 1), δ ≤ ∑ i : Fin (q + 1), w (f (σ i)) at hsum
                  linarith
                have hRY : wSet w R ≤ wSet w Y :=
                  wSet_mono_dp (Subset.trans hRX hXY) (fun v _ => le_trans zero_le_one (hw v))
                have hN_nn : 0 ≤ lightCharge G w q δ X := lightCharge_nonneg G w q δ X
                have hj_le_q : ((j - 1 : ℕ) : ℝ) + 1 ≤ ((q + 1 : ℕ) : ℝ) := by
                  have : j - 1 + 1 ≤ q + 1 := by omega
                  exact_mod_cast this
                have hmin : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ δ := le_trans (min_le_left _ _) hs_δ
                nlinarith
              · have hBne : B_ext.Nonempty := Finset.nonempty_iff_ne_empty.2 hBemp
                have hB_sub_outR : B_ext ⊆ G.outN R := fun y hy => by
                  rcases (mem_outBoundary.1 hy).2 with ⟨x, hxR, hxy⟩
                  exact G.mem_outN.2 ⟨x, hxR, hxy⟩
                have hJB_sub : ∀ r : ℕ, seedBall G B_ext r ⊆ seedBall G R (r + 1) := fun r =>
                  Subset.trans (seedBall_mono_seed G hB_sub_outR r)
                    (seedBall_outN_subset_seedBall_succ G R r)
                have hJB_disj : ∀ r : ℕ, r ≤ j - 1 → Disjoint R (seedBall G B_ext r) := by
                  intro r
                  induction r with
                  | zero => intro _; simp [seedBall_zero]
                  | succ r' ih =>
                    intro hr
                    cases r' with
                    | zero =>
                      rw [seedBall_one, Finset.disjoint_left]
                      intro x hxR hxB
                      exact (mem_outBoundary.1 hxB).1 hxR
                    | succ r'' =>
                      have hprev := ih (by omega)
                      rw [seedBall_succ_succ, Finset.disjoint_union_right]
                      refine ⟨hprev, Finset.disjoint_left.2 fun y hyR hyO => ?_⟩
                      rcases G.mem_outN.1 hyO with ⟨x, hxJB, hxy⟩
                      have hxX : x ∈ X := by
                        rw [← hX_eq]
                        exact seedBall_mono_radius G R (by omega) (hJB_sub (r'' + 1) hxJB)
                      have hx_notR : x ∉ R := fun hxR => Finset.disjoint_left.1 hprev hxR hxJB
                      exact hentry y hyR x hxX hx_notR hxy
                have hJB_prev_sub_X : seedBall G B_ext (j - 2) ⊆ X := by
                  rw [← hX_eq]
                  simpa [show j - 2 + 1 = j - 1 by omega] using hJB_sub (j - 2)
                have hJB_curr_sub_Y : seedBall G B_ext (j - 1) ⊆ Y := by
                  rw [← hY_eq]
                  simpa [show j - 1 + 1 = j by omega] using hJB_sub (j - 1)
                have hdeg_B : ∀ u ∈ seedBall G B_ext (j - 2), δ ≤ wOutDeg G w u :=
                  fun u hu => hdeg u (hJB_prev_sub_X hu)
                have hwB_pos : 0 < wSet w B_ext := by
                  have h1 : (B_ext.card : ℝ) ≤ wSet w B_ext := card_le_wSet_of_one_le fun v _ => hw v
                  have h2 : (1 : ℝ) ≤ (B_ext.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hBne
                  linarith
                let sB : ℝ := min δ (wSet w B_ext)
                have hsB_pos : 0 < sB := lt_min hδ_pos hwB_pos
                have hsB_δ : sB ≤ δ := min_le_left _ _
                have hsB_B : sB ≤ wSet w B_ext := min_le_right _ _
                have hihB := ih_prev G hQ w hw B_ext sB hsB_pos hsB_δ hsB_B hdeg_B
                rw [min_eq_left (le_trans hsB_δ hδ_prev)] at hihB
                -- Split `Y` into disjoint `R` and `seedBall G B_ext (j - 1)`.
                have hY_split : wSet w R + wSet w (seedBall G B_ext (j - 1)) ≤ wSet w Y := by
                  have h1 := wSet_mono_dp
                    (Finset.union_subset (Subset.trans hRX hXY) hJB_curr_sub_Y)
                    (fun v _ => le_trans zero_le_one (hw v))
                  unfold wSet at h1 ⊢
                  rw [Finset.sum_union (hJB_disj (j - 1) le_rfl)] at h1
                  exact h1
                -- Split `lightCharge X` into `(2δ - w(R) - w(B_ext))_+` plus `lightCharge (J_{j-2}(B_ext))`.
                have hN_split : max 0 (2 * δ - wSet w R - wSet w B_ext) +
                    lightCharge G w q δ (seedBall G B_ext (j - 2)) ≤ lightCharge G w q δ X := by
                  by_cases hch_pos : 0 < 2 * δ - wSet w R - wSet w B_ext
                  · rw [max_eq_right (le_of_lt hch_pos)]
                    have hLR : IsLightCycle G w q δ R :=
                      ⟨hRcyc.2, fun x hx => hdeg x (hRX hx), hch_pos⟩
                    have hR_not_in : R ∉ (seedBall G B_ext (j - 2)).powerset.filter
                        (fun T => IsLightCycle G w q δ T) := by
                      intro hmem
                      have hsub : R ⊆ seedBall G B_ext (j - 2) :=
                        Finset.mem_powerset.1 (Finset.mem_filter.1 hmem).1
                      rcases hR_ne with ⟨x, hxR⟩
                      exact Finset.disjoint_left.1 (hJB_disj (j - 2) (by omega)) hxR (hsub hxR)
                    have hins_sub :
                        insert R ((seedBall G B_ext (j - 2)).powerset.filter
                          (fun T => IsLightCycle G w q δ T)) ⊆
                          X.powerset.filter (fun T => IsLightCycle G w q δ T) := by
                      intro T hT
                      rcases Finset.mem_insert.1 hT with rfl | hT'
                      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hRX, hLR⟩
                      · rcases Finset.mem_filter.1 hT' with ⟨hsub, hL⟩
                        exact Finset.mem_filter.2
                          ⟨Finset.mem_powerset.2 (Subset.trans (Finset.mem_powerset.1 hsub) hJB_prev_sub_X), hL⟩
                    unfold lightCharge
                    have hle := Finset.sum_le_sum_of_subset_of_nonneg hins_sub
                      fun _ hT _ => le_of_lt (Finset.mem_filter.1 hT).2.2.2
                    rw [Finset.sum_insert hR_not_in] at hle
                    exact hle
                  · push Not at hch_pos
                    rw [max_eq_left hch_pos, zero_add]
                    exact lightCharge_mono G w q δ hJB_prev_sub_X
                -- Scalar identity: `w(R) + min δ (w(B_ext)) + (2δ - w(R) - w(B_ext))_+ ≥ 2δ`.
                have hwR_ge_δ : δ ≤ wSet w R := by
                  have h1 : (R.card : ℝ) ≤ wSet w R := card_le_wSet_of_one_le fun v _ => hw v
                  rw [hRcyc.1] at h1
                  linarith
                have h2δ : 2 * δ ≤ wSet w R + sB + max 0 (2 * δ - wSet w R - wSet w B_ext) := by
                  dsimp only [sB]
                  by_cases hδB : δ ≤ wSet w B_ext
                  · rw [min_eq_left hδB]
                    linarith [le_max_left (0 : ℝ) (2 * δ - wSet w R - wSet w B_ext)]
                  · push Not at hδB
                    rw [min_eq_right (le_of_lt hδB)]
                    linarith [le_max_right (0 : ℝ) (2 * δ - wSet w R - wSet w B_ext)]
                have hj_cast : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
                  have : j - 1 = (j - 2) + 1 := by omega
                  exact_mod_cast this
                have hmin : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ δ := le_trans (min_le_left _ _) hs_δ
                rw [hj_cast, add_mul, one_mul] at hfailG
                linarith
        -- Step 7: Backward ball `B_γ` (`γ = q - j + 1`) from anchor `c`.
        rcases hanchor with ⟨c, hcR, ⟨u₀, hu₀W1, hu₀R⟩, hbranch⟩
        have hcX : c ∈ X := hRX hcR
        let γ : ℕ := q - j + 1
        have hγ1 : 1 ≤ γ := by omega
        let B : ℕ → Finset V := backBall G X c
        let W : ℕ → Finset V := backLayer G X c
        have hBγ_sub_Y : B γ ⊆ Y := Subset.trans (backBall_subset G X c γ) hXY
        have hH_sub_Y : puncturedOutBall G c (j - 1) ⊆ Y := by
          rw [← hY_eq, ← seedBall_outN_eq_puncturedOutBall hQ c (by omega)]
          simpa [show j - 1 + 1 = j by omega] using seedBall_outN_pt_subset G hcR (j - 1)
        have hdisj_BH : Disjoint (B γ) (puncturedOutBall G c (j - 1)) :=
          disjoint_backBall_puncturedOutBall hQ (by omega)
        have hBH_sum : wSet w (B γ) + wSet w (puncturedOutBall G c (j - 1)) ≤ wSet w Y := by
          have h1 := wSet_mono_dp (Finset.union_subset hBγ_sub_Y hH_sub_Y)
            (fun v _ => le_trans zero_le_one (hw v))
          unfold wSet at h1 ⊢
          rw [Finset.sum_union hdisj_BH] at h1
          exact h1
        have hBγ_lt : wSet w (B γ) < min s (2 * (γ : ℝ)) := by
          have hball := hroot_ball c hcR
          linarith
        have hBγ_lt_δ : wSet w (B γ) < δ :=
          lt_of_lt_of_le (lt_of_lt_of_le hBγ_lt (min_le_left _ _)) hs_δ
        have hBγ_lt_2γ : wSet w (B γ) < 2 * (γ : ℝ) :=
          lt_of_lt_of_le hBγ_lt (min_le_right _ _)
        -- Strict inequality `w(B_γ) < δ ≤ q + 1` yields `|B_γ| ≤ q`.
        have hBγ_card_le_q : (B γ).card ≤ q := by
          have h1 : ((B γ).card : ℝ) ≤ wSet w (B γ) := card_le_wSet_of_one_le fun v _ => hw v
          have h2 : ((B γ).card : ℝ) < ((q + 1 : ℕ) : ℝ) :=
            lt_of_le_of_lt h1 (lt_of_lt_of_le hBγ_lt_δ hδ_le)
          have h3 : (B γ).card < q + 1 := by exact_mod_cast h2
          omega
        -- Step 8: Every `W h` for `3 ≤ h ≤ γ` has cardinality at least `2` (and `h = 2` in acyclic branch).
        have hWh_ge2_of_ge3 : ∀ h : ℕ, 3 ≤ h → h ≤ γ → 2 ≤ (W h).card := by
          intro h hh3 hhγ
          obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
          have hh'2 : 2 ≤ h' := by omega
          have hBh1_card : (B h').card ≤ q :=
            le_trans (Finset.card_le_card (backBall_mono G X c (by omega))) hBγ_card_le_q
          have hWh_ne : (W (h' + 1)).Nonempty := backLayer_succ_nonempty hQ hcX hpred hBh1_card
          by_contra hlt2
          change ¬ 2 ≤ (W (h' + 1)).card at hlt2
          have hWh1 : (W (h' + 1)).card = 1 := by
            have := Finset.card_pos.2 hWh_ne; omega
          rcases Finset.card_eq_one.1 hWh1 with ⟨p, hWh_eq⟩
          have hpW : p ∈ W (h' + 1) := hWh_eq ▸ Finset.mem_singleton_self p
          have hpX : p ∈ X := backBall_subset G X c (h' + 1) (Finset.mem_sdiff.1 hpW).1
          have hBh1_ne : (B h').Nonempty := ⟨c, mem_backBall_of_mem_X hcX h'⟩
          rcases exists_source_of_card_le_q hQ hBh1_ne hBh1_card with ⟨y, hyB, hy_src⟩
          have hyX : y ∈ X := backBall_subset G X c h' hyB
          have hy_uniq : ∀ a ∈ X, G.adj a y → a = p := by
            intro a haX hay
            have ha_notB : a ∉ B h' := fun haB => hy_src a haB hay
            have haW : a ∈ W (h' + 1) :=
              Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj haX hyB hay, ha_notB⟩
            rw [hWh_eq] at haW
            exact Finset.mem_singleton.1 haW
          rcases hpred y hyX with ⟨a₀, ha₀X, ha₀y⟩
          have hpy : G.adj p y := hy_uniq a₀ ha₀X ha₀y ▸ ha₀y
          have hwy : w y < δ := by
            have hyγ : y ∈ B γ := backBall_mono G X c (by omega) hyB
            have hle : w y ≤ wSet w (B γ) :=
              Finset.single_le_sum (fun v _ => le_trans zero_le_one (hw v)) hyγ
            linarith
          have hyR : y ∈ R := by
            by_contra hy_notR
            exact hno_uniq y hyX hy_notR hwy p hpX hy_uniq
          have hdeg_y : δ ≤ wSet w (G.outN {y}) := hdeg y hyX
          have hBh1_lt_δ : wSet w (B h') < δ :=
            lt_of_le_of_lt (wSet_mono_dp (backBall_mono G X c (by omega))
              (fun v _ => le_trans zero_le_one (hw v))) hBγ_lt_δ
          have hex_z : ∃ z ∈ G.outN {y}, z ∉ B h' := by
            by_contra hall
            push Not at hall
            have hle := wSet_mono_dp (S := G.outN {y}) (T := B h')
              hall (fun v _ => le_trans zero_le_one (hw v))
            linarith
          rcases hex_z with ⟨z, hzOy, hz_notB⟩
          have hyz : G.adj y z := by
            rcases G.mem_outN.1 hzOy with ⟨v, hv, hvz⟩
            rw [Finset.mem_singleton] at hv
            exact hv ▸ hvz
          have hz2 : z ∈ seedBall G R 2 := by
            rw [seedBall_succ_succ, seedBall_one]
            exact Finset.mem_union_right _ (G.mem_outN.2 ⟨y, hyR, hyz⟩)
          have hzY : z ∈ Y := hY_eq ▸ seedBall_mono_radius G R hj2 hz2
          have huB1 : u₀ ∈ B 1 := (Finset.mem_sdiff.1 hu₀W1).1
          have huB : u₀ ∈ B h' := backBall_mono G X c (by omega) huB1
          have huX : u₀ ∈ X := backBall_subset G X c 1 huB1
          have huz : u₀ ≠ z := fun heq => hz_notB (heq ▸ huB)
          have hu_in : ∀ a : V, G.adj a u₀ → a ∈ B h' := fun a hau =>
            backBall_mono G X c (by omega) (mem_backBall_succ_of_adj (hno_out a u₀ hau) huB1 hau)
          have hzu : ¬ G.adj z u₀ := fun h => hz_notB (hu_in z h)
          have hB_entry : ∀ a b : V, a ∉ B h' → b ∈ B h' → G.adj a b → a = p := by
            intro a b ha_notB hbB hab
            have haW : a ∈ W (h' + 1) :=
              Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj (hno_out a b hab) hbB hab, ha_notB⟩
            rw [hWh_eq] at haW
            exact Finset.mem_singleton.1 haW
          have hpz2 : ReachIn G 2 p z := ⟨y, hpy, ⟨z, hyz, rfl⟩⟩
          let G' := transferGraph G u₀ z
          let w' := transferWeight w u₀ z
          have hQ' : QFree G' q :=
            qFree_transfer_of_single_entry hQ hz_notB hu_in hB_entry hpz2
          have hw' : ∀ v, (1 : ℝ) ≤ w' v := one_le_transferWeight hw u₀ z
          have hs_R' : s ≤ wSet w' R := by
            refine le_trans hs_R (Finset.sum_le_sum fun x hxR => ?_)
            exact transferWeight_ge_of_ne (fun v => le_trans zero_le_one (hw v))
              (fun heq => hu₀R (heq ▸ hxR))
          have hX'_sub : seedBall G' R (j - 1) ⊆ X.erase u₀ := by
            intro x hx
            have hxX : x ∈ X := hX_eq ▸ seedBall_transfer_subset G hz2 (j - 1) hx
            have hxu : x ≠ u₀ := fun heq => notMem_seedBall_transfer G hu₀R (j - 1) (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxu, hxX⟩
          have hY'_sub : seedBall G' R j ⊆ Y.erase u₀ := by
            intro x hx
            have hxY : x ∈ Y := hY_eq ▸ seedBall_transfer_subset G hz2 j hx
            have hxu : x ≠ u₀ := fun heq => notMem_seedBall_transfer G hu₀R j (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxu, hxY⟩
          have hdeg' : ∀ x ∈ seedBall G' R (j - 1), δ ≤ wOutDeg G' w' x := by
            intro x hx
            have hx_er := hX'_sub hx
            exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
              (wOutDeg_le_transfer G (fun v => le_trans zero_le_one (hw v))
                huz hzu (Finset.mem_erase.1 hx_er).1)
          have hcard_lt : (seedBall G' R (j - 1)).card < m := by
            rw [← hXcard_eq]
            exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem huX)
          have hIH := ih_m _ hcard_lt G' hQ' w' hw' R s hs_pos hs_δ hs_R' hdeg' rfl
          have hY'_le : wSet w' (seedBall G' R j) ≤ wSet w Y := by
            calc
              wSet w' (seedBall G' R j) ≤ wSet w' (Y.erase u₀) :=
                wSet_mono_dp hY'_sub fun v _ => le_trans zero_le_one (hw' v)
              _ = wSet w Y := wSet_transfer_erase_eq w (hXY huX) hzY huz
          have hN'_le : lightCharge G' w' q δ (seedBall G' R (j - 1)) ≤ lightCharge G w q δ X := by
            calc
              lightCharge G' w' q δ (seedBall G' R (j - 1))
                  ≤ lightCharge G' w' q δ (X.erase u₀) := lightCharge_mono G' w' q δ hX'_sub
              _ ≤ lightCharge G w q δ (X.erase u₀) :=
                  lightCharge_transfer_le (by omega) hQ' hw hδ_le huz hzu
                    (Finset.notMem_erase u₀ X) (fun x hx => hdeg x (Finset.mem_erase.1 hx).2)
              _ ≤ lightCharge G w q δ X := lightCharge_mono G w q δ (Finset.erase_subset u₀ X)
          linarith
        -- Step 9: Cardinality count `|B_γ| ≥ 2γ` in both branches.
        have hBγ_card_ge : 2 * γ ≤ (B γ).card := by
          rcases hbranch with hW1_disj | hW1_ge2
          · -- Acyclic branch: `|W 2| ≥ 2` as well.
            have hW2_ge2 : 2 ≤ γ → 2 ≤ (W 2).card := by
              intro hγ2
              have hB1_card : (B 1).card ≤ q :=
                le_trans (Finset.card_le_card (backBall_mono G X c (by omega))) hBγ_card_le_q
              have hW2_ne : (W 2).Nonempty := backLayer_succ_nonempty hQ hcX hpred hB1_card
              by_contra hlt2
              have hW2_1 : (W 2).card = 1 := by
                have := Finset.card_pos.2 hW2_ne; omega
              rcases Finset.card_eq_one.1 hW2_1 with ⟨p, hW2_eq⟩
              have hpW : p ∈ W 2 := hW2_eq ▸ Finset.mem_singleton_self p
              have hpX : p ∈ X := backBall_subset G X c 2 (Finset.mem_sdiff.1 hpW).1
              have hp_notB1 : p ∉ B 1 := (Finset.mem_sdiff.1 hpW).2
              have hB1_ne : (B 1).Nonempty := ⟨c, mem_backBall_of_mem_X hcX 1⟩
              rcases exists_source_of_card_le_q hQ hB1_ne hB1_card with ⟨y, hyB1, hy_src⟩
              have hyX : y ∈ X := backBall_subset G X c 1 hyB1
              have hy_uniq : ∀ a ∈ X, G.adj a y → a = p := by
                intro a haX hay
                have haW : a ∈ W 2 := Finset.mem_sdiff.2
                  ⟨mem_backBall_succ_of_adj haX hyB1 hay, fun haB1 => hy_src a haB1 hay⟩
                rw [hW2_eq] at haW
                exact Finset.mem_singleton.1 haW
              rcases hpred y hyX with ⟨a₀, ha₀X, ha₀y⟩
              have hpy : G.adj p y := hy_uniq a₀ ha₀X ha₀y ▸ ha₀y
              have hwy : w y < δ := by
                have hyγ : y ∈ B γ := backBall_mono G X c (by omega) hyB1
                have hle : w y ≤ wSet w (B γ) :=
                  Finset.single_le_sum (fun v _ => le_trans zero_le_one (hw v)) hyγ
                linarith
              have hyR : y ∈ R := by
                by_contra hy_notR
                exact hno_uniq y hyX hy_notR hwy p hpX hy_uniq
              have hy_notB0 : y ∉ B 0 := fun hy0 => hp_notB1 (mem_backBall_succ_of_adj hpX hy0 hpy)
              exact hW1_disj y (Finset.mem_sdiff.2 ⟨hyB1, hy_notB0⟩) hyR
            have hcard_ind : ∀ k : ℕ, 1 ≤ k → k ≤ γ → 2 * k ≤ (B k).card := by
              intro k
              induction k with
              | zero => omega
              | succ k' ih_k =>
                intro _ hkγ
                cases k' with
                | zero =>
                  have hB0 : (B 0).card = 1 := by simp [B, backBall, hcX]
                  have hW1 : 1 ≤ (W 1).card := Finset.card_pos.2 ⟨u₀, hu₀W1⟩
                  have h1 : (B 1).card = (B 0).card + (W 1).card := card_backBall_succ G X c 0
                  change 2 * 1 ≤ (B 1).card
                  omega
                | succ k'' =>
                  have hprev := ih_k (by omega) (by omega)
                  have hW : 2 ≤ (W (k'' + 2)).card := by
                    cases k'' with
                    | zero => exact hW2_ge2 (by omega)
                    | succ k''' => exact hWh_ge2_of_ge3 (k''' + 3) (by omega) hkγ
                  have h1 : (B (k'' + 2)).card = (B (k'' + 1)).card + (W (k'' + 2)).card :=
                    card_backBall_succ G X c (k'' + 1)
                  change 2 * (k'' + 2) ≤ (B (k'' + 2)).card
                  omega
            exact hcard_ind γ hγ1 le_rfl
          · -- Cyclic branch: `|W 0| = 1`, `|W 1| ≥ 2`, `|W 2| ≥ 1`, `|W h| ≥ 2` for `h ≥ 3`.
            change 2 ≤ (W 1).card at hW1_ge2
            by_cases hγ1_eq : γ = 1
            · rw [hγ1_eq]
              have hB0 : (B 0).card = 1 := by simp [B, backBall, hcX]
              have h1 : (B 1).card = (B 0).card + (W 1).card := card_backBall_succ G X c 0
              omega
            · have hγ2 : 2 ≤ γ := by omega
              have hcard_ind : ∀ k : ℕ, 2 ≤ k → k ≤ γ → 2 * k ≤ (B k).card := by
                intro k
                induction k with
                | zero => omega
                | succ k' ih_k =>
                  intro hk2 hkγ
                  cases k' with
                  | zero => omega
                  | succ k'' =>
                    cases k'' with
                    | zero =>
                      have hB0 : (B 0).card = 1 := by simp [B, backBall, hcX]
                      have h1 : (B 1).card = (B 0).card + (W 1).card := card_backBall_succ G X c 0
                      have hB1_card : (B 1).card ≤ q :=
                        le_trans (Finset.card_le_card (backBall_mono G X c (by omega))) hBγ_card_le_q
                      have hW2 : 1 ≤ (W 2).card :=
                        Finset.card_pos.2 (backLayer_succ_nonempty hQ hcX hpred hB1_card)
                      have h2 : (B 2).card = (B 1).card + (W 2).card := card_backBall_succ G X c 1
                      change 2 * 2 ≤ (B 2).card
                      omega
                    | succ k''' =>
                      have hprev : 2 * (k''' + 2) ≤ (B (k''' + 2)).card := ih_k (by omega) (by omega)
                      have hW := hWh_ge2_of_ge3 (k''' + 3) (by omega) hkγ
                      have h1 : (B (k''' + 3)).card = (B (k''' + 2)).card + (W (k''' + 3)).card :=
                        card_backBall_succ G X c (k''' + 2)
                      change 2 * (k''' + 3) ≤ (B (k''' + 3)).card
                      omega
              exact hcard_ind γ hγ2 le_rfl
        have hBγ_w_ge : 2 * (γ : ℝ) ≤ wSet w (B γ) := by
          have h1 : ((B γ).card : ℝ) ≤ wSet w (B γ) := card_le_wSet_of_one_le fun v _ => hw v
          have h2 : 2 * (γ : ℝ) ≤ ((B γ).card : ℝ) := by exact_mod_cast hBγ_card_ge
          linarith
        linarith

theorem realWeighted_subdiagonal_lightFree_ball_growth_allQ (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v)
    (hno : ∀ T : Finset V, ¬ IsLightCycle G w q δ T) :
    ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ q → δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j) := by
  intro o j hj1 hjq h2j
  by_cases hq1 : q = 1
  · subst hq1
    have hj_eq : j = 1 := by omega
    subst hj_eq
    simpa [puncturedOutBall_one, wOutDeg] using hdeg o
  · have hq2 : 2 ≤ q := by omega
    have h2 : j = 1 ∨ δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ) := by
      right
      have hle : ((q - j + 1 : ℕ) : ℝ) ≤ ((q - j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have hloc := realWeighted_local_seedBall_subdiagonal_allQ hq2 hδ_pos hδ_le j hj1 hjq h2
      G hQ w hw (G.outN {o}) δ hδ_pos le_rfl (hdeg o) (fun u _ => hdeg u)
    rw [seedBall_outN_eq_puncturedOutBall hQ o hjq, min_eq_left h2j,
      lightCharge_eq_zero_of_no_lightCycle G w q δ hno] at hloc
    have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
      have : j = (j - 1) + 1 := by omega
      exact_mod_cast this
    rw [hj_cast, add_mul, one_mul]
    linarith

theorem realWeighted_subdiagonal_lightFree_order_secondMoment_allQ [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v)
    (hno : ∀ T : Finset V, ¬ IsLightCycle G w q δ T) :
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  have hW_pos : 0 < totalWeight w := by
    have hcard : (Fintype.card V : ℝ) ≤ totalWeight w := by
      simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
    have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  refine realWeighted_order_secondMoment_of_halfRadius G hq hQ
    (fun v => le_trans zero_le_one (hw v)) hW_pos fun o j hj1 hjl => ?_
  have hjq : j ≤ q := by omega
  have h2j : δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) := by
    have hnat : q + 1 ≤ 2 * (q - j + 1) := by omega
    have hcast : ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q - j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  exact realWeighted_subdiagonal_lightFree_ball_growth_allQ G hq hQ hw hδ_pos hδ_le hdeg hno
    o j hj1 hjq h2j

private lemma lightCycle_scalar_surplus {q K : ℕ} {δ t v lam : ℝ}
    (hq : 3 ≤ q) (hK1 : 1 ≤ K) (hKq : K ≤ q)
    (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (ht_ge : ((q + 1 : ℕ) : ℝ) ≤ t)
    (hv_le : ((q + 1 : ℕ) : ℝ) * v ≤ t)
    (hlam_eq : lam = δ - t + v)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    lam * (((q : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3) ≤ t * ((q : ℝ) - 2 * v) := by
  let D : ℝ := ((q + 1 : ℕ) : ℝ)
  let a : ℝ := t - D
  let e : ℝ := D - δ
  have hD_eq : D = (q : ℝ) + 1 := by dsimp only [D]; push_cast; ring
  have hD_pos : 0 < D := by
    have : (1 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast (by omega : 1 ≤ q + 1)
    linarith
  have ha_nn : 0 ≤ a := by dsimp only [a, D]; linarith
  have he_nn : 0 ≤ e := by dsimp only [e, D]; linarith
  have hK_le_q : (K : ℝ) ≤ (q : ℝ) := by exact_mod_cast hKq
  have hK_ge_1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hv_bound : v ≤ 1 + a / D := by
    rw [show 1 + a / D = t / D by dsimp only [a]; field_simp; ring]
    exact (le_div_iff₀ hD_pos).2 (by dsimp only [D]; linarith)
  have hlam_bound : lam ≤ 1 - e - (q : ℝ) * a / D := by
    have h1 : lam = v - a - e := by dsimp only [a, e]; linarith
    have h2 : 1 + a / D - a - e = 1 - e - (q : ℝ) * a / D := by
      field_simp; rw [hD_eq]; ring
    linarith
  have hqa_lt_D : (q : ℝ) * a < D := by
    have h1 : (q : ℝ) * a / D < 1 := by linarith
    exact (div_lt_one hD_pos).1 h1
  have ht_pos : 0 < t := by linarith
  -- Lower bound on surplus `t * (q - 2 * v)`.
  have hsurplus : D * ((q : ℝ) - 2) + a * ((q : ℝ) - 4) - 2 * a ^ 2 / D ≤
      t * ((q : ℝ) - 2 * v) := by
    have h1 : t * ((q : ℝ) - 2 * (1 + a / D)) ≤ t * ((q : ℝ) - 2 * v) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
    have h2 : t * ((q : ℝ) - 2 * (1 + a / D)) =
        D * ((q : ℝ) - 2) + a * ((q : ℝ) - 4) - 2 * a ^ 2 / D := by
      have ht_eq : t = D + a := by dsimp only [a]; ring
      rw [ht_eq]; field_simp; ring
    linarith
  by_cases hq3 : q = 3
  · subst hq3
    have hD4 : D = 4 := by dsimp only [D]; norm_num
    have hfac_le : ((3 : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3 ≤ 4 + e := by
      dsimp only [e] at *; linarith
    have hlhs : lam * (((3 : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3) ≤
        (1 - e - 3 * a / 4) * (4 + e) := by
      have h1 : lam * (((3 : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3) ≤ lam * (4 + e) :=
        mul_le_mul_of_nonneg_left hfac_le (le_of_lt hlam_pos)
      have h2 : lam * (4 + e) ≤ (1 - e - 3 * a / 4) * (4 + e) :=
        mul_le_mul_of_nonneg_right (by simpa [hD4] using hlam_bound) (by linarith)
      linarith
    have h1 : (1 - e - 3 * a / 4) * (4 + e) ≤ 4 - 3 * a := by nlinarith
    have h2 : 4 - 3 * a ≤ D * ((3 : ℝ) - 2) + a * ((3 : ℝ) - 4) - 2 * a ^ 2 / D := by
      have h3a : (3 : ℝ) * a < 4 := by
        have h' := hqa_lt_D
        rw [hD4] at h'
        simpa using h'
      rw [hD4]
      nlinarith
    push_cast at hsurplus ⊢
    linarith
  · have hq4 : 4 ≤ q := by omega
    have hq4_r : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hfac_le : ((q : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3 ≤ ((q : ℝ) - 4) * D + (q : ℝ) + 5 := by
      have hδD : ((q : ℝ) - 4) * δ ≤ ((q : ℝ) - 4) * D :=
        mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) (by linarith)
      linarith
    have hrhs_nn : 0 ≤ ((q : ℝ) - 4) * D + (q : ℝ) + 5 := by nlinarith
    have hlhs : lam * (((q : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3) ≤
        ((q : ℝ) - 4) * D + (q : ℝ) + 5 := by
      have h1 : lam * (((q : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3) ≤
          lam * (((q : ℝ) - 4) * D + (q : ℝ) + 5) :=
        mul_le_mul_of_nonneg_left hfac_le (le_of_lt hlam_pos)
      have h2 : lam * (((q : ℝ) - 4) * D + (q : ℝ) + 5) ≤
          1 * (((q : ℝ) - 4) * D + (q : ℝ) + 5) :=
        mul_le_mul_of_nonneg_right hlam_le hrhs_nn
      linarith
    have ha2_bound : 2 * a ^ 2 / D ≤ 2 * D / (q : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hD_pos (sq_pos_of_pos hq_pos)]
      have hqa_nn : 0 ≤ (q : ℝ) * a := mul_nonneg (le_of_lt hq_pos) ha_nn
      have h1 : ((q : ℝ) * a) ^ 2 ≤ D ^ 2 := by nlinarith
      nlinarith
    have hgap : 2 * D / (q : ℝ) ^ 2 ≤ (q : ℝ) - 3 := by
      rw [div_le_iff₀ (sq_pos_of_pos hq_pos), hD_eq]
      nlinarith [sq_nonneg ((q : ℝ) - 4)]
    have hdiff : ((q : ℝ) - 4) * D + (q : ℝ) + 5 + ((q : ℝ) - 3) = D * ((q : ℝ) - 2) := by
      rw [hD_eq]; ring
    have ha_term : 0 ≤ a * ((q : ℝ) - 4) := mul_nonneg ha_nn (by linarith)
    linarith

theorem realWeighted_subdiagonal_order_allQ [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + 1 ≤ totalWeight w := by
  have hw0 : ∀ v, (0 : ℝ) ≤ w v := fun v => le_trans zero_le_one (hw v)
  have hW_pos : 0 < totalWeight w := by
    have hcard : (Fintype.card V : ℝ) ≤ totalWeight w := by
      simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
    have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  -- Direct cases: `q = 1`, `q = 2` (radius 1 suffices!), and `δ ≤ q` (diagonal theorem).
  by_cases hq2 : q ≤ 2
  · refine realWeighted_order_add_one_of_secondMoment hw
      (realWeighted_order_secondMoment_of_halfRadius G hq hQ hw0 hW_pos fun o j hj1 hjl => ?_)
    have hj_eq : j = 1 := by omega
    subst hj_eq
    simpa [puncturedOutBall_one, wOutDeg] using hdeg o
  · by_cases hδq : δ ≤ (q : ℝ)
    · exact realWeighted_diagonal_order_add_one_allQ G hq hQ hw hδ_pos hδq hdeg
    · have hq3 : 3 ≤ q := by omega
      have hq2_ge : 2 ≤ q := by omega
      by_contra hlt_W
      push Not at hlt_W
      let W : ℝ := totalWeight w
      let l : ℕ := (q + 1) / 2
      let i : ℕ := q / 2
      have hli_sum : l + i = q := by omega
      have hi1 : 1 ≤ i := by omega
      have hil : i ≤ l := by omega
      have hlq : l ≤ q := by omega
      let ℒ : Finset (Finset V) :=
        Finset.univ.powerset.filter (fun T => IsLightCycle G w q δ T)
      let K : ℕ := ℒ.card
      -- If `K = 0`, no light cycle exists and the light-free theorem finishes immediately.
      by_cases hK0 : K = 0
      · have hno : ∀ T : Finset V, ¬ IsLightCycle G w q δ T := fun T hL => by
          have hmem : T ∈ ℒ := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ T), hL⟩
          have hpos : 0 < K := Finset.card_pos.2 ⟨T, hmem⟩
          omega
        have hsm := realWeighted_subdiagonal_lightFree_order_secondMoment_allQ G hq hQ hw hδ_pos hδ_le hdeg hno
        have h1 := realWeighted_order_add_one_of_secondMoment hw hsm
        linarith
      · have hK1 : 1 ≤ K := by omega
        -- Step 1: `K ≤ q` by disjointness of light cycles and `w(T) ≥ q + 1`.
        have hℒ_disj : (ℒ : Set (Finset V)).PairwiseDisjoint id := by
          intro T₁ hT₁ T₂ hT₂ hne
          exact lightCycle_disjoint hq2_ge hQ hw hδ_le
            (Finset.mem_filter.1 hT₁).2 (Finset.mem_filter.1 hT₂).2 hne
        have hKq : K ≤ q := by
          have hsum_ge : ((K * (q + 1) : ℕ) : ℝ) ≤ ∑ T ∈ ℒ, wSet w T := by
            have h1 : ∑ _T ∈ ℒ, ((q + 1 : ℕ) : ℝ) ≤ ∑ T ∈ ℒ, wSet w T :=
              Finset.sum_le_sum fun T hT => isLightCycle_wSet_ge hw (Finset.mem_filter.1 hT).2
            rw [Finset.sum_const, nsmul_eq_mul] at h1
            simpa [K, Nat.cast_mul] using h1
          have hsum_le : ∑ T ∈ ℒ, wSet w T ≤ W := by
            have hbi := Finset.sum_biUnion (s := ℒ) (t := id) (f := w) hℒ_disj
            have h1 : ∑ x ∈ ℒ.biUnion id, w x ≤ ∑ x ∈ Finset.univ, w x :=
              Finset.sum_le_univ_sum_of_nonneg hw0
            simpa only [W, totalWeight, wSet, id_eq] using hbi ▸ h1
          have hqD : (q : ℝ) * δ + 1 ≤ ((q * (q + 1) + 1 : ℕ) : ℝ) := by
            have h1 : (q : ℝ) * δ ≤ (q : ℝ) * ((q + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg q)
            push_cast at h1 ⊢; linarith
          have hnat : K * (q + 1) < q * (q + 1) + 1 := by
            have hW_lt : W < (q : ℝ) * δ + 1 := hlt_W
            have : ((K * (q + 1) : ℕ) : ℝ) < ((q * (q + 1) + 1 : ℕ) : ℝ) := by linarith
            exact_mod_cast this
          have hle : K * (q + 1) ≤ q * (q + 1) := by omega
          exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos q)
        -- Step 2: Weighted reachability sum ceiling (3).
        have hreach_upper :
            ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (puncturedOutBall G x i)) +
              W ≤ W * W := by
          have hpt : ∀ x : V,
              wSet w (puncturedOutBall G x l) + wSet w (inBall G x i \ {x}) + w x ≤ W := by
            intro x
            have hdisj1 : Disjoint (puncturedOutBall G x l) (inBall G x i \ {x}) :=
              disjoint_outBall_sdiff_inBall_sdiff G hQ (by omega) x
            have hdisj2 : Disjoint (puncturedOutBall G x l ∪ (inBall G x i \ {x})) {x} := by
              rw [Finset.disjoint_singleton_right]
              simp [puncturedOutBall]
            unfold W totalWeight wSet
            have hunion : ∑ v ∈ (puncturedOutBall G x l ∪ (inBall G x i \ {x})) ∪ {x}, w v ≤
                ∑ v ∈ Finset.univ, w v := Finset.sum_le_univ_sum_of_nonneg hw0
            rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton] at hunion
            exact hunion
          have hsum_le :
              ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (inBall G x i \ {x}) + w x) ≤
                W * W := by
            calc
              ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (inBall G x i \ {x}) + w x)
                  ≤ ∑ x : V, w x * W :=
                    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw0 x)
              _ = W * W := by rw [← Finset.sum_mul]; rfl
          have hsum_eq :
              ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (inBall G x i \ {x}) + w x) =
                ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (puncturedOutBall G x i)) +
                  ∑ x : V, (w x) ^ 2 := by
            have h1 : ∀ x : V,
                w x * (wSet w (puncturedOutBall G x l) + wSet w (inBall G x i \ {x}) + w x) =
                  w x * wSet w (puncturedOutBall G x l) + w x * wSet w (inBall G x i \ {x}) + (w x) ^ 2 :=
              fun x => by ring
            have h2 : ∀ x : V,
                w x * (wSet w (puncturedOutBall G x l) + wSet w (puncturedOutBall G x i)) =
                  w x * wSet w (puncturedOutBall G x l) + w x * wSet w (puncturedOutBall G x i) :=
              fun x => by ring
            simp_rw [h1, h2, Finset.sum_add_distrib]
            have hdual := weighted_punctured_outBall_inBall_duality G w i
            change ∑ u : V, w u * wSet w (puncturedOutBall G u i) =
              ∑ v : V, w v * wSet w (inBall G v i \ {v}) at hdual
            linarith
          have hsq : W ≤ ∑ x : V, (w x) ^ 2 := by
            unfold W totalWeight wSet
            refine Finset.sum_le_sum fun x _ => ?_
            nlinarith [hw x]
          linarith
        -- Helper: `T` is disjoint from `seedBall G (outBoundary G T) r` for any `r ≤ q`.
        have hT_disj_JB : ∀ T ∈ ℒ, ∀ r : ℕ, r ≤ q →
            Disjoint T (seedBall G (outBoundary G T) r) := by
          intro T hT r hr
          cases r with
          | zero => simp [seedBall_zero]
          | succ r' =>
            rw [Finset.disjoint_left]
            intro y hyT hyJB
            rcases mem_seedBall_succ.1 hyJB with ⟨z, hzB, m, hm, hzy⟩
            have hyz : G.adj y z := by
              have hO := isLightCycle_common_exits hQ hw hδ_le (Finset.mem_filter.1 hT).2 y hyT hzB
              rcases G.mem_outN.1 hO with ⟨u, hu, huz⟩
              rw [Finset.mem_singleton] at hu
              exact hu ▸ huz
            exact hQ (m + 1) (by omega) (by omega) ⟨y, ⟨z, hyz, hzy⟩⟩
        -- Step 3: Pointwise lower bounds on `w(H_k(x))` for `1 ≤ k ≤ l`.
        have hball_ord : ∀ x : V, ∀ k : ℕ, 1 ≤ k → k ≤ l →
            (k : ℝ) * δ - lightCharge G w q δ (puncturedOutBall G x (k - 1)) ≤
              wSet w (puncturedOutBall G x k) := by
          intro x k hk1 hkl
          have hk2 : δ ≤ 2 * ((q - k + 1 : ℕ) : ℝ) := by
            have hnat : q + 1 ≤ 2 * (q - k + 1) := by omega
            have hcast : ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q - k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have h2 : k = 1 ∨ δ ≤ 2 * ((q - k + 2 : ℕ) : ℝ) := by
            right
            have hle : ((q - k + 1 : ℕ) : ℝ) ≤ ((q - k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
            linarith
          have hloc := realWeighted_local_seedBall_subdiagonal_allQ hq2_ge hδ_pos hδ_le
            k hk1 (by omega) h2 G hQ w hw (G.outN {x}) δ hδ_pos le_rfl (hdeg x) (fun u _ => hdeg u)
          rw [seedBall_outN_eq_puncturedOutBall hQ x (by omega),
            seedBall_outN_eq_puncturedOutBall hQ x (by omega), min_eq_left hk2] at hloc
          have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
            have : k = (k - 1) + 1 := by omega
            exact_mod_cast this
          rw [hk_cast, add_mul, one_mul]
          linarith
        have hball_cyc : ∀ T ∈ ℒ, ∀ x ∈ T, ∀ k : ℕ, 1 ≤ k → k ≤ l →
            (k : ℝ) * δ - lightCharge G w q δ (puncturedOutBall G x (k - 1)) +
              ((k : ℝ) - (δ - wSet w (outBoundary G T))) ≤
              wSet w (puncturedOutBall G x k) := by
          intro T hT x hxT k hk1 hkl
          have hL : IsLightCycle G w q δ T := (Finset.mem_filter.1 hT).2
          rcases hL.1 with ⟨_, hcardT, f, hinj, hmem, hadj⟩
          rcases isDirCycleSet_surj hcardT hinj hmem hxT with ⟨idx, rfl⟩
          let B_T := outBoundary G T
          let S_int : Finset V := (Finset.Icc 1 k).image
            (fun r => f ⟨(idx.1 + r) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩)
          have hSint_sub_T : S_int ⊆ T := by
            intro y hy
            rcases Finset.mem_image.1 hy with ⟨r, _, rfl⟩
            exact hmem _
          have hSint_sub_H : S_int ⊆ puncturedOutBall G (f idx) k := by
            intro y hy
            rcases Finset.mem_image.1 hy with ⟨r, hr, rfl⟩
            rcases Finset.mem_Icc.1 hr with ⟨hr1, hrk⟩
            have hwalk := isDirCycleSet_walk_along (Nat.succ_pos q) hadj r idx
            refine mem_puncturedOutBall.2 ⟨(mem_outBall G).2 ((dirDist_le_coe_iff G).2 ⟨r, hrk, hwalk⟩), ?_⟩
            intro heq
            have hmod : (idx.1 + r) % (q + 1) = idx.1 := congrArg Fin.val (hinj heq)
            have hne_mod : (idx.1 + r) % (q + 1) ≠ idx.1 := by
              have h1 : idx.1 < q + 1 := idx.2
              have h2 : r < q + 1 := by omega
              by_cases hlt : idx.1 + r < q + 1
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · have hsub : idx.1 + r - (q + 1) < q + 1 := by omega
                rw [show idx.1 + r = (idx.1 + r - (q + 1)) + (q + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
                omega
            exact hne_mod hmod
          have hSint_card : S_int.card = k := by
            rw [Finset.card_image_of_injOn]
            · simp
            · intro r₁ hr₁ r₂ hr₂ heq
              rcases Finset.mem_Icc.1 hr₁ with ⟨h1a, h1b⟩
              rcases Finset.mem_Icc.1 hr₂ with ⟨h2a, h2b⟩
              have hmod : (idx.1 + r₁) % (q + 1) = (idx.1 + r₂) % (q + 1) :=
                congrArg Fin.val (hinj heq)
              exact nat_add_mod_left_inj (by omega : r₁ < q + 1) (by omega : r₂ < q + 1) hmod
          have hSint_w : (k : ℝ) ≤ wSet w S_int := by
            have h1 := card_le_wSet_of_one_le (w := w) (S := S_int) (fun v _ => hw v)
            rwa [hSint_card] at h1
          have hJB_sub_H : ∀ r : ℕ, r ≤ q → seedBall G B_T r ⊆ puncturedOutBall G (f idx) r := by
            intro r hr
            rw [← seedBall_outN_eq_puncturedOutBall hQ (f idx) hr]
            exact seedBall_mono_seed G (isLightCycle_common_exits hQ hw hδ_le hL (f idx) hxT) r
          have hdisj : Disjoint S_int (seedBall G B_T k) :=
            Disjoint.mono_left hSint_sub_T (hT_disj_JB T hT k (by omega))
          have hH_split : wSet w S_int + wSet w (seedBall G B_T k) ≤ wSet w (puncturedOutBall G (f idx) k) := by
            have h1 := wSet_mono_dp
              (Finset.union_subset hSint_sub_H (hJB_sub_H k (by omega))) (fun v _ => hw0 v)
            unfold wSet at h1 ⊢
            rw [Finset.sum_union hdisj] at h1
            exact h1
          have hb_pos : 0 < wSet w B_T := isLightCycle_boundary_pos hq hQ hw hδ_pos hL
          have hb_le_δ : wSet w B_T ≤ δ := le_of_lt (isLightCycle_boundary_lt_delta hw hδ_le hL)
          have hk2 : wSet w B_T ≤ 2 * ((q - k + 1 : ℕ) : ℝ) := by
            have hnat : q + 1 ≤ 2 * (q - k + 1) := by omega
            have hcast : ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q - k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have h2 : k = 1 ∨ δ ≤ 2 * ((q - k + 2 : ℕ) : ℝ) := by
            right
            have hnat : q + 1 ≤ 2 * (q - k + 2) := by omega
            have hcast : ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q - k + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have hloc := realWeighted_local_seedBall_subdiagonal_allQ hq2_ge hδ_pos hδ_le
            k hk1 (by omega) h2 G hQ w hw B_T (wSet w B_T) hb_pos hb_le_δ le_rfl (fun u _ => hdeg u)
          rw [min_eq_left hk2] at hloc
          have hN_le : lightCharge G w q δ (seedBall G B_T (k - 1)) ≤
              lightCharge G w q δ (puncturedOutBall G (f idx) (k - 1)) :=
            lightCharge_mono G w q δ (hJB_sub_H (k - 1) (by omega))
          have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
            have : k = (k - 1) + 1 := by omega
            exact_mod_cast this
          rw [hk_cast, add_mul, one_mul]
          linarith
        -- Sum pointwise lower bounds over all `x : V`.
        have hpt_sum : ∀ x : V,
            (q : ℝ) * δ - lightCharge G w q δ (puncturedOutBall G x (l - 1)) -
              lightCharge G w q δ (puncturedOutBall G x (i - 1)) +
              (∑ T ∈ ℒ, if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) ≤
              wSet w (puncturedOutBall G x l) + wSet w (puncturedOutBall G x i) := by
          intro x
          have hq_cast : (q : ℝ) = (l : ℝ) + (i : ℝ) := by exact_mod_cast hli_sum.symm
          by_cases hex : ∃ T ∈ ℒ, x ∈ T
          · rcases hex with ⟨T₀, hT₀, hxT₀⟩
            have hsum_single :
                (∑ T ∈ ℒ, if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) =
                  (q : ℝ) - 2 * (δ - wSet w (outBoundary G T₀)) := by
              rw [Finset.sum_eq_single T₀]
              · simp [hxT₀]
              · intro T hT hne
                have hnotx : x ∉ T := fun hxT =>
                  Finset.disjoint_left.1 (hℒ_disj hT hT₀ hne) hxT hxT₀
                simp [hnotx]
              · intro hnot; exact absurd hT₀ hnot
            rw [hsum_single, hq_cast, add_mul]
            have h1 := hball_cyc T₀ hT₀ x hxT₀ l (by omega) le_rfl
            have h2 := hball_cyc T₀ hT₀ x hxT₀ i hi1 hil
            linarith
          · push Not at hex
            have hsum0 :
                (∑ T ∈ ℒ, if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) = 0 :=
              Finset.sum_eq_zero fun T hT => by simp [hex T hT]
            rw [hsum0, hq_cast]; simp only [add_mul]; ring_nf
            have h1 := hball_ord x l (by omega) le_rfl
            have h2 := hball_ord x i hi1 hil
            linarith
        have hglobal_lower :
            (q : ℝ) * δ * W +
              (∑ T ∈ ℒ, wSet w T * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T)))) -
              (∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (l - 1)) +
               ∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (i - 1))) ≤
              ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (puncturedOutBall G x i)) := by
          have h1 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset V)) =>
            mul_le_mul_of_nonneg_left (hpt_sum x) (hw0 x)
          have hL_eq :
              ∑ x : V, w x * ((q : ℝ) * δ - lightCharge G w q δ (puncturedOutBall G x (l - 1)) -
                lightCharge G w q δ (puncturedOutBall G x (i - 1)) +
                ∑ T ∈ ℒ, if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) =
              (q : ℝ) * δ * W +
                (∑ T ∈ ℒ, wSet w T * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T)))) -
                (∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (l - 1)) +
                 ∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (i - 1))) := by
            have hdist : ∀ x : V,
                w x * ((q : ℝ) * δ - lightCharge G w q δ (puncturedOutBall G x (l - 1)) -
                  lightCharge G w q δ (puncturedOutBall G x (i - 1)) +
                  ∑ T ∈ ℒ, if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) =
                w x * ((q : ℝ) * δ) +
                (∑ T ∈ ℒ, w x * (if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0)) -
                w x * lightCharge G w q δ (puncturedOutBall G x (l - 1)) -
                w x * lightCharge G w q δ (puncturedOutBall G x (i - 1)) := by
              intro x; rw [← Finset.mul_sum]; ring
            simp_rw [hdist, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hA : ∑ x : V, w x * ((q : ℝ) * δ) = (q : ℝ) * δ * W := by
              rw [← Finset.sum_mul, mul_comm]; rfl
            have hB :
                ∑ x : V, ∑ T ∈ ℒ, w x * (if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) =
                  ∑ T ∈ ℒ, wSet w T * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun T _ => ?_
              have hptT : ∀ x : V,
                  w x * (if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) =
                    if x ∈ T then w x * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T))) else 0 := by
                intro x; split_ifs <;> ring
              have hfiltT : (Finset.univ : Finset V).filter (fun x => x ∈ T) = T := by
                ext x; simp
              simp_rw [hptT, ← Finset.sum_filter, hfiltT, ← Finset.sum_mul]
              rfl
            rw [hA, hB]; ring
          linarith
        -- Step 4: Upper bound on charged-root sums via `Finset.sum_comm`.
        have hcharge_swap : ∀ r : ℕ,
            ∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x r) =
              ∑ T ∈ ℒ, cycleCharge G w δ T *
                wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x r) := by
          intro r
          have hexp : ∀ x : V,
              lightCharge G w q δ (puncturedOutBall G x r) =
                ∑ T ∈ ℒ, if T ⊆ puncturedOutBall G x r then cycleCharge G w δ T else 0 := by
            intro x
            unfold lightCharge
            rw [← Finset.sum_filter]
            congr 1
            ext T
            simp only [ℒ, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
            tauto
          simp_rw [hexp, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          have hptT : ∀ x : V,
              w x * (if T ⊆ puncturedOutBall G x r then cycleCharge G w δ T else 0) =
                if T ⊆ puncturedOutBall G x r then cycleCharge G w δ T * w x else 0 := by
            intro x; split_ifs <;> ring
          simp_rw [hptT, ← Finset.sum_filter, ← Finset.mul_sum]
          rfl
        have hC_bound : ∀ T ∈ ℒ, ∀ k : ℕ, i ≤ k → k ≤ l →
            wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (k - 1)) ≤
              W - wSet w T - ((q - k + 1 : ℕ) : ℝ) * δ + (δ - wSet w (outBoundary G T)) +
                max 0 (wSet w (outBoundary G T) - 2 * (k : ℝ)) +
                lightCharge G w q δ (seedBall G (outBoundary G T) (q - k)) := by
          intro T hT k hik hkl
          have hk1 : 1 ≤ k := le_trans hi1 hik
          have hL := (Finset.mem_filter.1 hT).2
          let m := q - k + 1
          let B_T := outBoundary G T
          let C := Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (k - 1)
          have hdisj_CT : Disjoint C T := by
            rw [Finset.disjoint_left]
            intro x hxC hxT
            exact notMem_puncturedOutBall_self G x (k - 1) ((Finset.mem_filter.1 hxC).2 hxT)
          have hdisj_T_Jm : Disjoint T (seedBall G B_T m) := hT_disj_JB T hT m (by omega)
          have hdisj_C_Jm : Disjoint C (seedBall G B_T m) := by
            rw [Finset.disjoint_left]
            intro x hxC hxJm
            have hTsub : T ⊆ puncturedOutBall G x (k - 1) := (Finset.mem_filter.1 hxC).2
            have hTne : T.Nonempty := Finset.card_pos.1 (by rw [hL.1.2.1]; omega)
            rcases hTne with ⟨y, hyT⟩
            have hyH : y ∈ puncturedOutBall G x (k - 1) := hTsub hyT
            rcases mem_puncturedOutBall.1 hyH with ⟨hyball, hne_yx⟩
            rw [mem_outBall, dirDist_le_coe_iff] at hyball
            rcases hyball with ⟨r₂, hr₂, hxy⟩
            cases r₂ with
            | zero =>
              change x = y at hxy
              exact hne_yx hxy.symm
            | succ r₂' =>
              have hkq : k ≤ q := by omega
              rcases mem_seedBall_succ.1 hxJm with ⟨z, hzB, r₁, hr₁, hzx⟩
              have hyz : G.adj y z := by
                have hO := isLightCycle_common_exits hQ hw hδ_le hL y hyT hzB
                rcases G.mem_outN.1 hO with ⟨u, hu, huz⟩
                rw [Finset.mem_singleton] at hu
                exact hu ▸ huz
              have hyx : ReachIn G (r₁ + 1) y x := ⟨z, hyz, hzx⟩
              have hcyc : ReachIn G (r₁ + 1 + (r₂' + 1)) y y := reachIn_trans hyx hxy
              exact hQ (r₁ + 1 + (r₂' + 1)) (by omega) (by omega) ⟨y, hcyc⟩
          have hsum_le_W : wSet w C + wSet w T + wSet w (seedBall G B_T m) ≤ W := by
            have h1 : Disjoint (C ∪ T) (seedBall G B_T m) :=
              Finset.disjoint_union_left.2 ⟨hdisj_C_Jm, hdisj_T_Jm⟩
            unfold W totalWeight wSet
            have h2 := Finset.sum_le_univ_sum_of_nonneg (s := (C ∪ T) ∪ seedBall G B_T m) hw0
            rw [Finset.sum_union h1, Finset.sum_union hdisj_CT] at h2
            exact h2
          -- Lower bound `wSet w (seedBall G B_T m)` using (1).
          have hb_pos : 0 < wSet w B_T := isLightCycle_boundary_pos hq hQ hw hδ_pos hL
          have hb_le_δ : wSet w B_T ≤ δ := le_of_lt (isLightCycle_boundary_lt_delta hw hδ_le hL)
          have hkq : k ≤ q := by omega
          have hm1_le : 1 ≤ m := by dsimp only [m]; omega
          have hmq_le : m ≤ q := by dsimp only [m]; omega
          have hm2 : m = 1 ∨ δ ≤ 2 * ((q - m + 2 : ℕ) : ℝ) := by
            right
            have hnat : q + 1 ≤ 2 * (q - m + 2) := by dsimp only [m, i] at hik ⊢; omega
            have hcast : ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q - m + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have hloc := realWeighted_local_seedBall_subdiagonal_allQ hq2_ge hδ_pos hδ_le
            m hm1_le hmq_le hm2 G hQ w hw B_T (wSet w B_T) hb_pos hb_le_δ le_rfl (fun u _ => hdeg u)
          have hqm1 : q - m + 1 = k := by dsimp only [m]; omega
          have hm1 : m - 1 = q - k := by dsimp only [m]; omega
          rw [hqm1, hm1] at hloc
          have hmin_eq : min (wSet w B_T) (2 * (k : ℝ)) =
              wSet w B_T - max 0 (wSet w B_T - 2 * (k : ℝ)) := by
            by_cases h : wSet w B_T ≤ 2 * (k : ℝ)
            · rw [min_eq_left h, max_eq_left (by linarith)]; ring
            · push Not at h
              rw [min_eq_right (le_of_lt h), max_eq_right (by linarith)]; ring
          have hm_cast : ((q - k + 1 : ℕ) : ℝ) = ((q - k : ℕ) : ℝ) + 1 := by
            have : q - k + 1 = (q - k) + 1 := by omega
            exact_mod_cast this
          rw [hmin_eq] at hloc
          rw [hm_cast, add_mul, one_mul]
          linarith
        -- Step 5: Ordered-pair transposition exclusion on `∑ T ∈ ℒ, λ_T * (N(J_i(B_T)) + N(J_l(B_T)))`.
        have hcross_excl : ∀ T₁ ∈ ℒ, ∀ T₂ ∈ ℒ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = q →
            ¬ (T₂ ⊆ seedBall G (outBoundary G T₁) a ∧ T₁ ⊆ seedBall G (outBoundary G T₂) b) := by
          intro T₁ hT₁ T₂ hT₂ a b ha1 hb1 hab ⟨h12, h21⟩
          have hL₁ := (Finset.mem_filter.1 hT₁).2
          have hL₂ := (Finset.mem_filter.1 hT₂).2
          rcases Finset.card_pos.1 (by rw [hL₁.1.2.1]; omega : 0 < T₁.card) with ⟨x, hx1⟩
          rcases Finset.card_pos.1 (by rw [hL₂.1.2.1]; omega : 0 < T₂.card) with ⟨y, hy2⟩
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          rcases mem_seedBall_succ.1 (h12 hy2) with ⟨z₁, hz₁B, r₁, hr₁, hz₁y⟩
          rcases mem_seedBall_succ.1 (h21 hx1) with ⟨z₂, hz₂B, r₂, hr₂, hz₂x⟩
          have hxz₁ : G.adj x z₁ := by
            have hO := isLightCycle_common_exits hQ hw hδ_le hL₁ x hx1 hz₁B
            rcases G.mem_outN.1 hO with ⟨u, hu, huz⟩
            rw [Finset.mem_singleton] at hu; exact hu ▸ huz
          have hyz₂ : G.adj y z₂ := by
            have hO := isLightCycle_common_exits hQ hw hδ_le hL₂ y hy2 hz₂B
            rcases G.mem_outN.1 hO with ⟨u, hu, huz⟩
            rw [Finset.mem_singleton] at hu; exact hu ▸ huz
          have hxy : ReachIn G (r₁ + 1) x y := ⟨z₁, hxz₁, hz₁y⟩
          have hyx : ReachIn G (r₂ + 1) y x := ⟨z₂, hyz₂, hz₂x⟩
          exact hQ (r₁ + 1 + (r₂ + 1)) (by omega) (by omega) ⟨x, reachIn_trans hxy hyx⟩
        have htrans_bound :
            ∑ T ∈ ℒ, cycleCharge G w δ T *
              (lightCharge G w q δ (seedBall G (outBoundary G T) (q - l)) +
               lightCharge G w q δ (seedBall G (outBoundary G T) (q - i))) ≤
              ∑ T ∈ ℒ, cycleCharge G w δ T * ((K - 1 : ℕ) : ℝ) := by
          let ind : Finset V → Finset V → ℕ → ℝ := fun T T' r =>
            if T' ⊆ seedBall G (outBoundary G T) r then 1 else 0
          have hexp_N : ∀ T ∈ ℒ,
              lightCharge G w q δ (seedBall G (outBoundary G T) (q - l)) +
                lightCharge G w q δ (seedBall G (outBoundary G T) (q - i)) =
                ∑ T' ∈ ℒ, cycleCharge G w δ T' * (ind T T' i + ind T T' l) := by
            intro T _
            have hql : q - l = i := by omega
            have hqi : q - i = l := by omega
            rw [hql, hqi]
            have hN_one : ∀ r : ℕ,
                lightCharge G w q δ (seedBall G (outBoundary G T) r) =
                  ∑ T' ∈ ℒ, cycleCharge G w δ T' * ind T T' r := by
              intro r
              unfold lightCharge
              have hpt : ∀ T' : Finset V,
                  cycleCharge G w δ T' * ind T T' r =
                    if T' ⊆ seedBall G (outBoundary G T) r then cycleCharge G w δ T' else 0 := by
                intro T'; dsimp only [ind]; split_ifs <;> ring
              simp_rw [hpt, ← Finset.sum_filter]
              congr 1; ext T'
              simp only [ℒ, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
              tauto
            rw [hN_one i, hN_one l, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun T' _ => by ring
          have hS_eq :
              ∑ T ∈ ℒ, cycleCharge G w δ T *
                (lightCharge G w q δ (seedBall G (outBoundary G T) (q - l)) +
                 lightCharge G w q δ (seedBall G (outBoundary G T) (q - i))) =
                ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                  cycleCharge G w δ T * cycleCharge G w δ T' * (ind T T' i + ind T T' l) := by
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [hexp_N T hT, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T' _ => by ring
          rw [hS_eq]
          let S_dbl : ℝ := ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
            cycleCharge G w δ T * cycleCharge G w δ T' * (ind T T' i + ind T T' l)
          have h2S : 2 * S_dbl = ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
              cycleCharge G w δ T * cycleCharge G w δ T' *
                ((ind T T' i + ind T T' l) + (ind T' T i + ind T' T l)) := by
            have hswap : S_dbl = ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                cycleCharge G w δ T * cycleCharge G w δ T' * (ind T' T i + ind T' T l) := by
              dsimp only [S_dbl]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun T' _ => by ring
            calc
              2 * S_dbl = S_dbl + S_dbl := by ring
              _ = (∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                    cycleCharge G w δ T * cycleCharge G w δ T' * (ind T T' i + ind T T' l)) +
                  (∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                    cycleCharge G w δ T * cycleCharge G w δ T' * (ind T' T i + ind T' T l)) := by
                conv_lhs => rhs; rw [hswap]
              _ = ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                    cycleCharge G w δ T * cycleCharge G w δ T' *
                      ((ind T T' i + ind T T' l) + (ind T' T i + ind T' T l)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun T _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun T' _ => by ring
          have hpair_le : ∀ T ∈ ℒ, ∀ T' ∈ ℒ,
              cycleCharge G w δ T * cycleCharge G w δ T' *
                ((ind T T' i + ind T T' l) + (ind T' T i + ind T' T l)) ≤
                if T = T' then 0 else cycleCharge G w δ T + cycleCharge G w δ T' := by
            intro T hT T' hT'
            have hL := (Finset.mem_filter.1 hT).2
            have hL' := (Finset.mem_filter.1 hT').2
            by_cases heq : T = T'
            · subst heq
              simp only [↓reduceIte]
              have hnot_i : ¬ T ⊆ seedBall G (outBoundary G T) i := fun hsub => by
                rcases Finset.card_pos.1 (by rw [hL.1.2.1]; omega : 0 < T.card) with ⟨x, hx⟩
                exact Finset.disjoint_left.1 (hT_disj_JB T hT i (by omega)) hx (hsub hx)
              have hnot_l : ¬ T ⊆ seedBall G (outBoundary G T) l := fun hsub => by
                rcases Finset.card_pos.1 (by rw [hL.1.2.1]; omega : 0 < T.card) with ⟨x, hx⟩
                exact Finset.disjoint_left.1 (hT_disj_JB T hT l (by omega)) hx (hsub hx)
              simp [ind, hnot_i, hnot_l]
            · simp only [heq, ↓reduceIte]
              have h1 : ind T T' i + ind T' T l ≤ 1 := by
                dsimp only [ind]
                split_ifs with hA hB
                · exact absurd ⟨hA, hB⟩ (hcross_excl T hT T' hT' i l hi1 (by omega) (by omega))
                · norm_num
                · norm_num
                · norm_num
              have h2 : ind T T' l + ind T' T i ≤ 1 := by
                dsimp only [ind]
                split_ifs with hA hB
                · exact absurd ⟨hA, hB⟩ (hcross_excl T hT T' hT' l i (by omega) hi1 hli_sum)
                · norm_num
                · norm_num
                · norm_num
              have hlam1_pos : 0 < cycleCharge G w δ T := hL.2.2
              have hlam2_pos : 0 < cycleCharge G w δ T' := hL'.2.2
              have hlam1_le : cycleCharge G w δ T ≤ 1 := isLightCycle_charge_le_one hQ hw hδ_le hL
              have hlam2_le : cycleCharge G w δ T' ≤ 1 := isLightCycle_charge_le_one hQ hw hδ_le hL'
              have hsum2 : (ind T T' i + ind T T' l) + (ind T' T i + ind T' T l) ≤ 2 := by linarith
              have hprod_le : 2 * (cycleCharge G w δ T * cycleCharge G w δ T') ≤
                  cycleCharge G w δ T + cycleCharge G w δ T' := by nlinarith
              have hprod_nn : 0 ≤ cycleCharge G w δ T * cycleCharge G w δ T' :=
                mul_nonneg (le_of_lt hlam1_pos) (le_of_lt hlam2_pos)
              nlinarith
          have h2S_le : 2 * S_dbl ≤ ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
              if T = T' then (0 : ℝ) else cycleCharge G w δ T + cycleCharge G w δ T' := by
            rw [h2S]
            exact Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun T' hT' => hpair_le T hT T' hT'
          have hrhs_eq :
              (∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                if T = T' then (0 : ℝ) else cycleCharge G w δ T + cycleCharge G w δ T') =
                2 * ∑ T ∈ ℒ, cycleCharge G w δ T * ((K - 1 : ℕ) : ℝ) := by
            have hsplit : ∀ T ∈ ℒ,
                (∑ T' ∈ ℒ, if T = T' then (0 : ℝ) else cycleCharge G w δ T + cycleCharge G w δ T') =
                  (∑ T' ∈ ℒ, if T = T' then (0 : ℝ) else cycleCharge G w δ T) +
                  (∑ T' ∈ ℒ, if T = T' then (0 : ℝ) else cycleCharge G w δ T') := by
              intro T _
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun T' _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
            have hpart1 :
                ∑ T ∈ ℒ, ∑ T' ∈ ℒ, (if T = T' then (0 : ℝ) else cycleCharge G w δ T) =
                  ∑ T ∈ ℒ, cycleCharge G w δ T * ((K - 1 : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun T hT => ?_
              have hinner : ∑ T' ∈ ℒ, (if T = T' then (0 : ℝ) else cycleCharge G w δ T) =
                  ∑ _T' ∈ ℒ.erase T, cycleCharge G w δ T := by
                rw [← Finset.add_sum_erase _ _ hT]
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun T' hT' => by
                  have hne : T ≠ T' := (Finset.mem_erase.1 hT').1.symm
                  simp [hne]
              rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hT, mul_comm]
            have hpart2 :
                ∑ T ∈ ℒ, ∑ T' ∈ ℒ, (if T = T' then (0 : ℝ) else cycleCharge G w δ T') =
                  ∑ T ∈ ℒ, cycleCharge G w δ T * ((K - 1 : ℕ) : ℝ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun T' hT' => ?_
              have hinner : ∑ T ∈ ℒ, (if T = T' then (0 : ℝ) else cycleCharge G w δ T') =
                  ∑ _T ∈ ℒ.erase T', cycleCharge G w δ T' := by
                rw [← Finset.add_sum_erase _ _ hT']
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun T hT => by
                  have hne : T ≠ T' := (Finset.mem_erase.1 hT).1
                  simp [hne]
              rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hT', mul_comm]
            rw [hpart1, hpart2]; ring
          change S_dbl ≤ _
          linarith
        -- Step 6: Combine charge upper bound with per-cycle scalar surplus.
        have hsub_le_surplus :
            ∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (l - 1)) +
              ∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (i - 1)) ≤
              ∑ T ∈ ℒ, wSet w T * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T))) := by
          rw [hcharge_swap (l - 1), hcharge_swap (i - 1), ← Finset.sum_add_distrib]
          have h1 :
              ∑ T ∈ ℒ, (cycleCharge G w δ T *
                  wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (l - 1)) +
                cycleCharge G w δ T *
                  wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (i - 1))) ≤
              ∑ T ∈ ℒ, (cycleCharge G w δ T *
                (2 * W - 2 * wSet w T - ((q + 2 : ℕ) : ℝ) * δ +
                  2 * (δ - wSet w (outBoundary G T)) + 2) +
                cycleCharge G w δ T *
                  (lightCharge G w q δ (seedBall G (outBoundary G T) (q - l)) +
                   lightCharge G w q δ (seedBall G (outBoundary G T) (q - i)))) := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hL := (Finset.mem_filter.1 hT).2
            have hlam_nn : 0 ≤ cycleCharge G w δ T := le_of_lt hL.2.2
            have hCl := hC_bound T hT l hil le_rfl
            have hCi := hC_bound T hT i le_rfl hil
            have hml_mi : ((q - l + 1 : ℕ) : ℝ) + ((q - i + 1 : ℕ) : ℝ) = ((q + 2 : ℕ) : ℝ) := by
              have : (q - l + 1) + (q - i + 1) = q + 2 := by dsimp only [l, i]; omega
              exact_mod_cast this
            have hb_lt_D : wSet w (outBoundary G T) < ((q + 1 : ℕ) : ℝ) :=
              lt_of_lt_of_le (isLightCycle_boundary_lt_delta hw hδ_le hL) hδ_le
            have hpos_sum : max 0 (wSet w (outBoundary G T) - 2 * (l : ℝ)) +
                max 0 (wSet w (outBoundary G T) - 2 * (i : ℝ)) ≤ 2 := by
              have hli_r : (l : ℝ) + (i : ℝ) = (q : ℝ) := by exact_mod_cast hli_sum
              have hi_ge : (q : ℝ) - 1 ≤ 2 * (i : ℝ) := by
                have hnat : q ≤ 2 * i + 1 := by dsimp only [i]; omega
                have hcast : (q : ℝ) ≤ 2 * (i : ℝ) + 1 := by exact_mod_cast hnat
                linarith
              have hil_r : (i : ℝ) ≤ (l : ℝ) := by exact_mod_cast hil
              have hq1_r : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
              by_cases h1 : wSet w (outBoundary G T) ≤ 2 * (l : ℝ)
              · rw [max_eq_left (by linarith), zero_add]
                exact max_le (by norm_num) (by linarith)
              · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
                linarith
            have hsum_C :
                wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (l - 1)) +
                  wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (i - 1)) ≤
                (2 * W - 2 * wSet w T - ((q + 2 : ℕ) : ℝ) * δ +
                  2 * (δ - wSet w (outBoundary G T)) + 2) +
                (lightCharge G w q δ (seedBall G (outBoundary G T) (q - l)) +
                 lightCharge G w q δ (seedBall G (outBoundary G T) (q - i))) := by
              nlinarith
            nlinarith
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
          rw [Finset.sum_add_distrib]
          have h2 :
              ∑ T ∈ ℒ, cycleCharge G w δ T *
                (2 * W - 2 * wSet w T - ((q + 2 : ℕ) : ℝ) * δ +
                  2 * (δ - wSet w (outBoundary G T)) + 2) +
              ∑ T ∈ ℒ, cycleCharge G w δ T * ((K - 1 : ℕ) : ℝ) ≤
              ∑ T ∈ ℒ, wSet w T * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun T hT => ?_
            have hL := (Finset.mem_filter.1 hT).2
            have hlam_pos : 0 < cycleCharge G w δ T := hL.2.2
            have hlam_le : cycleCharge G w δ T ≤ 1 := isLightCycle_charge_le_one hQ hw hδ_le hL
            have hlam_eq : cycleCharge G w δ T =
                δ - wSet w T + (δ - wSet w (outBoundary G T)) := by
              unfold cycleCharge; ring
            have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
              rw [Nat.cast_sub hK1, Nat.cast_one]
            have hq2_cast : ((q + 2 : ℕ) : ℝ) = (q : ℝ) + 2 := by push_cast; ring
            have hstep_W :
                2 * W - 2 * wSet w T - ((q + 2 : ℕ) : ℝ) * δ +
                  2 * (δ - wSet w (outBoundary G T)) + 2 + ((K - 1 : ℕ) : ℝ) ≤
                ((q : ℝ) - 4) * δ + 2 * cycleCharge G w δ T + (K : ℝ) + 3 := by
              rw [hK_cast, hq2_cast]
              change W < (q : ℝ) * δ + 1 at hlt_W
              linarith
            have hsc := lightCycle_scalar_surplus hq3 hK1 hKq hδ_le
              (isLightCycle_wSet_ge hw hL) (isLightCycle_v_le_avg hQ hw hL)
              hlam_eq hlam_pos hlam_le
            nlinarith
          linarith
        -- Final contradiction: `q * δ * W + W ≤ W * W`, contradicting `W < q * δ + 1`.
        have hW_lt : W < (q : ℝ) * δ + 1 := hlt_W
        have hW_pos' : 0 < W := hW_pos
        have hWW : (q : ℝ) * δ * W + W ≤ W * W := by linarith
        nlinarith

theorem girth_subdiagonal_order_allQ [Nonempty V] (G : Digraph V) {q d : ℕ}
    (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q + 1) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    q * d + 1 ≤ Fintype.card V := by
  have hδ_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hδ_le : (d : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hdq
  have hdeg_w : ∀ v : V, (d : ℝ) ≤ wOutDeg G (fun _ => (1 : ℝ)) v := fun v => by
    have hv : (d : ℝ) ≤ (outDeg G v : ℝ) := by exact_mod_cast hdeg v
    simpa [wOutDeg, wSet, outDeg] using hv
  have h := realWeighted_subdiagonal_order_allQ G hq hQ (w := fun _ => (1 : ℝ))
    (fun _ => le_rfl) hδ_pos hδ_le hdeg_w
  have htot : totalWeight (fun _ : V => (1 : ℝ)) = (Fintype.card V : ℝ) := by
    simp [totalWeight, wSet]
  rw [htot] at h
  exact_mod_cast (show ((q * d + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) by push_cast; linarith)

end LCC2


private lemma walk_from_closed {V : Type*} {G : Digraph V} {m : ℕ}
    (f : Fin m → V) (hf : ∀ i : Fin m, G.adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
    (i : Fin m) :
    ∀ d : ℕ, ReachIn G d (f i) (f ⟨(i.1 + d) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) := by
  intro d
  induction d with
  | zero =>
    simp [ReachIn, Nat.mod_eq_of_lt i.2]
  | succ d ih =>
    have hm : 0 < m := Nat.zero_lt_of_lt i.2
    have hstep : G.adj (f ⟨(i.1 + d) % m, Nat.mod_lt _ hm⟩)
        (f ⟨((i.1 + d) % m + 1) % m, Nat.mod_lt _ hm⟩) :=
      hf ⟨(i.1 + d) % m, Nat.mod_lt _ hm⟩
    have hidx : ((i.1 + d) % m + 1) % m = (i.1 + (d + 1)) % m := by
      rw [Nat.mod_add_mod]; congr 1
    have h1 : ReachIn G 1 (f ⟨(i.1 + d) % m, Nat.mod_lt _ hm⟩)
        (f ⟨(i.1 + (d + 1)) % m, Nat.mod_lt _ hm⟩) := by
      refine ⟨f ⟨(i.1 + (d + 1)) % m, Nat.mod_lt _ hm⟩, ?_, rfl⟩
      simpa [hidx] using hstep
    exact reachIn_trans ih h1

private lemma qFree_of_no_simpleCircuit {V : Type*} (G : Digraph V) (horizon : ℕ)
    (hno : ∀ length, 2 ≤ length → length ≤ horizon →
      ¬ ∃ label : Fin length → V, Function.Injective label ∧
        ∀ position, G.adj (label position)
          (label ⟨(position.val + 1) % length, Nat.mod_lt _ (Nat.zero_lt_of_lt position.isLt)⟩)) :
    QFree G horizon := by
  intro m hm1 hmh hcyc
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ horizon ∧ HasCycleOfLen G k := ⟨m, hm1, hmh, hcyc⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk_spec.1
  have hkh : k ≤ horizon := hk_spec.2.1
  have hkcyc : HasCycleOfLen G k := hk_spec.2.2
  have hk_min : ∀ j < k, 1 ≤ j → ¬ HasCycleOfLen G j := by
    intro j hj hj1 hjc
    exact Nat.find_min hex hj ⟨hj1, le_trans (le_of_lt hj) hkh, hjc⟩
  rcases hkcyc with ⟨v₀, hv₀⟩
  by_cases hk_eq1 : k = 1
  · rw [hk_eq1] at hv₀
    rcases hv₀ with ⟨w, hvw, hwv⟩
    rw [hwv] at hvw
    exact G.loopless v₀ hvw
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨f, hf_step⟩ := reachIn_closed_to_fun hk1 hv₀
    refine hno k hk2 hkh ⟨f, ?_, hf_step⟩
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hd1 : 1 ≤ j.1 - i.1 := by omega
      have hdlt : j.1 - i.1 < k := by omega
      have hw := walk_from_closed f hf_step i (j.1 - i.1)
      have hidx : (⟨(i.1 + (j.1 - i.1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin k) = j := by
        apply Fin.ext
        dsimp only
        have : i.1 + (j.1 - i.1) = j.1 := by omega
        rw [this, Nat.mod_eq_of_lt j.2]
      rw [hidx, ← hij] at hw
      exact hk_min (j.1 - i.1) hdlt hd1 ⟨f i, hw⟩
    · have hd1 : 1 ≤ i.1 - j.1 := by omega
      have hdlt : i.1 - j.1 < k := by omega
      have hw := walk_from_closed f hf_step j (i.1 - j.1)
      have hidx : (⟨(j.1 + (i.1 - j.1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ : Fin k) = i := by
        apply Fin.ext
        dsimp only
        have : j.1 + (i.1 - j.1) = i.1 := by omega
        rw [this, Nat.mod_eq_of_lt i.2]
      rw [hidx, hij] at hw
      exact hk_min (i.1 - j.1) hdlt hd1 ⟨f j, hw⟩

end FirstSubdiagonalOrderPort

theorem Conjectures.CaccettaHaggkvist.FirstSubdiagonalOrder : (by
  classical
  exact ∀ (Vertex : Type) [Fintype Vertex] [Nonempty Vertex]
    (edge : Vertex → Vertex → Prop) (horizon degree : ℕ),
    let successors (root : Vertex) := Finset.univ.filter (edge root)
    let simpleCircuit (length : ℕ) : Prop :=
      ∃ label : Fin length → Vertex, Function.Injective label ∧
        ∀ position, edge (label position)
          (label ⟨(position.val + 1) % length, Nat.mod_lt _ (Nat.zero_lt_of_lt position.isLt)⟩)
    1 ≤ horizon → 1 ≤ degree → degree ≤ horizon + 1 →
      (∀ root, ¬ edge root root) →
      (∀ root, degree ≤ (successors root).card) →
      (∀ length, 2 ≤ length → length ≤ horizon → ¬ simpleCircuit length) →
      horizon * degree + 1 ≤ Fintype.card Vertex) := by
  classical
  intro Vertex _ _ edge horizon degree
  dsimp only
  intro h1 h2 h3 hloopless hdeg hno
  let G : FirstSubdiagonalOrderPort.Digraph Vertex := ⟨edge, hloopless⟩
  have hQ : FirstSubdiagonalOrderPort.QFree G horizon :=
    FirstSubdiagonalOrderPort.qFree_of_no_simpleCircuit G horizon hno
  have hdegG : ∀ v : Vertex, degree ≤ FirstSubdiagonalOrderPort.outDeg G v := by
    intro v
    have heq : FirstSubdiagonalOrderPort.outDeg G v = (Finset.univ.filter (edge v)).card := by
      unfold FirstSubdiagonalOrderPort.outDeg FirstSubdiagonalOrderPort.Digraph.outN
      congr 1
      ext u
      simp [G]
    rw [heq]
    exact hdeg v
  exact FirstSubdiagonalOrderPort.girth_subdiagonal_order_allQ G h1 h2 h3 hQ hdegG
