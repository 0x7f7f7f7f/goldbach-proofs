import Mathlib
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1Frobenius
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1bCauchy
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1cEigen
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1dEq65
noncomputable section

open Equiv TothP1 TothP1B TothP1C
open scoped Classical BigOperators

namespace TothP1D

/-! ### Part 4: §17.2 Chain decomposition & coefficient bound -/

/-- Backward chain start & position for an injective non-decreasing map `g` on `range m`. -/
private lemma chain_decomp {m : ℕ} (g : ℕ → ℕ)
    (hge : ∀ x < m, x ≤ g x)
    (hinj : Set.InjOn g (Finset.range m)) :
    let M := (Finset.range m) \ ((Finset.range m).image g)
    let T := ((Finset.range m).image g) \ (Finset.range m)
    let Active := (Finset.range m).filter (fun x => x < g x)
    M.card = T.card ∧
    ∃ (cStart : ℕ → ℕ) (cPos : ℕ → ℕ) (cEnd : ℕ → ℕ),
      (∀ x ∈ Active, cStart x ∈ M) ∧
      (∀ x ∈ Active, cPos x < Active.card) ∧
      (∀ x ∈ Active, ∀ y ∈ Active, cStart x = cStart y → cPos x = cPos y → x = y) ∧
      (∀ s ∈ M, cEnd s ∈ T) ∧
      (Set.InjOn cEnd M) ∧
      (∀ s ∈ M,
        let L := (Active.filter (fun x => cStart x = s)).card
        1 ≤ L ∧
        (∀ x ∈ Active.filter (fun x => cStart x = s), cPos x < L) ∧
        (∀ t < L, ∃! x ∈ Active.filter (fun x => cStart x = s), cPos x = t) ∧
        (∀ x ∈ Active.filter (fun x => cStart x = s), cPos x = 0 → x = s) ∧
        (∀ x ∈ Active.filter (fun x => cStart x = s), ∀ y ∈ Active.filter (fun x => cStart x = s),
          cPos y = cPos x + 1 → y = g x) ∧
        (∑ x ∈ Active.filter (fun x => cStart x = s), (g x - x)) = cEnd s - s) := by
  intro M T Active
  have hM_card : M.card = T.card := by
    have hcard_img : ((Finset.range m).image g).card = m := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have h1 := Finset.card_sdiff_add_card_inter (Finset.range m) ((Finset.range m).image g)
    have h2 := Finset.card_sdiff_add_card_inter ((Finset.range m).image g) (Finset.range m)
    rw [Finset.inter_comm] at h2
    rw [Finset.card_range] at h1
    rw [hcard_img] at h2
    dsimp only [M, T]; omega
  -- Helper: if x ∈ Active and x ∉ M, then there is a unique u ∈ Active with u < x and g u = x
  have hpred : ∀ x ∈ Active, x ∉ M → ∃ u ∈ Active, u < x ∧ g u = x := by
    intro x hx hxM
    have hxm : x < m := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hxlt : x < g x := (Finset.mem_filter.mp hx).2
    have hximg : x ∈ (Finset.range m).image g := by
      by_contra hnot
      exact hxM (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hxm, hnot⟩)
    obtain ⟨u, hu, hgu⟩ := Finset.mem_image.mp hximg
    have hum : u < m := Finset.mem_range.mp hu
    have hule : u ≤ g u := hge u hum
    have hune : u ≠ x := fun h => by rw [h] at hgu; omega
    have hult : u < x := by omega
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, by omega⟩, hult, hgu⟩
  -- Helper: if x ∈ Active and g x < m, then g x ∈ Active and g x ∉ M
  have hsucc : ∀ x ∈ Active, g x < m → g x ∈ Active ∧ g x ∉ M := by
    intro x hx hgx
    have hxm : x < m := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hxlt : x < g x := (Finset.mem_filter.mp hx).2
    have hnotM : g x ∉ M := fun hM =>
      (Finset.mem_sdiff.mp hM).2 (Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hxm, rfl⟩)
    have hne : g (g x) ≠ g x := fun h => by
      have := hinj (Finset.mem_range.mpr hgx) (Finset.mem_range.mpr hxm) h
      omega
    have hle : g x ≤ g (g x) := hge (g x) hgx
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgx, by omega⟩, hnotM⟩
  let walk : ℕ → ℕ × ℕ :=
    WellFounded.fix Nat.lt_wfRel.wf fun x rec =>
      if hx : x ∈ Active then
        if hxM : x ∈ M then (x, 0)
        else
          let u := (hpred x hx hxM).choose
          let p := rec u (hpred x hx hxM).choose_spec.2.1
          (p.1, p.2 + 1)
      else (0, 0)
  let cStart : ℕ → ℕ := fun x => (walk x).1
  let cPos : ℕ → ℕ := fun x => (walk x).2
  have hwalk_M : ∀ x ∈ Active, x ∈ M → cStart x = x ∧ cPos x = 0 := by
    intro x hx hxM
    dsimp [cStart, cPos, walk]
    rw [WellFounded.fix_eq, dite_eq_left hx, dite_eq_left hxM]
    exact ⟨rfl, rfl⟩
  have hwalk_step : ∀ x (hx : x ∈ Active), ∀ (hxM : x ∉ M),
      let u := (hpred x hx hxM).choose
      cStart x = cStart u ∧ cPos x = cPos u + 1 := by
    intro x hx hxM
    dsimp [cStart, cPos, walk]
    rw [WellFounded.fix_eq, dite_eq_left hx, dite_eq_right hxM]
    exact ⟨rfl, rfl⟩
  have hwalk_g : ∀ x ∈ Active, g x < m → cStart (g x) = cStart x ∧ cPos (g x) = cPos x + 1 := by
    intro x hx hgx
    have ⟨hgA, hgM⟩ := hsucc x hx hgx
    have hst := hwalk_step (g x) hgA hgM
    set u := (hpred (g x) hgA hgM).choose
    have hu_spec := (hpred (g x) hgA hgM).choose_spec
    have hu_eq : u = x :=
      hinj (Finset.mem_filter.mp hu_spec.1).1 (Finset.mem_filter.mp hx).1 hu_spec.2.2
    rw [hu_eq] at hst
    exact hst
  have hcStart_mem : ∀ x ∈ Active, cStart x ∈ M := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro hx
      by_cases hxM : x ∈ M
      · rw [(hwalk_M x hx hxM).1]; exact hxM
      · have hst := hwalk_step x hx hxM
        set u := (hpred x hx hxM).choose
        have hu_spec := (hpred x hx hxM).choose_spec
        rw [hst.1]
        exact ih u hu_spec.2.1 hu_spec.1
  have huniq : ∀ x ∈ Active, ∀ y ∈ Active, cStart x = cStart y → cPos x = cPos y → x = y := by
    suffices ∀ p : ℕ, ∀ x ∈ Active, ∀ y ∈ Active, cPos x = p → cStart x = cStart y → cPos x = cPos y → x = y from
      fun x hx y hy hs hp => this (cPos x) x hx y hy rfl hs hp
    intro p
    induction p with
    | zero =>
      intro x hx y hy hpx hs hp
      have hxM : x ∈ M := by
        by_contra hnot
        have := (hwalk_step x hx hnot).2; omega
      have hyM : y ∈ M := by
        by_contra hnot
        have := (hwalk_step y hy hnot).2; omega
      rw [← (hwalk_M x hx hxM).1, ← (hwalk_M y hy hyM).1, hs]
    | succ p ih =>
      intro x hx y hy hpx hs hp
      have hxM : x ∉ M := fun h => by have := (hwalk_M x hx h).2; omega
      have hyM : y ∉ M := fun h => by have := (hwalk_M y hy h).2; omega
      have hstx := hwalk_step x hx hxM
      have hsty := hwalk_step y hy hyM
      set ux := (hpred x hx hxM).choose
      set uy := (hpred y hy hyM).choose
      have hux := (hpred x hx hxM).choose_spec
      have huy := (hpred y hy hyM).choose_spec
      have hu_eq : ux = uy := ih ux hux.1 uy huy.1 (by omega) (by rw [← hstx.1, ← hsty.1, hs]) (by omega)
      rw [← hux.2.2, ← huy.2.2]
      exact congrArg g hu_eq
  -- Every s ∈ M is in Active
  have hM_sub_Active : M ⊆ Active := by
    intro s hs
    have hsm : s < m := Finset.mem_range.mp (Finset.mem_sdiff.mp hs).1
    have hle := hge s hsm
    have hne : g s ≠ s := fun h =>
      (Finset.mem_sdiff.mp hs).2 (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hsm, h⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsm, by omega⟩
  -- For each s ∈ M, Chain s = Active.filter (cStart · = s) has cPos image = range (Chain s).card
  have hchain_props : ∀ s ∈ M,
      let C := Active.filter (fun x => cStart x = s)
      1 ≤ C.card ∧
      C.image cPos = Finset.range C.card := by
    intro s hs C
    have hsC : s ∈ C := Finset.mem_filter.mpr ⟨hM_sub_Active hs, (hwalk_M s (hM_sub_Active hs) hs).1⟩
    have hLpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨s, hsC⟩
    have hcPos_inj : Set.InjOn cPos C := by
      intro x hx y hy hxy
      exact huniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
    have hcard_img : (C.image cPos).card = C.card := Finset.card_image_of_injOn hcPos_inj
    -- Show C.image cPos is downward closed: if t + 1 ∈ C.image cPos then t ∈ C.image cPos
    have hdown : ∀ t : ℕ, t + 1 ∈ C.image cPos → t ∈ C.image cPos := by
      intro t ht
      obtain ⟨x, hx, hxt⟩ := Finset.mem_image.mp ht
      have hxA := (Finset.mem_filter.mp hx).1
      have hxs := (Finset.mem_filter.mp hx).2
      have hxM : x ∉ M := fun h => by have := (hwalk_M x hxA h).2; omega
      have hst := hwalk_step x hxA hxM
      set u := (hpred x hxA hxM).choose
      have hu_spec := (hpred x hxA hxM).choose_spec
      refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_spec.1, ?_⟩, ?_⟩
      · rw [← hst.1, hxs]
      · omega
    -- Any downward closed finite set of ℕ of size L equals Finset.range L
    have hlt_all : ∀ t ∈ C.image cPos, t < C.card := by
      intro t ht
      have hsub : Finset.range (t + 1) ⊆ C.image cPos := by
        intro r hr
        have hrt : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        suffices ∀ d : ℕ, t - d ∈ C.image cPos by
          have := this (t - r); rw [Nat.sub_sub_self hrt] at this; exact this
        intro d
        induction d with
        | zero => simpa using ht
        | succ d ihd =>
          by_cases htd : d < t
          · exact hdown (t - (d + 1)) (by rwa [show t - (d + 1) + 1 = t - d by omega])
          · have h0 : t - (d + 1) = 0 := by omega
            rw [h0]
            exact Finset.mem_image.mpr ⟨s, hsC, (hwalk_M s (hM_sub_Active hs) hs).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range, hcard_img] at hle
      omega
    have himg_eq : C.image cPos = Finset.range C.card :=
      Finset.eq_of_subset_of_card_le (fun t ht => Finset.mem_range.mpr (hlt_all t ht))
        (by rw [Finset.card_range, hcard_img])
    exact ⟨hLpos, himg_eq⟩
  -- Define cEnd s = g (unique element of Chain s with cPos = L - 1)
  have hex_pos : ∀ s ∈ M, ∀ t < (Active.filter (fun x => cStart x = s)).card,
      ∃! x ∈ Active.filter (fun x => cStart x = s), cPos x = t := by
    intro s hs t ht
    have himg := (hchain_props s hs).2
    have htmem : t ∈ (Active.filter (fun x => cStart x = s)).image cPos := by
      rw [himg]; exact Finset.mem_range.mpr ht
    obtain ⟨x, hx, hxt⟩ := Finset.mem_image.mp htmem
    refine ⟨x, ⟨hx, hxt⟩, ?_⟩
    intro y ⟨hy, hyt⟩
    exact huniq y (Finset.mem_filter.mp hy).1 x (Finset.mem_filter.mp hx).1
      ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm) (hyt.trans hxt.symm)
  let cEnd : ℕ → ℕ := fun s =>
    if hs : s ∈ M then
      have hL : 1 ≤ (Active.filter (fun x => cStart x = s)).card := (hchain_props s hs).1
      g (hex_pos s hs ((Active.filter (fun x => cStart x = s)).card - 1) (by omega)).choose
    else 0
  have hcEnd_mem : ∀ s ∈ M, cEnd s ∈ T := by
    intro s hs
    have hL : 1 ≤ (Active.filter (fun x => cStart x = s)).card := (hchain_props s hs).1
    have hLsub : (Active.filter (fun x => cStart x = s)).card - 1 <
        (Active.filter (fun x => cStart x = s)).card := by omega
    set xlast := (hex_pos s hs ((Active.filter (fun x => cStart x = s)).card - 1) hLsub).choose
    have hxlast_spec := (hex_pos s hs ((Active.filter (fun x => cStart x = s)).card - 1) hLsub).choose_spec.1
    have hxlast_A : xlast ∈ Active := (Finset.mem_filter.mp hxlast_spec.1).1
    have hxlast_s : cStart xlast = s := (Finset.mem_filter.mp hxlast_spec.1).2
    have hxlast_p : cPos xlast = (Active.filter (fun x => cStart x = s)).card - 1 := hxlast_spec.2
    have hcEnd_eq : cEnd s = g xlast := by dsimp [cEnd]; rw [dite_eq_left hs]
    rw [hcEnd_eq]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨xlast, (Finset.mem_filter.mp hxlast_A).1, rfl⟩, ?_⟩
    intro hlt_m
    have hlt_m' : g xlast < m := Finset.mem_range.mp hlt_m
    have ⟨hgA, _⟩ := hsucc xlast hxlast_A hlt_m'
    have ⟨hgs, hgp⟩ := hwalk_g xlast hxlast_A hlt_m'
    have hgC : g xlast ∈ Active.filter (fun x => cStart x = s) :=
      Finset.mem_filter.mpr ⟨hgA, hgs.trans hxlast_s⟩
    have hmem_img : cPos (g xlast) ∈ (Active.filter (fun x => cStart x = s)).image cPos :=
      Finset.mem_image_of_mem cPos hgC
    rw [(hchain_props s hs).2, Finset.mem_range] at hmem_img
    omega
  have hcEnd_inj : Set.InjOn cEnd M := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hs₁' : s₁ ∈ M := Finset.mem_coe.mp hs₁
    have hs₂' : s₂ ∈ M := Finset.mem_coe.mp hs₂
    have hL1 : 1 ≤ (Active.filter (fun x => cStart x = s₁)).card := (hchain_props s₁ hs₁').1
    have hL2 : 1 ≤ (Active.filter (fun x => cStart x = s₂)).card := (hchain_props s₂ hs₂').1
    have hL1s : (Active.filter (fun x => cStart x = s₁)).card - 1 <
        (Active.filter (fun x => cStart x = s₁)).card := by omega
    have hL2s : (Active.filter (fun x => cStart x = s₂)).card - 1 <
        (Active.filter (fun x => cStart x = s₂)).card := by omega
    set x₁ := (hex_pos s₁ hs₁' ((Active.filter (fun x => cStart x = s₁)).card - 1) hL1s).choose
    set x₂ := (hex_pos s₂ hs₂' ((Active.filter (fun x => cStart x = s₂)).card - 1) hL2s).choose
    have hx1 := (hex_pos s₁ hs₁' ((Active.filter (fun x => cStart x = s₁)).card - 1) hL1s).choose_spec.1
    have hx2 := (hex_pos s₂ hs₂' ((Active.filter (fun x => cStart x = s₂)).card - 1) hL2s).choose_spec.1
    have he1 : cEnd s₁ = g x₁ := by dsimp [cEnd]; rw [dite_eq_left hs₁']
    have he2 : cEnd s₂ = g x₂ := by dsimp [cEnd]; rw [dite_eq_left hs₂']
    rw [he1, he2] at h12
    have hx12 : x₁ = x₂ := hinj (Finset.mem_filter.mp (Finset.mem_filter.mp hx1.1).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx2.1).1).1 h12
    have hs1 : cStart x₁ = s₁ := (Finset.mem_filter.mp hx1.1).2
    have hs2 : cStart x₂ = s₂ := (Finset.mem_filter.mp hx2.1).2
    rw [← hs1, hx12, hs2]
  refine ⟨hM_card, cStart, cPos, cEnd, hcStart_mem, ?_, huniq, hcEnd_mem, hcEnd_inj, ?_⟩
  · intro x hx
    have hs := hcStart_mem x hx
    have hxC : x ∈ Active.filter (fun y => cStart y = cStart x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have hmem : cPos x ∈ (Active.filter (fun y => cStart y = cStart x)).image cPos :=
      Finset.mem_image_of_mem cPos hxC
    rw [(hchain_props _ hs).2, Finset.mem_range] at hmem
    exact lt_of_lt_of_le hmem (Finset.card_le_card (Finset.filter_subset _ _))
  · intro s hs
    set C := Active.filter (fun x => cStart x = s)
    set L := C.card
    have hL := (hchain_props s hs).1
    have hpos_lt : ∀ x ∈ C, cPos x < L := by
      intro x hx
      have hmem : cPos x ∈ C.image cPos := Finset.mem_image_of_mem cPos hx
      rwa [(hchain_props s hs).2, Finset.mem_range] at hmem
    have hpos0 : ∀ x ∈ C, cPos x = 0 → x = s := by
      intro x hx hp0
      have hsC : s ∈ C := Finset.mem_filter.mpr ⟨hM_sub_Active hs, (hwalk_M s (hM_sub_Active hs) hs).1⟩
      exact huniq x (Finset.mem_filter.mp hx).1 s (Finset.mem_filter.mp hsC).1
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hsC).2.symm)
        (hp0.trans (hwalk_M s (hM_sub_Active hs) hs).2.symm)
    have hpos_succ : ∀ x ∈ C, ∀ y ∈ C, cPos y = cPos x + 1 → y = g x := by
      intro x hx y hy hpy
      have hyA := (Finset.mem_filter.mp hy).1
      have hyM : y ∉ M := fun h => by have := (hwalk_M y hyA h).2; omega
      have hsty := hwalk_step y hyA hyM
      set u := (hpred y hyA hyM).choose
      have hu_spec := (hpred y hyA hyM).choose_spec
      have hux : u = x := huniq u hu_spec.1 x (Finset.mem_filter.mp hx).1
        (by rw [← hsty.1, (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hx).2]) (by omega)
      rw [← hu_spec.2.2]
      exact congrArg g hux
    have htelesc : ∑ x ∈ C, (g x - x) = cEnd s - s := by
      let node : ℕ → ℕ := fun t => if ht : t < L then (hex_pos s hs t ht).choose else 0
      have hnode_mem : ∀ t (ht : t < L), node t ∈ C ∧ cPos (node t) = t := fun t ht => by
        dsimp [node]; rw [dite_eq_left ht]; exact (hex_pos s hs t ht).choose_spec.1
      have hnode_0 : node 0 = s := hpos0 (node 0) (hnode_mem 0 hL).1 (hnode_mem 0 hL).2
      have hnode_succ : ∀ t (ht : t + 1 < L), node (t + 1) = g (node t) := fun t ht =>
        hpos_succ (node t) (hnode_mem t (by omega)).1 (node (t + 1)) (hnode_mem (t + 1) ht).1
          (by rw [(hnode_mem t (by omega)).2, (hnode_mem (t + 1) ht).2])
      have hLsub : L - 1 < L := by dsimp [L, C] at hL ⊢; omega
      have hnode_last : g (node (L - 1)) = cEnd s := by
        dsimp [node, cEnd]
        rw [dite_eq_left hLsub, dite_eq_left hs]
      have hsum_range : ∑ x ∈ C, (g x - x) = ∑ t ∈ Finset.range L, (g (node t) - node t) := by
        symm
        refine Finset.sum_bij (fun t _ => node t)
          (fun t ht => (hnode_mem t (Finset.mem_range.mp ht)).1)
          (fun t₁ ht₁ t₂ ht₂ h => by
            have h1 := (hnode_mem t₁ (Finset.mem_range.mp ht₁)).2
            have h2 := (hnode_mem t₂ (Finset.mem_range.mp ht₂)).2
            rw [← h1, ← h2, h])
          (fun x hx => ⟨cPos x, Finset.mem_range.mpr (hpos_lt x hx), by
            have h := (hex_pos s hs (cPos x) (hpos_lt x hx)).choose_spec.2 x ⟨hx, rfl⟩
            dsimp [node]; rw [dite_eq_left (hpos_lt x hx)]; exact h.symm⟩)
          (fun _ _ => rfl)
      rw [hsum_range]
      have hmono : ∀ r : ℕ, 1 ≤ r → r ≤ L →
          s ≤ g (node (r - 1)) ∧ ∑ t ∈ Finset.range r, (g (node t) - node t) = g (node (r - 1)) - s := by
        intro r hr1 hrL
        induction r with
        | zero => omega
        | succ r ih =>
          cases r with
          | zero =>
            simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, hnode_0]
            have hlt : s < g s := (Finset.mem_filter.mp (hM_sub_Active hs)).2
            exact ⟨hlt.le, trivial⟩
          | succ r =>
            have ⟨hle_prev, hsum_prev⟩ := ih (by omega) (by omega)
            rw [Finset.sum_range_succ, hsum_prev]
            have hstep_eq : node (r + 1) = g (node r) := hnode_succ r (by omega)
            have hlt_cur : node (r + 1) < g (node (r + 1)) :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (hnode_mem (r + 1) (by omega)).1).1).2
            simp only [Nat.add_sub_cancel] at hle_prev ⊢
            rw [← hstep_eq] at hle_prev ⊢
            exact ⟨by omega, by omega⟩
      have ⟨_, htot⟩ := hmono L hL le_rfl
      rw [htot, hnode_last]
    exact ⟨hL, hpos_lt, hex_pos s hs, hpos0, hpos_succ, htelesc⟩

def C_chain (k : ℕ) : ℝ :=
  ((k + 2 : ℝ) * (k.factorial : ℝ) * ((k + 1 : ℝ) ^ k) * ((k : ℝ) ^ k) * (2 : ℝ) ^ k)

lemma C_chain_nonneg (k : ℕ) : 0 ≤ C_chain k := by
  unfold C_chain; positivity

/-- §17.2 key bound: for `n ≥ 2`, `k ≥ 1`, `∀ l, 1 ≤ d l`, and `a : Shape n n`:
    (1) if the Fourier coefficient is nonzero then `(U_set a).card ≤ k + 1`, and
    (2) `|ipPerm n (distinctCycleSum n k d) (schurChar n n a)| ≤ C_chain k / n ^ ((U_set a).card - ε)`. -/
lemma ipPerm_distinctCycleSum_bound {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k)
    (d : Fin k → ℕ) (hd : ∀ l, 1 ≤ d l) (a : Shape n n) :
    let r := (U_set a).card
    let eps : ℕ := if n - 1 ∈ V_set a then 1 else 0
    (ipPerm n (distinctCycleSum n k d) (schurChar n n a) ≠ 0 → r ≤ k + 1) ∧
    |ipPerm n (distinctCycleSum n k d) (schurChar n n a)| ≤
      C_chain k / (n : ℝ) ^ (r - eps) := by
  intro r eps
  -- Express ipPerm via Equation (65) and prod_powSumPoly_mul_aPoly
  let Jset : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n).filter (fun j => ∑ l, j l ≤ n)
  let validPairs : Finset ((Fin k → ℕ) × (Fin k → Fin n)) :=
    (Jset ×ˢ (Finset.univ : Finset (Fin k → Fin n))).filter fun jc =>
      let e : Fin n → ℕ := fun c =>
        hookExp n (n - ∑ l, jc.1 l) c + ∑ l ∈ Finset.univ.filter (fun l => jc.2 l = c), jc.1 l
      Function.Injective e ∧ Finset.univ.image e = S_set a
  have hcoeff_eq : ipPerm n (distinctCycleSum n k d) (schurChar n n a) =
      ∑ j ∈ Jset, (∏ l : Fin k, ((j l : ℝ) / (n : ℝ)) ^ (d l) / (j l : ℝ)) *
        ∑ col : Fin k → Fin n,
          (aPoly n (fun c => hookExp n (n - ∑ l, j l) c +
            ∑ l ∈ Finset.univ.filter (fun l => col l = c), j l)).coeff (toFinsupp (mExp a)) := by
    have h65 := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff (toFinsupp (mExp a)))
      (distinctCycleSum_poly_eq (by omega : 1 ≤ n) k d)
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at h65
    have hLHS : (1 / (n.factorial : ℝ)) *
        ∑ σ : G n, (distinctCycleSum n k d σ • (Δpoly n * Ppoly n σ)).coeff (toFinsupp (mExp a)) =
        ipPerm n (distinctCycleSum n k d) (schurChar n n a) := by
      unfold ipPerm schurChar
      rfl
    rw [hLHS] at h65
    rw [h65]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, prod_powSumPoly_mul_aPoly, MvPolynomial.coeff_sum]
  have hweight_le : ∀ j ∈ Jset,
      |∏ l : Fin k, ((j l : ℝ) / (n : ℝ)) ^ (d l) / (j l : ℝ)| ≤ 1 / (n : ℝ) ^ k := by
    intro j hj
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [abs_of_nonneg (Finset.prod_nonneg fun l _ => by positivity)]
    have hterm : ∀ l : Fin k, ((j l : ℝ) / (n : ℝ)) ^ (d l) / (j l : ℝ) ≤ 1 / (n : ℝ) := by
      intro l
      have hjl := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hj).1 l)
      have hjl1 : (1 : ℝ) ≤ j l := by exact_mod_cast hjl.1
      have hjln : (j l : ℝ) ≤ n := by exact_mod_cast hjl.2
      have hratio : (j l : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hjln
      have hd1 : d l = (d l - 1) + 1 := by have := hd l; omega
      rw [hd1, pow_succ]
      have hpow : ((j l : ℝ) / (n : ℝ)) ^ (d l - 1) ≤ 1 := pow_le_one₀ (by positivity) hratio
      have hne : (j l : ℝ) ≠ 0 := by linarith
      calc ((j l : ℝ) / (n : ℝ)) ^ (d l - 1) * ((j l : ℝ) / (n : ℝ)) / (j l : ℝ)
          = ((j l : ℝ) / (n : ℝ)) ^ (d l - 1) * (1 / (n : ℝ)) := by field_simp [hne]
        _ ≤ 1 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 1 / (n : ℝ) := one_mul _
    calc ∏ l : Fin k, ((j l : ℝ) / (n : ℝ)) ^ (d l) / (j l : ℝ)
        ≤ ∏ _l : Fin k, (1 / (n : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun l _ => ?_) (fun l _ => hterm l)
          positivity
      _ = 1 / (n : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
  have habs_le_card : |ipPerm n (distinctCycleSum n k d) (schurChar n n a)| ≤
      (validPairs.card : ℝ) / (n : ℝ) ^ k := by
    rw [hcoeff_eq]
    calc |∑ j ∈ Jset, _|
        ≤ ∑ j ∈ Jset, |(∏ l : Fin k, ((j l : ℝ) / (n : ℝ)) ^ (d l) / (j l : ℝ)) *
            ∑ col : Fin k → Fin n,
              (aPoly n (fun c => hookExp n (n - ∑ l, j l) c +
                ∑ l ∈ Finset.univ.filter (fun l => col l = c), j l)).coeff (toFinsupp (mExp a))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Jset, (1 / (n : ℝ) ^ k) * ∑ col : Fin k → Fin n,
            if Function.Injective (fun c => hookExp n (n - ∑ l, j l) c +
                ∑ l ∈ Finset.univ.filter (fun l => col l = c), j l) ∧
              Finset.univ.image (fun c => hookExp n (n - ∑ l, j l) c +
                ∑ l ∈ Finset.univ.filter (fun l => col l = c), j l) = S_set a
            then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul]
          refine mul_le_mul (hweight_le j hj) ?_ (abs_nonneg _) (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun col _ => abs_coeff_aPoly_mExp_le _ a)
      _ = (validPairs.card : ℝ) / (n : ℝ) ^ k := by
          rw [← Finset.mul_sum, ← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
  -- If validPairs is empty, both conclusions are immediate!
  by_cases hempty : validPairs = ∅
  · have hzero : ipPerm n (distinctCycleSum n k d) (schurChar n n a) = 0 := by
      have hle := habs_le_card
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    refine ⟨fun h => absurd hzero h, ?_⟩
    rw [hzero, abs_zero]
    exact div_nonneg (C_chain_nonneg k) (by positivity)
  -- Otherwise validPairs is nonempty!
  obtain ⟨jc₀, hjc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  -- First prove r ≤ k + 1 from jc₀ ∈ validPairs
  have hr_le : r ≤ k + 1 := by
    obtain ⟨_, hinj0, himg0⟩ := Finset.mem_filter.mp hjc₀
    let e0 : Fin n → ℕ := fun c =>
      hookExp n (n - ∑ l, jc₀.1 l) c + ∑ l ∈ Finset.univ.filter (fun l => jc₀.2 l = c), jc₀.1 l
    let c0 : Fin n := ⟨0, by omega⟩
    let hitCols : Finset (Fin n) := insert c0 (Finset.univ.image jc₀.2)
    have hsub : U_set a ⊆ hitCols.image e0 := by
      intro x hx
      have hxS : x ∈ S_set a := (Finset.mem_filter.mp hx).1
      have hxn : n ≤ x := (Finset.mem_filter.mp hx).2
      rw [← himg0] at hxS
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxS
      refine Finset.mem_image.mpr ⟨c, ?_, rfl⟩
      by_cases hc0 : c = c0
      · rw [hc0]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        have hc_ne : c.1 ≠ 0 := fun h0 => hc0 (Fin.ext h0)
        by_contra hnot
        have hsum0 : ∑ l ∈ Finset.univ.filter (fun l => jc₀.2 l = c), jc₀.1 l = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          exfalso; exact hnot (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, (Finset.mem_filter.mp hl).2⟩)
        dsimp only [e0, hookExp] at hxn
        rw [ite_eq_right hc_ne, hsum0] at hxn
        omega
    calc r = (U_set a).card := rfl
      _ ≤ (hitCols.image e0).card := Finset.card_le_card hsub
      _ ≤ hitCols.card := Finset.card_image_le
      _ ≤ 1 + (Finset.univ.image jc₀.2).card := by
          dsimp [hitCols]; exact (Finset.card_insert_le _ _).trans (by omega)
      _ ≤ 1 + k := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := jc₀.2)
          rw [Finset.card_univ, Fintype.card_fin] at this; omega
      _ = k + 1 := by omega
  refine ⟨fun _ => hr_le, ?_⟩
  -- Now prove validPairs.card ≤ C_chain k * n ^ (k - (r - eps))
  set q := r - eps
  set TailS : Finset ℕ := (S_set a) \ (Finset.range (n - 1))
  have hTailS_card : TailS.card = r + 1 - eps := by
    by_cases hn1 : n - 1 ∈ V_set a
    · have heps1 : eps = 1 := ite_eq_left hn1
      have hnotS : n - 1 ∉ S_set a := (Finset.mem_sdiff.mp hn1).2
      have hTail_eq : TailS = U_set a := by
        ext x; simp only [TailS, Finset.mem_sdiff, Finset.mem_range, U_set, Finset.mem_filter]
        constructor
        · rintro ⟨hxS, hge⟩
          refine ⟨hxS, ?_⟩
          by_contra hlt
          have : x = n - 1 := by omega
          exact hnotS (this ▸ hxS)
        · rintro ⟨hxS, hge⟩; exact ⟨hxS, by omega⟩
      rw [hTail_eq, heps1]; omega
    · have heps0 : eps = 0 := ite_eq_right hn1
      have hinS : n - 1 ∈ S_set a := by
        by_contra hnotS
        exact hn1 (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hnotS⟩)
      have hTail_eq : TailS = insert (n - 1) (U_set a) := by
        ext x; simp only [TailS, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, U_set, Finset.mem_filter]
        constructor
        · rintro ⟨hxS, hge⟩
          by_cases hxn : n ≤ x
          · exact Or.inr ⟨hxS, hxn⟩
          · exact Or.inl (by omega)
        · rintro (rfl | ⟨hxS, hge⟩)
          · exact ⟨hinS, by omega⟩
          · exact ⟨hxS, by omega⟩
      have hnotU : n - 1 ∉ U_set a := fun h => by have := (Finset.mem_filter.mp h).2; omega
      rw [hTail_eq, Finset.card_insert_of_notMem hnotU, heps0]; omega
  -- Construct an injection from validPairs into a product type of bounded cardinality
  let M_fixed : Finset ℕ := (Finset.range (n - 1)) \ S_set a
  have hM_fixed_card : M_fixed.card = q := by
    have hMeq : M_fixed = (V_set a).erase (n - 1) := by
      ext x; simp only [M_fixed, V_set, Finset.mem_sdiff, Finset.mem_range, Finset.mem_erase]
      by_cases hx : x ∈ S_set a <;> simp [hx]
      omega
    rw [hMeq]
    by_cases hn1 : n - 1 ∈ V_set a
    · rw [Finset.card_erase_of_mem hn1, card_V_set_eq_U_set]
      have : eps = 1 := ite_eq_left hn1
      dsimp [q, r]; omega
    · rw [Finset.erase_eq_of_notMem hn1, card_V_set_eq_U_set]
      have : eps = 0 := ite_eq_right hn1
      dsimp [q, r]; omega
  -- Check q ≤ k from any valid pair (specifically jc₀)
  have hq_le_k : q ≤ k := by
    obtain ⟨_, hinj0, himg0⟩ := Finset.mem_filter.mp hjc₀
    let e0 : Fin n → ℕ := fun c =>
      hookExp n (n - ∑ l, jc₀.1 l) c + ∑ l ∈ Finset.univ.filter (fun l => jc₀.2 l = c), jc₀.1 l
    have hM_sub : M_fixed ⊆ (Finset.univ.image jc₀.2).image (fun c : Fin n => n - 1 - c.1) := by
      intro x hx
      have hxm : x < n - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
      have hxnotS : x ∉ S_set a := (Finset.mem_sdiff.mp hx).2
      let c : Fin n := ⟨n - 1 - x, by omega⟩
      have hc_ne : c.1 ≠ 0 := by dsimp [c]; omega
      have hce : c ∈ Finset.univ.image jc₀.2 := by
        by_contra hnot
        have hsum0 : ∑ l ∈ Finset.univ.filter (fun l => jc₀.2 l = c), jc₀.1 l = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          exfalso; exact hnot (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, (Finset.mem_filter.mp hl).2⟩)
        have hec : e0 c = x := by
          dsimp [e0, hookExp, c]; rw [ite_eq_right hc_ne, hsum0]; omega
        have hxS : x ∈ S_set a := by rw [← himg0, ← hec]; exact Finset.mem_image_of_mem e0 (Finset.mem_univ c)
        exact hxnotS hxS
      exact Finset.mem_image.mpr ⟨c, hce, by dsimp [c]; omega⟩
    calc q = M_fixed.card := hM_fixed_card.symm
      _ ≤ ((Finset.univ.image jc₀.2).image (fun c : Fin n => n - 1 - c.1)).card := Finset.card_le_card hM_sub
      _ ≤ (Finset.univ.image jc₀.2).card := Finset.card_image_le
      _ ≤ k := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := jc₀.2)
          rw [Finset.card_univ, Fintype.card_fin] at this; exact this
  -- Fix order embedding of M_fixed : Fin q ↪o ℕ
  let embM : Fin q ↪o ℕ := M_fixed.orderEmbOfFin hM_fixed_card
  -- For each valid pair jc, define its skeleton + free j-values
  -- Target type: (end0 : TailS) × (π : Equiv.Perm (Fin q)) × (part : Fin k → Option (Fin q)) ×
  --              (stepIdx : Fin k → Fin k) × (jFree : Fin (k - q) → Fin (n + 1))
  -- Wait: for a given `part`, we define the canonical subset `Free(part) ⊆ Fin k` of size `k - q`
  -- (or even simpler: use `Σ part : { p : Fin k → Option (Fin q) // ∀ u, ∃ l, p l = some u }`,
  --  and record `j` on `Free(part)`! Every `Free(part)` has card `k - q`!)
  let ValidPart := { p : Fin k → Option (Fin q) // ∀ u : Fin q, ∃ l : Fin k, p l = some u }
  let minIdx (p : ValidPart) (u : Fin q) : Fin k :=
    (Finset.univ.filter fun l : Fin k => p.1 l = some u).min'
      (by obtain ⟨l, hl⟩ := p.2 u; exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩)
  have hminIdx_mem : ∀ (p : ValidPart) (u : Fin q), p.1 (minIdx p u) = some u := fun p u => by
    dsimp only [minIdx]
    exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun l : Fin k => p.1 l = some u) _)).2
  have hminIdx_inj : ∀ p : ValidPart, Function.Injective (minIdx p) := fun p u₁ u₂ h => by
    have h1 := hminIdx_mem p u₁
    have h2 := hminIdx_mem p u₂
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  let FreeSet (p : ValidPart) : Finset (Fin k) :=
    Finset.univ \ (Finset.univ.image (minIdx p))
  have hFreeSet_card : ∀ p : ValidPart, (FreeSet p).card = k - q := fun p => by
    dsimp [FreeSet]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ (hminIdx_inj p), Finset.card_univ, Fintype.card_fin]
  let Target :=
    (TailS) × (Equiv.Perm (Fin q)) × (Σ p : ValidPart, (FreeSet p → Fin (n + 1))) × (Fin k → Fin k)
  -- Helper: given jc ∈ validPairs, build its image in Target and prove injectivity!
  have hbuild : ∀ jc ∈ validPairs,
      let e : Fin n → ℕ := fun c =>
        hookExp n (n - ∑ l, jc.1 l) c + ∑ l ∈ Finset.univ.filter (fun l => jc.2 l = c), jc.1 l
      let g : ℕ → ℕ := fun x =>
        if hx : x < n - 1 then e ⟨n - 1 - x, by omega⟩ else 0
      (e ⟨0, by omega⟩ ∈ TailS) ∧
      (∀ x < n - 1, x ≤ g x) ∧
      (Set.InjOn g (Finset.range (n - 1))) ∧
      ((Finset.range (n - 1)) \ ((Finset.range (n - 1)).image g) = M_fixed) ∧
      (((Finset.range (n - 1)).image g) \ (Finset.range (n - 1)) = TailS.erase (e ⟨0, by omega⟩)) := by
    intro jc hjc e g
    obtain ⟨hprod, hinj, himg⟩ := Finset.mem_filter.mp hjc
    have he0_ge : n - 1 ≤ e ⟨0, by omega⟩ := by
      dsimp [e, hookExp]; simp; omega
    have he0_S : e ⟨0, by omega⟩ ∈ S_set a := by
      rw [← himg]; exact Finset.mem_image_of_mem e (Finset.mem_univ _)
    have he0_Tail : e ⟨0, by omega⟩ ∈ TailS :=
      Finset.mem_sdiff.mpr ⟨he0_S, fun h => by have := Finset.mem_range.mp h; omega⟩
    have hg_ge : ∀ x < n - 1, x ≤ g x := by
      intro x hx
      dsimp [g, e, hookExp]
      rw [ite_eq_left hx]
      have hne : n - 1 - x ≠ 0 := by omega
      rw [ite_eq_right hne]; omega
    have hg_inj : Set.InjOn g (Finset.range (n - 1)) := by
      intro x₁ hx₁ x₂ hx₂ h12
      have h1 : x₁ < n - 1 := Finset.mem_range.mp hx₁
      have h2 : x₂ < n - 1 := Finset.mem_range.mp hx₂
      dsimp [g] at h12
      rw [ite_eq_left h1, ite_eq_left h2] at h12
      have hfin := congrArg Fin.val (hinj h12)
      dsimp at hfin; omega
    have hg_img : (Finset.range (n - 1)).image g = (S_set a).erase (e ⟨0, by omega⟩) := by
      rw [← himg]
      ext y
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        dsimp [g]; rw [ite_eq_left hx]
        refine ⟨fun h => ?_, ⟨n - 1 - x, by omega⟩, rfl⟩
        have hfin := congrArg Fin.val (hinj h)
        dsimp at hfin; omega
      · rintro ⟨hne, c, rfl⟩
        have hc0 : c.1 ≠ 0 := fun h0 => hne (congrArg e (Fin.ext h0))
        refine ⟨n - 1 - c.1, by omega, ?_⟩
        dsimp [g]; rw [ite_eq_left (by omega : n - 1 - c.1 < n - 1)]
        congr 1; exact Fin.ext (by dsimp; omega)
    have hM_eq : (Finset.range (n - 1)) \ ((Finset.range (n - 1)).image g) = M_fixed := by
      rw [hg_img]
      ext x; simp only [M_fixed, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨hx, hnot⟩
        exact ⟨hx, fun hxS => hnot ⟨by omega, hxS⟩⟩
      · rintro ⟨hx, hnotS⟩
        exact ⟨hx, fun h => hnotS h.2⟩
    have hT_eq : ((Finset.range (n - 1)).image g) \ (Finset.range (n - 1)) = TailS.erase (e ⟨0, by omega⟩) := by
      rw [hg_img]
      ext x; simp only [TailS, Finset.mem_sdiff, Finset.mem_erase]
      tauto
    exact ⟨he0_Tail, hg_ge, hg_inj, hM_eq, hT_eq⟩
  -- For each jc ∈ validPairs, build its Target element via chain_decomp
  have hmap_ex : ∀ jc (hjc : jc ∈ validPairs),
      let e : Fin n → ℕ := fun c =>
        hookExp n (n - ∑ l, jc.1 l) c + ∑ l ∈ Finset.univ.filter (fun l => jc.2 l = c), jc.1 l
      let g : ℕ → ℕ := fun x =>
        if hx : x < n - 1 then e ⟨n - 1 - x, by omega⟩ else 0
      ∃ (y : Target),
        y.1.1 = e ⟨0, by omega⟩ ∧
        let T_end := TailS.erase y.1.1
        have hTcard : T_end.card = q := by
          rw [Finset.card_erase_of_mem y.1.2, hTailS_card]; dsimp [q]; omega
        let embT : Fin q ↪o ℕ := T_end.orderEmbOfFin hTcard
        let p := y.2.2.1.1
        let jf := y.2.2.1.2
        let st := y.2.2.2
        (∀ l : FreeSet p, (jf l).1 = jc.1 l.1) ∧
        (∀ u : Fin q, ∑ l ∈ Finset.univ.filter (fun l => p.1 l = some u), jc.1 l =
          embT (y.2.1 u) - embM u) ∧
        (∀ l : Fin k, p.1 l = none ↔ jc.2 l = ⟨0, by omega⟩) ∧
        (∀ u : Fin q, ∀ s : Fin k,
          ∀ l : Fin k, p.1 l = some u → st l = s →
            n - 1 - (jc.2 l).1 =
              embM u + ∑ t ∈ Finset.range s.1,
                ∑ l' ∈ Finset.univ.filter (fun l' => p.1 l' = some u ∧ (st l').1 = t), jc.1 l') := by
    intro jc hjc e g
    obtain ⟨he0_Tail, hg_ge, hg_inj, hM_eq, hT_eq⟩ := hbuild jc hjc
    obtain ⟨hprod, hinj, himg⟩ := Finset.mem_filter.mp hjc
    have hJ : jc.1 ∈ Jset := (Finset.mem_product.mp hprod).1
    have hcd := chain_decomp g hg_ge hg_inj
    obtain ⟨_, cStart, cPos, cEnd, hcStart_mem, _, hcPos_uniq, hcEnd_mem, hcEnd_inj, hchains⟩ := hcd
    set Active := (Finset.range (n - 1)).filter (fun x => x < g x)
    set T_end := TailS.erase (e ⟨0, by omega⟩)
    have hTcard : T_end.card = q := by
      rw [Finset.card_erase_of_mem he0_Tail, hTailS_card]; dsimp [q]; omega
    let embT : Fin q ↪o ℕ := T_end.orderEmbOfFin hTcard
    -- Map each u : Fin q to the index in Fin q of cEnd (embM u) ∈ T_end
    have hcEnd_T : ∀ u : Fin q, cEnd (embM u) ∈ T_end := fun u => by
      have hm : embM u ∈ M_fixed := Finset.orderEmbOfFin_mem M_fixed hM_fixed_card u
      have := hcEnd_mem (embM u) (hM_eq.symm ▸ hm)
      rwa [hT_eq] at this
    have hpi_ex : ∀ u : Fin q, ∃ v : Fin q, embT v = cEnd (embM u) := fun u => by
      have hmem : cEnd (embM u) ∈ Set.range embT := by
        rw [Finset.range_orderEmbOfFin]; exact hcEnd_T u
      exact hmem
    let piFun : Fin q → Fin q := fun u => (hpi_ex u).choose
    have hpi_eq : ∀ u : Fin q, embT (piFun u) = cEnd (embM u) := fun u => (hpi_ex u).choose_spec
    have hpi_inj : Function.Injective piFun := fun u₁ u₂ h => by
      have h1 := hpi_eq u₁; have h2 := hpi_eq u₂; rw [h] at h1
      have hm1 : embM u₁ ∈ (Finset.range (n - 1)) \ ((Finset.range (n - 1)).image g) :=
        hM_eq.symm ▸ Finset.orderEmbOfFin_mem M_fixed hM_fixed_card u₁
      have hm2 : embM u₂ ∈ (Finset.range (n - 1)) \ ((Finset.range (n - 1)).image g) :=
        hM_eq.symm ▸ Finset.orderEmbOfFin_mem M_fixed hM_fixed_card u₂
      exact embM.injective (hcEnd_inj hm1 hm2 (h1.symm.trans h2))
    let π : Equiv.Perm (Fin q) := Equiv.ofBijective piFun ((Finite.injective_iff_bijective).mp hpi_inj)
    -- Every l : Fin k with jc.2 l ≠ 0 has x(l) = n - 1 - (jc.2 l).1 ∈ Active!
    have hl_active : ∀ l : Fin k, jc.2 l ≠ ⟨0, by omega⟩ → n - 1 - (jc.2 l).1 ∈ Active := by
      intro l hl0
      have hcpos : 1 ≤ (jc.2 l).1 := by
        have : (jc.2 l).1 ≠ 0 := fun h => hl0 (Fin.ext h); omega
      have hxm : n - 1 - (jc.2 l).1 < n - 1 := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxm, ?_⟩
      dsimp [g, e, hookExp]
      rw [ite_eq_left hxm]
      have hce : (⟨n - 1 - (n - 1 - (jc.2 l).1), by omega⟩ : Fin n) = jc.2 l :=
        Fin.ext (by dsimp; omega)
      have hne0 : (⟨n - 1 - (n - 1 - (jc.2 l).1), by omega⟩ : Fin n).1 ≠ 0 := by
        rw [hce]; omega
      rw [ite_eq_right hne0, hce]
      have hjl1 : 1 ≤ jc.1 l := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hJ).1 l)).1
      have hle_sum : jc.1 l ≤ ∑ l' ∈ Finset.univ.filter (fun l' => jc.2 l' = jc.2 l), jc.1 l' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ l, rfl⟩)
      omega
    -- Conversely, every x ∈ Active is hit by some l : Fin k with jc.2 l = ⟨n - 1 - x, _⟩!
    have hactive_hit : ∀ x (hx : x ∈ Active), ∃ l : Fin k, jc.2 l = ⟨n - 1 - x, by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1; omega⟩ := by
      intro x hx
      have hxm : x < n - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hxlt : x < g x := (Finset.mem_filter.mp hx).2
      dsimp [g, e, hookExp] at hxlt
      rw [ite_eq_left hxm] at hxlt
      have hne0 : n - 1 - x ≠ 0 := by omega
      rw [ite_eq_right hne0] at hxlt
      by_contra hnone
      push Not at hnone
      have hsum0 : ∑ l ∈ Finset.univ.filter (fun l => jc.2 l = ⟨n - 1 - x, by omega⟩), jc.1 l = 0 := by
        refine Finset.sum_eq_zero fun l hl => absurd (Finset.mem_filter.mp hl).2 (hnone l)
      rw [hsum0] at hxlt; omega
    -- Define part : ValidPart
    have hu_of_active : ∀ x ∈ Active, ∃ u : Fin q, embM u = cStart x := fun x hx => by
      have hm := hcStart_mem x hx
      rw [hM_eq, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin M_fixed hM_fixed_card] at hm
      exact hm
    let partFun : Fin k → Option (Fin q) := fun l =>
      if hl0 : jc.2 l = ⟨0, by omega⟩ then none
      else some (hu_of_active (n - 1 - (jc.2 l).1) (hl_active l hl0)).choose
    have hpart_surj : ∀ u : Fin q, ∃ l : Fin k, partFun l = some u := by
      intro u
      have hm : embM u ∈ (Finset.range (n - 1)) \ ((Finset.range (n - 1)).image g) :=
        hM_eq.symm ▸ Finset.orderEmbOfFin_mem M_fixed hM_fixed_card u
      obtain ⟨hLpos, _, hex0, hpos0, _, _⟩ := hchains (embM u) hm
      obtain ⟨x, hxC, hx0⟩ := (hex0 0 hLpos).exists
      have hxA : x ∈ Active := (Finset.mem_filter.mp hxC).1
      have hxs : cStart x = embM u := (Finset.mem_filter.mp hxC).2
      have hxm : x < n - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hxA).1
      obtain ⟨l, hl⟩ := hactive_hit x hxA
      have hl0 : jc.2 l ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val (hl.symm.trans h); dsimp at this; omega
      refine ⟨l, ?_⟩
      dsimp [partFun]; rw [dite_eq_right hl0]
      congr 1
      have hxl : n - 1 - (jc.2 l).1 = x := by rw [hl]; dsimp; omega
      have hch := (hu_of_active (n - 1 - (jc.2 l).1) (hl_active l hl0)).choose_spec
      exact embM.injective (hch.trans (by rw [hxl, hxs]))
    let p : ValidPart := ⟨partFun, hpart_surj⟩
    -- Note every x ∈ Active has cPos x < k because Active.card ≤ k!
    have hActive_card_le : Active.card ≤ k := by
      have hsub : Active ⊆ Finset.univ.image (fun l : Fin k => n - 1 - (jc.2 l).1) := by
        intro x hx
        have hxm : x < n - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        obtain ⟨l, hl⟩ := hactive_hit x hx
        exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, by rw [hl]; dsimp; omega⟩
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
    let st : Fin k → Fin k := fun l =>
      if hl0 : jc.2 l = ⟨0, by omega⟩ then ⟨0, hk⟩
      else ⟨cPos (n - 1 - (jc.2 l).1), by
        have hxA := hl_active l hl0
        have hm := hcStart_mem _ hxA
        have hltL := (hchains _ hm).2.1 _ (Finset.mem_filter.mpr ⟨hxA, rfl⟩)
        have hleA : (Active.filter (fun y => cStart y = cStart (n - 1 - (jc.2 l).1))).card ≤ Active.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        omega⟩
    let jf : FreeSet p → Fin (n + 1) := fun l =>
      ⟨jc.1 l.1, by
        have h := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hJ).1 l.1)).2
        omega⟩
    refine ⟨(⟨e ⟨0, by omega⟩, he0_Tail⟩, π, ⟨p, jf⟩, st), rfl, fun l => rfl, ?_, ?_, ?_⟩
    · -- Sum of jc.1 l over chain u equals embT (π u) - embM u
      intro u
      have hm : embM u ∈ (Finset.range (n - 1)) \ ((Finset.range (n - 1)).image g) :=
        hM_eq.symm ▸ Finset.orderEmbOfFin_mem M_fixed hM_fixed_card u
      have htel := (hchains (embM u) hm).2.2.2.2.2
      have hpi_u : embT (π u) = cEnd (embM u) := hpi_eq u
      rw [hpi_u, ← htel]
      -- Each x ∈ Chain (embM u) has g x - x = ∑_{l : jc.2 l = c(x)} jc.1 l
      have hgx_sub : ∀ x (hx : x ∈ Active.filter (fun x => cStart x = embM u)),
          g x - x = ∑ l ∈ Finset.univ.filter (fun l => jc.2 l = ⟨n - 1 - x, by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; omega⟩), jc.1 l := by
        intro x hx
        have hxm : x < n - 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        dsimp [g, e, hookExp]
        rw [ite_eq_left hxm]
        have hne0 : n - 1 - x ≠ 0 := by omega
        rw [ite_eq_right hne0]; omega
      have hchain_sum : ∑ x ∈ Active.filter (fun x => cStart x = embM u), (g x - x) =
          ∑ x ∈ Active.filter (fun x => cStart x = embM u),
            ∑ l ∈ Finset.univ.filter (fun l => p.1 l = some u ∧ n - 1 - (jc.2 l).1 = x), jc.1 l := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hgx_sub x hx]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        have hxm : x < n - 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have hxs : cStart x = embM u := (Finset.mem_filter.mp hx).2
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hl
          have hl0 : jc.2 l ≠ ⟨0, by omega⟩ := fun h => by
            have := congrArg Fin.val (hl.symm.trans h); dsimp at this; omega
          have hxl : n - 1 - (jc.2 l).1 = x := by rw [hl]; dsimp; omega
          refine ⟨?_, hxl⟩
          dsimp [p, partFun]; rw [dite_eq_right hl0]; congr 1
          have hch := (hu_of_active (n - 1 - (jc.2 l).1) (hl_active l hl0)).choose_spec
          exact embM.injective (hch.trans (by rw [hxl, hxs]))
        · rintro ⟨hp, hxl⟩
          have hl0 : jc.2 l ≠ ⟨0, by omega⟩ := by
            intro h; dsimp [p, partFun] at hp; rw [dite_eq_left h] at hp; cases hp
          have hlt_n : (jc.2 l).1 < n := (jc.2 l).2
          have hpos_l : 1 ≤ (jc.2 l).1 := by
            have : (jc.2 l).1 ≠ 0 := fun h => hl0 (Fin.ext h); omega
          exact Fin.ext (by dsimp; omega)
      rw [hchain_sum]
      conv_rhs => arg 2; ext x; rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hp : p.1 l = some u
      · rw [ite_eq_left hp]
        have hl0 : jc.2 l ≠ ⟨0, by omega⟩ := fun h => by
          dsimp [p, partFun] at hp; rw [dite_eq_left h] at hp; cases hp
        have hxl_mem : n - 1 - (jc.2 l).1 ∈ Active.filter (fun x => cStart x = embM u) := by
          refine Finset.mem_filter.mpr ⟨hl_active l hl0, ?_⟩
          dsimp [p, partFun] at hp; rw [dite_eq_right hl0] at hp
          have hu_eq := Option.some.inj hp
          have hch := (hu_of_active (n - 1 - (jc.2 l).1) (hl_active l hl0)).choose_spec
          rw [hu_eq] at hch; exact hch.symm
        symm
        rw [Finset.sum_eq_single (n - 1 - (jc.2 l).1)]
        · simp [hp]
        · intro x _ hne; simp [hne.symm]
        · intro h; exact absurd hxl_mem h
      · rw [ite_eq_right hp]
        symm
        refine Finset.sum_eq_zero fun x _ => by simp [hp]
    · -- p.1 l = none ↔ jc.2 l = 0
      intro l
      dsimp [p, partFun]
      by_cases hl0 : jc.2 l = ⟨0, by omega⟩
      · simp [hl0]
      · simp [hl0]
    · -- Position along chain u reconstructed by summing steps 0 .. s-1
      intro u s l hpl hstl
      have hl0 : jc.2 l ≠ ⟨0, by omega⟩ := fun h => by
        dsimp [p, partFun] at hpl; rw [dite_eq_left h] at hpl; cases hpl
      have hxm_A : n - 1 - (jc.2 l).1 ∈ Active := hl_active l hl0
      have hcstart_l : cStart (n - 1 - (jc.2 l).1) = embM u := by
        dsimp [p, partFun] at hpl; rw [dite_eq_right hl0] at hpl
        have hch := (hu_of_active (n - 1 - (jc.2 l).1) hxm_A).choose_spec
        rw [Option.some.inj hpl] at hch; exact hch.symm
      have hcpos_l : cPos (n - 1 - (jc.2 l).1) = s.1 := by
        have := congrArg Fin.val hstl
        dsimp [st] at this; rw [dite_eq_right hl0] at this; exact this
      have hm : embM u ∈ (Finset.range (n - 1)) \ ((Finset.range (n - 1)).image g) :=
        hM_eq.symm ▸ Finset.orderEmbOfFin_mem M_fixed hM_fixed_card u
      obtain ⟨hLpos, hpos_lt, hex_pos, hpos0, hpos_succ, _⟩ := hchains (embM u) hm
      set C := Active.filter (fun x => cStart x = embM u)
      have hx_in_C : n - 1 - (jc.2 l).1 ∈ C := Finset.mem_filter.mpr ⟨hxm_A, hcstart_l⟩
      have hs_lt : s.1 < C.card := by rw [← hcpos_l]; exact hpos_lt _ hx_in_C
      -- Prove by induction on t ≤ s.1 that the unique node x_t ∈ C with cPos x_t = t equals embM u + ∑_{i<t} step_i
      have hstep_sum : ∀ t < C.card, ∀ x ∈ C, cPos x = t →
          g x = x + ∑ l' ∈ Finset.univ.filter (fun l' => p.1 l' = some u ∧ (st l').1 = t), jc.1 l' := by
        intro t _ x hx hxt
        have hxA : x ∈ Active := (Finset.mem_filter.mp hx).1
        have hxm : x < n - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hxA).1
        have hxs : cStart x = embM u := (Finset.mem_filter.mp hx).2
        dsimp [g, e, hookExp]
        rw [ite_eq_left hxm]
        have hne0 : n - 1 - x ≠ 0 := by omega
        rw [ite_eq_right hne0]
        have hrew : n - 1 - (n - 1 - x) = x := by omega
        rw [hrew, zero_add]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext l'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hl'
          have hl'0 : jc.2 l' ≠ ⟨0, by omega⟩ := fun h => by
            have := congrArg Fin.val (hl'.symm.trans h); dsimp at this; omega
          have hxl' : n - 1 - (jc.2 l').1 = x := by rw [hl']; dsimp; omega
          refine ⟨?_, ?_⟩
          · dsimp [p, partFun]; rw [dite_eq_right hl'0]; congr 1
            have hch := (hu_of_active (n - 1 - (jc.2 l').1) (hl_active l' hl'0)).choose_spec
            exact embM.injective (hch.trans (by rw [hxl', hxs]))
          · dsimp [st]; rw [dite_eq_right hl'0]; exact (congrArg cPos hxl').trans hxt
        · rintro ⟨hp', hst'⟩
          have hl'0 : jc.2 l' ≠ ⟨0, by omega⟩ := fun h => by
            dsimp [p, partFun] at hp'; rw [dite_eq_left h] at hp'; cases hp'
          have hA' : n - 1 - (jc.2 l').1 ∈ Active := hl_active l' hl'0
          have hs' : cStart (n - 1 - (jc.2 l').1) = embM u := by
            dsimp [p, partFun] at hp'; rw [dite_eq_right hl'0] at hp'
            have hch := (hu_of_active (n - 1 - (jc.2 l').1) hA').choose_spec
            rw [Option.some.inj hp'] at hch; exact hch.symm
          have hp_eq : cPos (n - 1 - (jc.2 l').1) = t := by
            dsimp [st] at hst'; rw [dite_eq_right hl'0] at hst'; exact hst'
          have hxeq : n - 1 - (jc.2 l').1 = x :=
            hcPos_uniq _ hA' x hxA (hs'.trans hxs.symm) (hp_eq.trans hxt.symm)
          have hlt' : (jc.2 l').1 < n := (jc.2 l').2
          have hpos' : 1 ≤ (jc.2 l').1 := by
            have : (jc.2 l').1 ≠ 0 := fun h => hl'0 (Fin.ext h); omega
          exact Fin.ext (by dsimp; omega)
      have hind : ∀ t : ℕ, t < C.card → ∀ x ∈ C, cPos x = t →
          x = embM u + ∑ i ∈ Finset.range t,
            ∑ l' ∈ Finset.univ.filter (fun l' => p.1 l' = some u ∧ (st l').1 = i), jc.1 l' := by
        intro t
        induction t with
        | zero =>
          intro _ x hx hx0
          simp only [Finset.range_zero, Finset.sum_empty, add_zero]
          exact hpos0 x hx hx0
        | succ t ih =>
          intro ht x hx hxt
          obtain ⟨xprev, hxprev, hxprev_p⟩ := (hex_pos t (by omega)).exists
          have hstep := hpos_succ xprev hxprev x hx (by rw [hxt, hxprev_p])
          rw [hstep, hstep_sum t (by omega) xprev hxprev hxprev_p, ih (by omega) xprev hxprev hxprev_p,
            Finset.sum_range_succ, add_assoc]
      exact hind s.1 hs_lt _ hx_in_C hcpos_l
  -- Define the map validPairs → Target and prove injectivity!
  let enc : { jc // jc ∈ validPairs } → Target := fun jc => (hmap_ex jc.1 jc.2).choose
  have henc_inj : Function.Injective enc := by
    intro jc₁ jc₂ heq
    have hs₁ := (hmap_ex jc₁.1 jc₁.2).choose_spec
    have hs₂ := (hmap_ex jc₂.1 jc₂.2).choose_spec
    revert hs₁ hs₂ heq
    dsimp only [enc]
    generalize (hmap_ex jc₁.1 jc₁.2).choose = y
    generalize (hmap_ex jc₂.1 jc₂.2).choose = y₂
    rintro rfl hs₁ hs₂
    -- Reconstruct jc₁.1 = jc₂.1 first
    have hj_eq : jc₁.1.1 = jc₂.1.1 := by
      funext l
      set p := y.2.2.1.1
      by_cases hl : l ∈ FreeSet p
      · exact (hs₁.2.1 ⟨l, hl⟩).symm.trans (hs₂.2.1 ⟨l, hl⟩)
      · -- l ∉ FreeSet p means l = minIdx p u for some u : Fin q
        have hmem_img : l ∈ Finset.univ.image (minIdx p) := by
          by_contra hnot
          exact hl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hnot⟩)
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem_img
        have htot_eq : ∑ l' ∈ Finset.univ.filter (fun l' => p.1 l' = some u), jc₁.1.1 l' =
            ∑ l' ∈ Finset.univ.filter (fun l' => p.1 l' = some u), jc₂.1.1 l' :=
          (hs₁.2.2.1 u).trans (hs₂.2.2.1 u).symm
        have hl_mem : l ∈ Finset.univ.filter (fun l' => p.1 l' = some u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ l, by rw [← hu]; exact hminIdx_mem p u⟩
        rw [← Finset.add_sum_erase _ _ hl_mem, ← Finset.add_sum_erase _ _ hl_mem] at htot_eq
        have hrest_eq : ∑ l' ∈ (Finset.univ.filter (fun l' => p.1 l' = some u)).erase l, jc₁.1.1 l' =
            ∑ l' ∈ (Finset.univ.filter (fun l' => p.1 l' = some u)).erase l, jc₂.1.1 l' := by
          refine Finset.sum_congr rfl fun l' hl' => ?_
          have hl'_ne : l' ≠ l := (Finset.mem_erase.mp hl').1
          have hl'_p : p.1 l' = some u := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl')).2
          have hl'_free : l' ∈ FreeSet p := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ l', ?_⟩
            intro hmem
            obtain ⟨u', _, hu'⟩ := Finset.mem_image.mp hmem
            have hu_eq : u' = u := by
              have h1 := hminIdx_mem p u'
              rw [hu', hl'_p] at h1; exact Option.some.inj h1.symm
            exact hl'_ne (hu'.symm.trans (by rw [hu_eq, hu]))
          exact (hs₁.2.1 ⟨l', hl'_free⟩).symm.trans (hs₂.2.1 ⟨l', hl'_free⟩)
        omega
    -- Now reconstruct jc₁.2 = jc₂.2!
    have hcol_eq : jc₁.1.2 = jc₂.1.2 := by
      funext l
      set p := y.2.2.1.1
      cases hpl : p.1 l with
      | none =>
        rw [(hs₁.2.2.2.1 l).mp hpl, (hs₂.2.2.2.1 l).mp hpl]
      | some u =>
        have h1 := hs₁.2.2.2.2 u (y.2.2.2 l) l hpl rfl
        have h2 := hs₂.2.2.2.2 u (y.2.2.2 l) l hpl rfl
        rw [hj_eq] at h1
        have h12 : n - 1 - (jc₁.1.2 l).1 = n - 1 - (jc₂.1.2 l).1 := h1.trans h2.symm
        have hlt1 : (jc₁.1.2 l).1 < n := (jc₁.1.2 l).2
        have hlt2 : (jc₂.1.2 l).1 < n := (jc₂.1.2 l).2
        exact Fin.ext (by omega)
    exact Subtype.ext (Prod.ext hj_eq hcol_eq)
  -- Bound validPairs.card ≤ Fintype.card Target ≤ C_chain k * n ^ (k - q)
  have hcard_le : validPairs.card ≤ Fintype.card Target := by
    have := Fintype.card_le_of_injective enc henc_inj
    simpa [Fintype.card_coe] using this
  have hcard_target : (Fintype.card Target : ℝ) ≤ C_chain k * (n : ℝ) ^ (k - q) := by
    have hT_bd : (Fintype.card TailS : ℝ) ≤ (k : ℝ) + 2 := by
      rw [Fintype.card_coe, hTailS_card]
      exact_mod_cast (show r + 1 - eps ≤ k + 2 by omega)
    have hperm_bd : (Fintype.card (Equiv.Perm (Fin q)) : ℝ) ≤ (k.factorial : ℝ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact_mod_cast Nat.factorial_le hq_le_k
    have hpart_bd : (Fintype.card ValidPart : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
      have hle1 : Fintype.card ValidPart ≤ Fintype.card (Fin k → Option (Fin q)) :=
        Fintype.card_subtype_le _
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at hle1
      have hle2 : (q + 1) ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      exact_mod_cast hle1.trans hle2
    have hsigma_bd : (Fintype.card (Σ p : ValidPart, (FreeSet p → Fin (n + 1))) : ℝ) ≤
        ((k : ℝ) + 1) ^ k * ((2 : ℝ) ^ k * (n : ℝ) ^ (k - q)) := by
      rw [Fintype.card_sigma]
      have hfiber : ∀ p : ValidPart, Fintype.card (FreeSet p → Fin (n + 1)) = (n + 1) ^ (k - q) := fun p => by
        rw [Fintype.card_fun, Fintype.card_coe, hFreeSet_card p, Fintype.card_fin]
      simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_add, Nat.cast_one]
      have hn1_le : ((n : ℝ) + 1) ^ (k - q) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ (k - q) := by
        have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        calc ((n : ℝ) + 1) ^ (k - q)
            ≤ (2 * (n : ℝ)) ^ (k - q) := pow_le_pow_left₀ (by positivity) h2n _
          _ = (2 : ℝ) ^ (k - q) * (n : ℝ) ^ (k - q) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ k * (n : ℝ) ^ (k - q) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k q)) (by positivity)
      exact mul_le_mul hpart_bd hn1_le (by positivity) (by positivity)
    have hst_bd : (Fintype.card (Fin k → Fin k) : ℝ) = (k : ℝ) ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    dsimp only [Target]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, hst_bd]
    have hprod_le := mul_le_mul
      (mul_le_mul hT_bd hperm_bd (by positivity) (by positivity))
      (mul_le_mul hsigma_bd (le_refl ((k : ℝ) ^ k)) (by positivity) (by positivity))
      (by positivity) (by positivity)
    rw [← mul_assoc]
    refine hprod_le.trans ?_
    unfold C_chain; linarith [show ((k : ℝ) + 2) * (k.factorial : ℝ) *
      (((k : ℝ) + 1) ^ k * ((2 : ℝ) ^ k * (n : ℝ) ^ (k - q)) * (k : ℝ) ^ k) =
      ((k + 2 : ℝ) * (k.factorial : ℝ) * ((k + 1 : ℝ) ^ k) * ((k : ℝ) ^ k) * (2 : ℝ) ^ k) *
        (n : ℝ) ^ (k - q) by ring]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc |ipPerm n (distinctCycleSum n k d) (schurChar n n a)|
      ≤ (validPairs.card : ℝ) / (n : ℝ) ^ k := habs_le_card
    _ ≤ (C_chain k * (n : ℝ) ^ (k - q)) / (n : ℝ) ^ k :=
        div_le_div_of_nonneg_right ((Nat.cast_le.mpr hcard_le).trans hcard_target) (by positivity)
    _ = C_chain k / (n : ℝ) ^ q := by
        have hpow : (n : ℝ) ^ k = (n : ℝ) ^ (k - q) * (n : ℝ) ^ q := by
          rw [← pow_add, Nat.sub_add_cancel hq_le_k]
        rw [hpow]
        have hne1 : (n : ℝ) ^ (k - q) ≠ 0 := pow_ne_zero _ hn_pos.ne'
        have hne2 : (n : ℝ) ^ q ≠ 0 := pow_ne_zero _ hn_pos.ne'
        field_simp [hne1, hne2]


end TothP1D
end
