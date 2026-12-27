import Mathlib

namespace PhiAux

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Family (X : Type) := Finset (Sample X)
abbrev fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
  ∀ x y, (x, y) ∈ S → f x = y

open Classical in
noncomputable def keys (X : Type) [Fintype X] (k : ℕ) := (Finset.univ : Sample X).powersetCard k

open Classical in
noncomputable def wins {X : Type} (F : Family X) (T : Sample X) (f : X → Bool) :=
  F.filter fun S => T ⊆ S ∧ fits f S

open Classical in
noncomputable def cap {X : Type} [Fintype X] (F : Family X) (T : Sample X) :=
  Finset.univ.sup fun f : X → Bool => (wins F T f).card

open Classical in
noncomputable def total {X : Type} [Fintype X] (F : Family X) (k : ℕ) := ∑ T ∈ keys X k, cap F T

open Classical in
def deficit {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop := total F k < F.card

open Classical in
def Core {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop :=
  (∀ S ∈ F, ∃ h, fits h S) ∧ deficit F k ∧ ∀ G ⊂ F, G.card ≤ total G k

open Classical in
noncomputable def cell {X : Type} (F : Family X) (T : Sample X) := F.filter fun S => T ⊆ S

variable {X : Type} [Fintype X] {F A : Family X} {T : Sample X} {k : ℕ}
  {S R : Sample X} {f : X → Bool}

omit [Fintype X] in
theorem mem_wins : S ∈ wins F T f ↔ S ∈ F ∧ T ⊆ S ∧ fits f S := by
  classical
  exact Finset.mem_filter

omit [Fintype X] in
theorem mem_cell : S ∈ cell F T ↔ S ∈ F ∧ T ⊆ S := by
  classical
  exact Finset.mem_filter

theorem cap_attain (F : Family X) (T : Sample X) :
    ∃ f, cap F T = (wins F T f).card := by
  classical
  obtain ⟨f, -, hf⟩ := Finset.exists_max_image Finset.univ
    (fun f : X → Bool => (wins F T f).card)
    ⟨fun _ => false, Finset.mem_univ _⟩
  refine ⟨f, le_antisymm ?_ ?_⟩
  · show Finset.univ.sup (fun g : X → Bool => (wins F T g).card) ≤
      (wins F T f).card
    exact Finset.sup_le (f := fun g : X → Bool => (wins F T g).card) fun g _ => hf g (Finset.mem_univ g)
  · show (wins F T f).card ≤
      Finset.univ.sup (fun g : X → Bool => (wins F T g).card)
    exact Finset.le_sup (f := fun g : X → Bool => (wins F T g).card) (Finset.mem_univ f)

theorem card_wins_le_cap (F : Family X) (T : Sample X) (f : X → Bool) :
    (wins F T f).card ≤ cap F T := by
  classical
  show (wins F T f).card ≤
    Finset.univ.sup (fun g : X → Bool => (wins F T g).card)
  exact Finset.le_sup (f := fun g : X → Bool => (wins F T g).card) (Finset.mem_univ f)

theorem cap_le_cell (F : Family X) (T : Sample X) :
    cap F T ≤ (cell F T).card := by
  obtain ⟨f, hf⟩ := cap_attain F T
  rw [hf]
  apply Finset.card_le_card
  intro S hS
  rw [mem_wins] at hS
  rw [mem_cell]
  exact ⟨hS.1, hS.2.1⟩

theorem cap_pos {F : Family X} {T : Sample X} (hne : (cell F T).Nonempty)
    (hreal : ∀ S ∈ F, ∃ h, fits h S) : 1 ≤ cap F T := by
  obtain ⟨S, hS⟩ := hne
  rw [mem_cell] at hS
  obtain ⟨h, hh⟩ := hreal S hS.1
  have hmem : S ∈ wins F T h := mem_wins.mpr ⟨hS.1, hS.2, hh⟩
  have : 1 ≤ (wins F T h).card := Finset.card_pos.mpr ⟨S, hmem⟩
  exact le_trans this (card_wins_le_cap F T h)

theorem cap_mono {A F : Family X} (h : A ⊆ F) (T : Sample X) :
    cap A T ≤ cap F T := by
  obtain ⟨f, hf⟩ := cap_attain A T
  rw [hf]
  refine le_trans (Finset.card_le_card ?_) (card_wins_le_cap F T f)
  intro S hS
  rw [mem_wins] at hS ⊢
  exact ⟨h hS.1, hS.2⟩

theorem total_mono {A F : Family X} (h : A ⊆ F) (k : ℕ) :
    total A k ≤ total F k :=
  Finset.sum_le_sum fun T _ => cap_mono h T

open Classical in
theorem wins_sdiff (F : Family X) (S T : Sample X) (f : X → Bool) :
    wins (F \ {S}) T f = (wins F T f) \ {S} := by
  ext Q
  simp only [mem_wins, Finset.mem_sdiff, Finset.mem_singleton]
  tauto

open Classical in
theorem cap_sdiff_le {F : Family X} {S : Sample X} (hS : S ∈ F) (T : Sample X) :
    cap F T ≤ cap (F \ {S}) T + 1 := by
  classical
  obtain ⟨f, hf⟩ := cap_attain F T
  rw [hf]
  have h1 : ((wins F T f) \ {S}).card ≤ cap (F \ {S}) T := by
    rw [← wins_sdiff]
    exact card_wins_le_cap _ T f
  have h2 : (wins F T f).card ≤ ((wins F T f) \ {S}).card + 1 := by
    have hsub : wins F T f ⊆ insert S ((wins F T f) \ {S}) := by
      intro Q hQ
      by_cases hQS : Q = S
      · exact Finset.mem_insert.mpr (Or.inl hQS)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr
          ⟨hQ, fun h => hQS (Finset.mem_singleton.mp h)⟩))
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  omega

open Classical in
theorem cap_sdiff_eq_iff {F : Family X} {S : Sample X} (hS : S ∈ F)
    (T : Sample X) :
    cap F T = cap (F \ {S}) T + 1 ↔
      T ⊆ S ∧ ∀ f, cap F T = (wins F T f).card → fits f S := by
  classical
  constructor
  · intro heq
    have key : ∀ f, cap F T = (wins F T f).card → S ∈ wins F T f := by
      intro f hf
      by_contra hnot
      have hEq : wins (F \ {S}) T f = wins F T f := by
        rw [wins_sdiff, Finset.sdiff_eq_self_iff_disjoint]
        rw [Finset.disjoint_singleton_right]
        exact hnot
      have hle : cap F T ≤ cap (F \ {S}) T := by
        rw [hf, ← hEq]
        exact card_wins_le_cap _ T f
      omega
    obtain ⟨f₀, hf₀⟩ := cap_attain F T
    have hmem := key f₀ hf₀
    rw [mem_wins] at hmem
    refine ⟨hmem.2.1, fun f hf => ?_⟩
    have := key f hf
    rw [mem_wins] at this
    exact this.2.2
  · intro ⟨hTS, hopt⟩
    obtain ⟨f, hf⟩ := cap_attain F T
    have hfits : fits f S := hopt f hf
    have hmem : S ∈ wins F T f := mem_wins.mpr ⟨hS, hTS, hfits⟩
    have hcard : (wins (F \ {S}) T f).card = (wins F T f).card - 1 := by
      rw [wins_sdiff, Finset.card_sdiff, Finset.singleton_inter_of_mem hmem,
        Finset.card_singleton]
    have hge : cap F T - 1 ≤ cap (F \ {S}) T := by
      rw [hf, ← hcard]
      exact card_wins_le_cap _ T f
    have hpos : 1 ≤ cap F T := by
      rw [hf]
      exact Finset.card_pos.mpr ⟨S, hmem⟩
    have hle := cap_sdiff_le hS T
    have hupper : cap (F \ {S}) T + 1 ≤ cap F T := by
      by_contra hcon
      push_neg at hcon
      have hmono : cap (F \ {S}) T ≤ cap F T :=
        cap_mono Finset.sdiff_subset T
      have hcapeq : cap (F \ {S}) T = cap F T := by omega
      obtain ⟨g, hg⟩ := cap_attain (F \ {S}) T
      have hcardg : (wins (F \ {S}) T g).card = cap F T := by
        rw [← hg, hcapeq]
      have hsub : wins (F \ {S}) T g ⊆ wins F T g := by
        intro Q hQ
        rw [mem_wins] at hQ ⊢
        exact ⟨Finset.mem_sdiff.mp hQ.1 |>.1, hQ.2⟩
      have hcardle : (wins F T g).card ≤ cap F T := card_wins_le_cap F T g
      have heqsets : wins (F \ {S}) T g = wins F T g :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hSnot : S ∉ wins (F \ {S}) T g := by
        rw [mem_wins]
        intro hmem'
        have := Finset.mem_sdiff.mp hmem'.1
        simp at this
      rw [heqsets] at hSnot
      have hgopt : cap F T = (wins F T g).card := by
        rw [← hcardg, heqsets]
      exact hSnot (mem_wins.mpr ⟨hS, hTS, hopt g hgopt⟩)
    omega

open Classical in
theorem sdiff_singleton_ssubset {F : Family X} {S : Sample X} (hS : S ∈ F) :
    F \ {S} ⊂ F := by
  classical
  refine ⟨Finset.sdiff_subset, fun hsub => ?_⟩
  have := hsub hS
  simp at this

open Classical in
theorem core_total_eq {F : Family X} {k : ℕ} (hcore : Core F k)
    (hne : F.Nonempty) : total F k = F.card - 1 := by
  classical
  obtain ⟨S, hS⟩ := hne
  have hmin := hcore.2.2 (F \ {S}) (sdiff_singleton_ssubset hS)
  have hcard : (F \ {S}).card = F.card - 1 := by
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hS,
      Finset.card_singleton]
  have hmono : total (F \ {S}) k ≤ total F k :=
    total_mono Finset.sdiff_subset k
  have hdef : total F k < F.card := hcore.2.1
  omega

open Classical in
theorem core_sdiff {F : Family X} {k : ℕ} {S : Sample X} (hcore : Core F k)
    (hS : S ∈ F) :
    total (F \ {S}) k = total F k ∧
      ∀ T : Sample X, T.card = k → cap (F \ {S}) T = cap F T := by
  classical
  have htotalF : total F k = F.card - 1 := core_total_eq hcore ⟨S, hS⟩
  have hmin := hcore.2.2 (F \ {S}) (sdiff_singleton_ssubset hS)
  have hcard : (F \ {S}).card = F.card - 1 := by
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hS,
      Finset.card_singleton]
  have hmono : total (F \ {S}) k ≤ total F k :=
    total_mono Finset.sdiff_subset k
  have htot : total (F \ {S}) k = total F k := by omega
  refine ⟨htot, fun T hT => ?_⟩
  have hTmem : T ∈ keys X k := by
    simp only [keys, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact hT
  have hsum : (∑ U ∈ keys X k, cap (F \ {S}) U) = ∑ U ∈ keys X k, cap F U := htot
  have hle : ∀ U ∈ keys X k, cap (F \ {S}) U ≤ cap F U :=
    fun U _ => cap_mono Finset.sdiff_subset U
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum T hTmem

open Classical in
theorem core_opt_not_fits {F : Family X} {k : ℕ} {S T : Sample X}
    (hcore : Core F k) (hS : S ∈ F) (hT : T.card = k) (hTS : T ⊆ S) :
    ∃ f, cap F T = (wins F T f).card ∧ ¬ fits f S := by
  classical
  by_contra hnot
  push_neg at hnot
  have hdrop : cap F T = cap (F \ {S}) T + 1 :=
    (cap_sdiff_eq_iff hS T).mpr ⟨hTS, hnot⟩
  have heq := (core_sdiff hcore hS).2 T hT
  omega

open Classical in
theorem core_double_delete {F : Family X} {k : ℕ} {S R : Sample X}
    (hcore : Core F k) (hS : S ∈ F) (hR : R ∈ F) (hne : S ≠ R) :
    (F \ {S, R}).card ≤ total (F \ {S, R}) k ∧
      total (F \ {S, R}) k ≤ (F \ {S, R}).card + 1 := by
  classical
  have hssub : F \ {S, R} ⊂ F := by
    refine ⟨Finset.sdiff_subset, fun hsub => ?_⟩
    have := hsub hS
    simp at this
  have hmin := hcore.2.2 _ hssub
  have hpairsub : ({S, R} : Family X) ⊆ F := by
    intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact hS
    · exact hR
  have hcard : (F \ {S, R}).card = F.card - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpairsub,
      Finset.card_pair hne]
  have hsub : F \ {S, R} ⊆ F \ {S} := by
    apply Finset.sdiff_subset_sdiff (le_refl F)
    intro Q hQ
    simp only [Finset.mem_singleton] at hQ
    simp [hQ]
  have hmono : total (F \ {S, R}) k ≤ total (F \ {S}) k := total_mono hsub k
  have htot := (core_sdiff hcore hS).1
  have htotalF : total F k = F.card - 1 := core_total_eq hcore ⟨S, hS⟩
  have hcardF : 2 ≤ F.card := by
    have := Finset.card_le_card (s := ({S, R} : Family X)) (t := F) (by
      intro Q hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · exact hS
      · exact hR)
    rwa [Finset.card_pair hne] at this
  constructor
  · exact hmin
  · omega

theorem double_count (F : Family X) (k : ℕ) :
    (∑ T ∈ keys X k, (cell F T).card) = ∑ S ∈ F, S.card.choose k := by
  classical
  calc (∑ T ∈ keys X k, (cell F T).card)
      = ∑ T ∈ keys X k, ∑ S ∈ F, (if T ⊆ S then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro T _
        rw [cell, Finset.card_filter]
    _ = ∑ S ∈ F, ∑ T ∈ keys X k, (if T ⊆ S then 1 else 0) := Finset.sum_comm
    _ = ∑ S ∈ F, S.card.choose k := by
        apply Finset.sum_congr rfl
        intro S _
        rw [← Finset.card_filter]
        have hfilter : (keys X k).filter (fun T => T ⊆ S) = S.powersetCard k := by
          ext T
          simp only [keys, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_univ, true_and]
          tauto
        rw [hfilter, Finset.card_powersetCard]

open Classical in
theorem main (X : Type) [Fintype X] (F : Family X) (k : ℕ) :
    (∀ T, ∃ f, cap F T = (wins F T f).card) ∧
    (∀ T, cap F T ≤ (cell F T).card) ∧
    (∀ T, (cell F T).Nonempty → (∀ S ∈ F, ∃ h, fits h S) → 1 ≤ cap F T) ∧
    (∀ A : Family X, A ⊆ F → ∀ T, cap A T ≤ cap F T) ∧
    (∀ A : Family X, A ⊆ F → total A k ≤ total F k) ∧
    (∀ S ∈ F, ∀ T, cap F T ≤ cap (F \ {S}) T + 1) ∧
    (∀ S ∈ F, ∀ T, cap F T = cap (F \ {S}) T + 1 ↔
      T ⊆ S ∧ ∀ f, cap F T = (wins F T f).card → fits f S) ∧
    (Core F k → F.Nonempty → total F k = F.card - 1) ∧
    (Core F k → ∀ S ∈ F, total (F \ {S}) k = total F k ∧
      ∀ T, T.card = k → cap (F \ {S}) T = cap F T) ∧
    (Core F k → ∀ S ∈ F, ∀ T, T.card = k → T ⊆ S →
      ∃ f, cap F T = (wins F T f).card ∧ ¬ fits f S) ∧
    (Core F k → ∀ S ∈ F, ∀ R ∈ F, S ≠ R →
      (F \ {S, R}).card ≤ total (F \ {S, R}) k ∧
      total (F \ {S, R}) k ≤ (F \ {S, R}).card + 1) ∧
    (∑ T ∈ keys X k, (cell F T).card = ∑ S ∈ F, S.card.choose k) :=
  ⟨fun T => cap_attain F T,
   fun T => cap_le_cell F T,
   fun T hne hreal => cap_pos hne hreal,
   fun A hA T => cap_mono hA T,
   fun A hA => total_mono hA k,
   fun S hS T => cap_sdiff_le hS T,
   fun S hS T => cap_sdiff_eq_iff hS T,
   fun hcore hne => core_total_eq hcore hne,
   fun hcore S hS => core_sdiff hcore hS,
   fun hcore S hS T hT hTS => core_opt_not_fits hcore hS hT hTS,
   fun hcore S hS R hR hne => core_double_delete hcore hS hR hne,
   double_count F k⟩

end PhiAux

theorem Conjectures.SampleCompression.PhiCoreInfrastructure : (by
  classical
  let Sample (X : Type) := Finset (X × Bool)
  let Family (X : Type) := Finset (Sample X)
  let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
    ∀ x y, (x, y) ∈ S → f x = y
  let keys (X : Type) [Fintype X] (k : ℕ) := (Finset.univ : Sample X).powersetCard k
  let wins {X : Type} (F : Family X) (T : Sample X) (f : X → Bool) :=
    F.filter fun S => T ⊆ S ∧ fits f S
  let cap {X : Type} [Fintype X] (F : Family X) (T : Sample X) :=
    Finset.univ.sup fun f : X → Bool => (wins F T f).card
  let total {X : Type} [Fintype X] (F : Family X) (k : ℕ) := ∑ T ∈ keys X k, cap F T
  let deficit {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop := total F k < F.card
  let Core {X : Type} [Fintype X] (F : Family X) (k : ℕ) : Prop :=
    (∀ S ∈ F, ∃ h, fits h S) ∧ deficit F k ∧ ∀ G ⊂ F, G.card ≤ total G k
  let cell {X : Type} (F : Family X) (T : Sample X) := F.filter fun S => T ⊆ S
  exact ∀ (X : Type) [Fintype X] (F : Family X) (k : ℕ),
    (∀ T, ∃ f, cap F T = (wins F T f).card) ∧
    (∀ T, cap F T ≤ (cell F T).card) ∧
    (∀ T, (cell F T).Nonempty → (∀ S ∈ F, ∃ h, fits h S) → 1 ≤ cap F T) ∧
    (∀ A : Family X, A ⊆ F → ∀ T, cap A T ≤ cap F T) ∧
    (∀ A : Family X, A ⊆ F → total A k ≤ total F k) ∧
    (∀ S ∈ F, ∀ T, cap F T ≤ cap (F \ {S}) T + 1) ∧
    (∀ S ∈ F, ∀ T, cap F T = cap (F \ {S}) T + 1 ↔
      T ⊆ S ∧ ∀ f, cap F T = (wins F T f).card → fits f S) ∧
    (Core F k → F.Nonempty → total F k = F.card - 1) ∧
    (Core F k → ∀ S ∈ F, total (F \ {S}) k = total F k ∧
      ∀ T, T.card = k → cap (F \ {S}) T = cap F T) ∧
    (Core F k → ∀ S ∈ F, ∀ T, T.card = k → T ⊆ S →
      ∃ f, cap F T = (wins F T f).card ∧ ¬ fits f S) ∧
    (Core F k → ∀ S ∈ F, ∀ R ∈ F, S ≠ R →
      (F \ {S, R}).card ≤ total (F \ {S, R}) k ∧
      total (F \ {S, R}) k ≤ (F \ {S, R}).card + 1) ∧
    (∑ T ∈ keys X k, (cell F T).card = ∑ S ∈ F, S.card.choose k)) := by
  exact PhiAux.main
