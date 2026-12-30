import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Defs

noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism
variable {p : ℕ} [Fact p.Prime]

/- Following Sebastian Sonntag's two-layer reduction. We use the matching
   definitions of dts0 and the crossing framework of chan1h. The enumeration
   of the remaining vertices adapts our earlier proof of the order lemmas
   in the orthomorphism calculation. -/
private theorem z_value (i : Index p) : (z i).val = i.val + 2 := by
  have h := i.isLt
  change i.val < p - 2 at h
  exact ZMod.val_natCast_of_lt (by omega)

private theorem z_unique : Function.Injective (z (p := p)) := by
  intro i j h
  have e := congrArg ZMod.val h
  rw [z_value, z_value] at e
  exact Fin.ext (by omega)

private theorem z_image (x : ZMod p) : x ∈ Set.range (z (p := p)) ↔ x ≠ 0 ∧ x ≠ 1 := by
  constructor
  · rintro ⟨i, rfl⟩
    have h := z_value (p := p) i
    constructor <;> intro he <;> rw [he] at h
    · rw [ZMod.val_zero] at h
      omega
    · rw [ZMod.val_one'' (Fact.out : p.Prime).ne_one] at h
      omega
  · rintro ⟨hz, ho⟩
    have h0 : x.val ≠ 0 := fun h => hz ((ZMod.val_injective p) (h.trans ZMod.val_zero.symm))
    have h1 : x.val ≠ 1 := fun h =>
      ho ((ZMod.val_injective p) (h.trans (ZMod.val_one'' (Fact.out : p.Prime).ne_one).symm))
    have hlt := x.val_lt
    refine ⟨⟨x.val - 2, by omega⟩, ZMod.val_injective p ?_⟩
    rw [z_value]
    dsimp
    omega

private theorem z_avoid (i : Index p) : z i ≠ 0 ∧ z i ≠ 1 :=
  (z_image (z i)).mp ⟨i, rfl⟩

private theorem one_side (v : Vert p) (x : ZMod p) (r s : Edge p)
    (g : Index p → Edge p) (π : Perm p) (hr : v ∈ r.val ↔ x = 0 ∨ x = 1)
    (hs : v ∉ s.val) (hg : ∀ i, v ∈ (g i).val ↔ x = z (π i)) :
    ∃! e, e ∈ insert r (insert s (univ.image g)) ∧ v ∈ e.val := by
  by_cases hx : x = 0 ∨ x = 1
  · refine ⟨r, ⟨mem_insert_self _ _, hr.mpr hx⟩, ?_⟩
    rintro e ⟨he, hv⟩
    rcases mem_insert.mp he with h | h
    · exact h
    rcases mem_insert.mp h with rfl | h
    · exact (hs hv).elim
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    rw [(hg i).mp hv] at hx
    exact (hx.elim (z_avoid (π i)).1 (z_avoid (π i)).2).elim
  · obtain ⟨j, hj⟩ := (z_image x).mpr (not_or.mp hx)
    obtain ⟨i, rfl⟩ := π.surjective j
    refine ⟨g i, ⟨by simp [mem_image], (hg i).mpr hj.symm⟩, ?_⟩
    rintro e ⟨he, hv⟩
    rcases mem_insert.mp he with rfl | h
    · exact (hx (hr.mp hv)).elim
    rcases mem_insert.mp h with rfl | h
    · exact (hs hv).elim
    obtain ⟨k, _, rfl⟩ := mem_image.mp h
    exact congrArg g (π.injective (z_unique (((hg k).mp hv).symm.trans hj.symm)))

private theorem right_end (σ : Perm p) (t : ZMod p) (i : Index p) :
    z i + (diff σ i + t) = z (σ i) + t := by
  unfold diff
  abel

theorem fan_perfect (ho : Odd p) (σ : Perm p) (t : ZMod p) : perfect (fan σ t) := by
  obtain ⟨_, _⟩ := ho
  rintro ⟨b, x⟩
  unfold fan
  cases b
  · apply one_side _ x _ _ _ (Equiv.refl _)
    · simp [rim, Sym2.mem_iff]
    · simp [rim, Sym2.mem_iff]
    · intro i
      simp [crossEdge, Sym2.mem_iff]
  · rw [insert_comm]
    apply one_side _ (x - t) _ _ _ σ
    · simp [rim, Sym2.mem_iff, sub_eq_iff_eq_add, add_comm]
    · simp [rim, Sym2.mem_iff]
    · intro i
      simp [crossEdge, Sym2.mem_iff, right_end, sub_eq_iff_eq_add]

private theorem recover_pair {M : Finset (Edge p)} {t d : ZMod p}
    (hM : perfect M) (hr : rim true t ∈ M)
    (he : ∀ e ∈ M, e = rim false 0 ∨ e = rim true t ∨
      ∃ x f, f ≠ 0 ∧ f ≠ d ∧ e = crossEdge x f) (i : Index p) :
    ∃ j : Index p, crossEdge (z i) (z j - z i + t) ∈ M ∧
      z j - z i + t ≠ 0 ∧ z j - z i + t ≠ d := by
  obtain ⟨e, ⟨hem, hve⟩, _⟩ := hM (false, z i)
  rcases he e hem with rfl | rfl | ⟨x, f, hf, hfd, rfl⟩
  · simp [rim, Sym2.mem_iff, (z_avoid i).1, (z_avoid i).2] at hve
  · simp [rim, Sym2.mem_iff] at hve
  simp [crossEdge, Sym2.mem_iff] at hve
  subst x
  have hmiss : (true, z i + f) ∉ (rim true t).val := by
    intro h
    have eq := perfect_edge_unique hM hem hr (Sym2.mem_mk_right _ _) h
    have bad := congrArg Subtype.val eq
    simp [crossEdge, rim] at bad
  have hav : z i + f - t ≠ 0 ∧ z i + f - t ≠ 1 := by
    rw [← not_or]
    intro h
    apply hmiss
    simpa [rim, Sym2.mem_iff, sub_eq_iff_eq_add, add_comm] using h
  obtain ⟨j, hj⟩ := (z_image _).mpr hav
  refine ⟨j, ?_⟩
  rw [show z j - z i + t = f by rw [hj]; abel]
  exact ⟨hem, hf, hfd⟩

private theorem right_touch (i j : Index p) (t : ZMod p) :
    (true, z j + t) ∈ (crossEdge (z i) (z j - z i + t)).val := by
  simp [crossEdge, Sym2.mem_iff]
  abel

private theorem perfect_eq_of_subset {n : ℕ} {M N : Finset (Edge n)}
    (hm : perfect M) (hn : perfect N) (hs : N ⊆ M) : M = N := by
  refine Subset.antisymm ?_ hs
  intro e he
  have hex : ∃ v, v ∈ e.val := by
    induction e.val using Sym2.inductionOn with
    | _ x y => exact ⟨x, Sym2.mem_mk_left _ _⟩
  obtain ⟨v, hv⟩ := hex
  obtain ⟨f, ⟨hf, hfv⟩, _⟩ := hn v
  exact (perfect_edge_unique hm he (hs hf) hv hfv).symm ▸ hf

theorem recognize (ho : Odd p) (M : Finset (Edge p)) (t d : ZMod p) (hd : d ≠ 0) (hM : perfect M) (hl : rim false 0 ∈ M) (hr : rim true t ∈ M) (he : ∀ e ∈ M, e = rim false 0 ∨ e = rim true t ∨ ∃ x f, f ≠ 0 ∧ f ≠ d ∧ e = crossEdge x f) (hinj : ∀ x y f, crossEdge x f ∈ M → crossEdge y f ∈ M → x = y) : ∃ σ : Perm p, Fit σ t d ∧ M = fan σ t := by
  choose k hk hk0 hkd using recover_pair hM hr he
  have ki : Function.Injective k := by
    intro i j hij
    have hi := right_touch i (k i) t
    have hj := right_touch j (k j) t
    have hj' : (true, z (k i) + t) ∈ (crossEdge (z j) (z (k j) - z j + t)).val :=
      by rw [hij]; exact hj
    have h := perfect_edge_unique hM (hk i) (hk j) hi hj'
    have h' := congrArg Subtype.val h
    simp [crossEdge] at h'
    exact z_unique h'.1
  let σ : Perm p := Equiv.ofBijective k (Finite.injective_iff_bijective.mp ki)
  have hc (i : Index p) : crossEdge (z i) (diff σ i + t) ∈ M := hk i
  refine ⟨σ, ⟨hd, ?_, fun i => ⟨hk0 i, hkd i⟩⟩, ?_⟩
  · intro i j h
    apply z_unique
    exact hinj _ _ _ (hc i) (by rw [h]; exact hc j)
  · apply perfect_eq_of_subset hM (fan_perfect ho σ t)
    intro e h
    simp only [fan, mem_insert, mem_image] at h
    rcases h with rfl | rfl | ⟨i, _, rfl⟩
    · exact hl
    · exact hr
    · exact hc i

private theorem identify_rim (ho : Odd p) (τ : Perm p) {s t : ZMod p}
    (hs : rim true s ∈ fan τ t) : s = t := by
  simp only [fan, mem_insert, mem_image] at hs
  rcases hs with hs | hs | ⟨i, _, hs⟩
  · have h := congrArg Subtype.val hs
    simp [rim] at h
  · rcases Sym2.eq_iff.mp (congrArg Subtype.val hs) with h | h
    · exact congrArg Prod.snd h.1
    have h1 : s = t + 1 := congrArg Prod.snd h.1
    have h2 : s + 1 = t := congrArg Prod.snd h.2
    have hz : ((2 : ℕ) : ZMod p) = 0 := by
      norm_num
      linear_combination h2 - h1
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hp := (Fact.out : p.Prime).two_le
    obtain ⟨k, hk⟩ := ho
    omega
  · have h := congrArg Subtype.val hs
    simp [crossEdge, rim] at h

private theorem in_fan (σ : Perm p) (t : ZMod p) (i : Index p) :
    crossEdge (z i) (diff σ i + t) ∈ fan σ t :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩))

theorem fan_inj (ho : Odd p) {σ τ : Perm p} {s t : ZMod p} (e : fan σ s = fan τ t) : σ = τ ∧ s = t := by
  have hst : s = t := identify_rim ho τ (by rw [← e]; simp [fan])
  subst s
  refine ⟨?_, rfl⟩
  apply Equiv.ext
  intro i
  have hs := in_fan σ t i
  rw [e] at hs
  have h := perfect_edge_unique (fan_perfect ho τ t) hs (in_fan τ t i)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  have h' := congrArg Subtype.val h
  simp [crossEdge, right_end] at h'
  exact z_unique h'

end Prism
