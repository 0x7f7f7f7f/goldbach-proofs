import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitIw

/-! Lexicographic order of frames and the last possible leading cell of a lift. -/
noncomputable section

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H V : Type} [NontriviallyNormedField k] [Group H] [AddCommGroup V] [Module ℂ V]
  {n q : ℕ} {ord : k → ℤ} {π : k} {g : H →* Mat k n} {α β : Fin n → ℂ}
  {ρ : H →* Module.End ℂ V} {W W' : Submodule ℂ (H → ℂ)} {p p' : (H → ℂ) →ₗ[ℂ] V}

namespace Compare

variable {u : H → ℂ} {a b c : Equiv.Perm (Idx n)}

lemma before_trans (hab : Before a b) (hbc : Before b c) : Before a c := by
  obtain ⟨i, hi, ai⟩ := hab
  obtain ⟨j, hj, bj⟩ := hbc
  rcases lt_trichotomy (pos i) (pos j) with h | h | h
  · refine ⟨j, ?_, fun l hl => (ai l (h.trans hl)).trans (bj l hl)⟩
    rwa [ai j h]
  · obtain rfl := pos_inj h
    exact ⟨i, hj.trans hi, fun l hl => (ai l hl).trans (bj l hl)⟩
  · refine ⟨i, ?_, fun l hl => (ai l hl).trans (bj l (h.trans hl))⟩
    rwa [← bj i h]

lemma before_cases (a b : Equiv.Perm (Idx n)) : Before a b ∨ a = b ∨ Before b a := by
  classical
  by_cases he : a = b
  · exact .inr (.inl he)
  let s := Finset.univ.filter (fun i => a.symm i ≠ b.symm i)
  have hs : s.Nonempty := by
    have h : a.symm ≠ b.symm := fun h => he (by simpa using congrArg Equiv.symm h)
    have h' : (fun i => a.symm i) ≠ (fun i => b.symm i) :=
      fun e => h (Equiv.ext (congrFun e))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h'
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hm⟩ := s.exists_max_image pos hs
  have heq (l : Idx n) (hl : pos i < pos l) : a.symm l = b.symm l := by
    by_contra hn
    exact hl.not_ge (hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  have hd : pos (a.symm i) ≠ pos (b.symm i) := fun h => (Finset.mem_filter.mp hi).2 (pos_inj h)
  rcases hd.lt_or_gt with h | h
  · exact .inr (.inr ⟨i, h, fun l hl => (heq l hl).symm⟩)
  · exact .inl ⟨i, h, heq⟩

private def prior (a : Equiv.Perm (Idx n)) := by
  classical
  exact Finset.univ.filter (fun b => Before b a)

private lemma prior_lt (h : Before a b) : (prior a).card < (prior b).card := by
  classical
  apply Finset.card_lt_card
  constructor
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, before_trans (Finset.mem_filter.mp hc).2 h⟩
  · intro hs
    have hm : a ∈ prior b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    obtain ⟨_, hh, _⟩ : Before a a := (Finset.mem_filter.mp (hs hm)).2
    exact lt_irrefl _ hh

def Leads (g : H →* Mat k n) (u : H → ℂ) (a : Equiv.Perm (Idx n)) : Prop :=
  Signed a ∧ (∃ h : H, TriFrame (g h) a ∧ u h ≠ 0) ∧
    ∀ b h, Signed b → TriFrame (g h) b → Before b a → u h = 0

def Deeper (g : H →* Mat k n) (u : H → ℂ) (a : Equiv.Perm (Idx n)) : Prop :=
  ∀ b h, Signed b → TriFrame (g h) b → (Before b a ∨ b = a) → u h = 0

private lemma leads_exists (s : Scale k q ord π) (hg : model g) (he : Eliminates s g)
    (hf : IwFixed g u) (hu : u ≠ 0) : ∃ a, Leads g u a := by
  classical
  let t := Finset.univ.filter (fun a : Equiv.Perm (Idx n) =>
    Signed a ∧ ∃ h : H, TriFrame (g h) a ∧ u h ≠ 0)
  have ht : t.Nonempty := by
    obtain ⟨h, hh⟩ := Function.ne_iff.mp hu
    obtain ⟨x, a, hx, ha, ht⟩ := he (std n) h
    have eq : u (h*x) = u h := congrFun (hf x ((iw_eq_level s hg x).mpr hx)) h
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, h*x, ht, eq.symm ▸ hh⟩⟩
  obtain ⟨a, ha, hm⟩ := t.exists_min_image (fun a => (prior a).card) ht
  obtain ⟨hs, hne⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨a, hs, hne, ?_⟩
  intro b h hb ht' hba
  by_contra hn
  exact (prior_lt hba).not_ge (hm b (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hb, h, ht', hn⟩))

/-- Among a nonempty family of nonzero Iwahori-invariants, one vector has
its first nonzero evaluation as late as possible. -/
theorem latest (s : Scale k q ord π) (hg : model g) (he : Eliminates s g)
    (P : (H → ℂ) → Prop) (hne : ∃ u, P u)
    (had : ∀ u, P u → IwFixed g u ∧ u ≠ 0) :
    ∃ u a, P u ∧ Leads g u a ∧ ∀ v, P v → ¬ Deeper g v a := by
  classical
  let t := Finset.univ.filter (fun a : Equiv.Perm (Idx n) => ∃ u, P u ∧ Leads g u a)
  have ht : t.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨a, ha⟩ := leads_exists s hg he (had _ hu).1 (had _ hu).2
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, ha⟩⟩
  obtain ⟨a, ha, hm⟩ := t.exists_max_image (fun a => (prior a).card) ht
  obtain ⟨u, hu, hlead⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨u, a, hu, hlead, ?_⟩
  intro v hv hdeep
  obtain ⟨b, hb⟩ := leads_exists s hg he (had _ hv).1 (had _ hv).2
  have hle := hm b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hb⟩)
  obtain ⟨h, hframe, hnon⟩ := hb.2.1
  apply hnon
  apply hdeep b h hb.1 hframe
  rcases before_cases b a with h | h | h
  · exact .inl h
  · exact .inr h
  · exact ((prior_lt h).not_ge hle).elim

end Compare
end LiuSplit
