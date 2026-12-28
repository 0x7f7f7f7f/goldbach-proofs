import Conjectures.Cuts.Refutea5fbcd18baef3e2fd05cc4ff.Block09

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Obinna Okechukwu, Universality of double-critical graphs,
   https://github.com/obinnaokechukwu/math-results
   25bef282fb194241d77b24c1fa26aa758fcf7e1e,
   results/double-critical-conjecture, Apache-2.0.
   Changes include regrouping, library compatibility, proof adjustments
   and the bridge to the chromatic splitting statement. -/

open SimpleGraph DoubleCritical

namespace DoubleCritical

/-- A full clique survives too well after deleting an edge leaving the clique. -/
theorem sharp_cliqueFree {n k : ℕ} (G : SimpleGraph (Fin n)) (hd : IsDoubleCritical G)
    (hn : G ≠ ⊤) (he : chi G = k) (u : Fin n) (hu : G.IsUniversal u) :
    G.CliqueFree k := by
  classical
  intro t ht
  obtain ⟨x,hx⟩ : ∃ x, x ∉ t := by
    by_contra! hall
    apply hn
    ext a b
    constructor
    · exact fun hab => hab.ne
    · exact fun hab => ht.isClique (hall a) (hall b) hab
  obtain ⟨y,hy⟩ : ∃ y, G.Adj x y := by
    by_cases hxu : x = u
    · subst x
      by_contra! h
      apply hn
      ext a b
      have heq (i : Fin n) : u = i := by
        by_contra hne
        exact h i (hu hne)
      rw [← heq a,← heq b]
      simp
    exact ⟨u,(hu (Ne.symm hxu)).symm⟩
  let I := t.erase y
  let f : ↥I → ↥(({x,y} : Set (Fin n))ᶜ) := fun i =>
    ⟨i.val,by
      have hh := Finset.mem_erase.mp i.property
      have hne : i.val ≠ x := fun eq => hx (eq ▸ hh.2)
      simpa using And.intro hne hh.1⟩
  have hc : I.card ≤ chi (deleteVertices G {x,y}) := by
    have hm := (colorable_chi (deleteVertices G {x,y})).card_le_of_pairwise_adj f
      (fun i j hij => ht.isClique (Finset.mem_of_mem_erase i.property)
        (Finset.mem_of_mem_erase j.property) (fun heq => hij (Subtype.ext heq)))
    simpa [Nat.card_eq_fintype_card] using hm
  have low : t.card - 1 ≤ I.card := by
    by_cases h : y ∈ t
    · rw [show I = t.erase y from rfl,Finset.card_erase_of_mem h]
    · simp [I,Finset.erase_eq_of_notMem h]
  have step := hd.2 x y hy
  have ht' := ht.card_eq
  omega

theorem no_split {n k : ℕ} (G : SimpleGraph (Fin n)) (hd : IsDoubleCritical G)
    (he : chi G = k+1) (s : Set (Fin n))
    (ha : (G.induce s).chromaticNumber ≥ (2:ℕ∞))
    (hb : (G.induce sᶜ).chromaticNumber ≥ (k:ℕ∞)) : False := by
  classical
  obtain ⟨x,y,hx,hy,hxy⟩ : ∃ x y, x ∈ s ∧ y ∈ s ∧ G.Adj x y := by
    by_contra! h
    have h1 : (G.induce s).Colorable 1 :=
      ⟨Coloring.mk (fun _ => 0) (by
        intro a b had
        exact (h a b a.property b.property had).elim)⟩
    have hl := ha.trans h1.chromaticNumber_le
    norm_num at hl
  have hl := chi_induce_mono G (X:=sᶜ) (Y:=({x,y} : Set (Fin n))ᶜ)
    (by
      intro z hz h
      rcases Set.mem_insert_iff.mp h with rfl|h
      · exact hz hx
      · exact hz ((Set.mem_singleton_iff.mp h).symm ▸ hy))
  rw [← natCast_chi] at hb
  have hb' : k ≤ chi (G.induce sᶜ) := by exact_mod_cast hb
  have hdel := hd.2 x y hxy
  change chi (G.induce sᶜ) ≤ chi (deleteVertices G {x,y}) at hl
  omega

end DoubleCritical

theorem Conjectures.Cuts.Refutea5fbcd18baef3e2fd05cc4ff : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open SimpleGraph in
∀ (V : Type) (G : SimpleGraph V) (k : ℕ)
    (hG_chrom : G.chromaticNumber = (k : ℕ∞))
    (hG_clique : G.CliqueFree k)
    (a b : ℕ) (ha : a ≥ 2) (hb : b ≥ 2) (hab : a + b = k + 1),
∃ (s : Set V),
      (G.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞)
)) := by
  classical
  intro h
  obtain ⟨n,G,hd,hn,he,u,hu,_⟩ := explicit96_main_counterexample.2.2
  have hg : G.chromaticNumber = ((kStar+1:ℕ):ℕ∞) := by rw [← natCast_chi,he]
  have hc := sharp_cliqueFree G hd hn he u hu
  have hk : 2 ≤ kStar := by decide
  obtain ⟨s,ha,hb⟩ := h _ G (kStar+1) hg hc 2 kStar (by decide) hk (by omega)
  exact no_split G hd he s ha hb
