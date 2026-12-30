import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.DanusTransverseSquareLength : (by
  classical
  exact
    ∀ (k R I : Type) [Field k] [CommRing R] [Algebra k R] [Fintype I]
      (y : I → R), (∀ i, y i ^ 2 = 0) →
      Algebra.adjoin k (Set.range y) = ⊤ →
      Submodule.span k (Set.range (fun s : Finset I => ∏ i ∈ s, y i)) = ⊤ ∧
        Module.Finite k R ∧ Module.finrank k R ≤ 2^Fintype.card I) := by
  classical
  intro k R I _ _ _ _ y hy ht
  let p := fun s : Finset I => ∏ i ∈ s, y i
  let S := Submodule.span k (Set.range p)
  have hmem (s : Finset I) : p s ∈ S := Submodule.subset_span ⟨s,rfl⟩
  have gen (i : I) (x : R) (hx : x ∈ S) : y i * x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨s,rfl⟩ := ha
      by_cases hi : i ∈ s
      · have e : p s = y i * p (s.erase i) := (Finset.mul_prod_erase s y hi).symm
        rw [e, ← mul_assoc, ← sq, hy, zero_mul]
        exact S.zero_mem
      · simpa [p,hi] using hmem (insert i s)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add];exact S.add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm];exact S.smul_mem c ha
  have hall (a : R) (ha : a ∈ Algebra.adjoin k (Set.range y)) :
      ∀ z ∈ S, a*z ∈ S := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx;exact gen i
    | algebraMap c => intro z hz;rw [←Algebra.smul_def];exact S.smul_mem c hz
    | add a b _ _ ha hb => intro z hz;rw [add_mul];exact S.add_mem (ha z hz) (hb z hz)
    | mul a b _ _ ha hb => intro z hz;rw [mul_assoc];exact ha _ (hb z hz)
  have hS : S = ⊤ := by
    apply top_unique
    intro a _
    simpa using hall a (by rw [ht];trivial) 1 (by simpa [p] using hmem ∅)
  have hf : Module.Finite k R := Module.Finite.of_fg_top
    (hS ▸ Submodule.fg_span (R := k) (Set.finite_range p))
  refine ⟨hS,hf,?_⟩
  have hh : Module.finrank k S ≤ Fintype.card (Finset I) := finrank_range_le_card p
  rw [hS] at hh
  simpa only [finrank_top,Fintype.card_finset] using hh
