import Mathlib
import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Witness

theorem Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569 : ¬ (open scoped Classical in
let S := fun (N t : ℕ) (a : ℕ → ℝ) =>
 ∑ i ∈ Finset.Icc 1 N, a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (N : ℕ) (a : ℕ → ℝ) =>
 (Finset.range (2*N+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun t => |S N t a|)
let E := fun (N : ℕ) (B : ℝ) (a : ℕ → ℝ) =>
 ∀ h ∈ Finset.Icc 1 N, (∑ x ∈ Finset.Icc 1 (2*N),
 (∑ i ∈ Finset.Ioc (x-h) (min x N), a i)^2) ≤ B*h*N*(Real.log (2*(N:ℝ)/h))^2
let C := fun (N k : ℕ) (a : ℕ → ℝ) => ∑ i ∈ Finset.Icc 1 (N-k), a i*a (i+k)
let val := fun (q : ℕ) (A : Finset ℕ) (i : ℕ) => (if i ∈ A then (q:ℝ) else 0)-1
let ok := fun (q N : ℕ) (B : ℝ) (A : Finset ℕ) =>
 A ⊆ Finset.Icc 1 N ∧ A.card*q=N ∧ E N B (val q A)
∀ K : ℝ, 0 < K → ∃ D : ℝ, 0 < D ∧ ∃ q₀ : ℕ, 3 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
let N := q*⌈Real.exp q/q⌉₊
let V := (Finset.range N).powersetCard (N/2)
let good := fun U : Finset ℕ => ∀ A B, ok q N K A → ok q N K B →
 (∀ k ∈ U, C N k (val q A)=C N k (val q B)) →
 |P N (val q A)-P N (val q B)| ≤ D*N*(Real.log N)^2
letI : DecidablePred good := fun U => Classical.propDecidable (good U)
(1-1/(q:ℝ))*V.card ≤ ((V.filter good).card:ℝ)) := by
  classical
  intro h
  obtain ⟨D,hD,q₀,_,hh⟩ := h (10^21) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1000000000:ℝ) (4000*D))
  have hm' : 1000000000 ≤ m := by
    exact_mod_cast (le_trans (le_max_left _ _) hm.le : (1000000000:ℝ) ≤ m)
  obtain ⟨q,hq,s,he⟩ := GS03.arbitrarily_large hm' q₀
  let N := q*⌈Real.exp q/q⌉₊
  let V := (Finset.range N).powersetCard (N/2)
  let S := fun (a : ℕ → ℝ) (t : ℕ) =>
    ∑ i ∈ Finset.Icc 1 N, a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
  let P := fun (a : ℕ → ℝ) =>
    (Finset.range (2*N+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun t => |S a t|)
  let E := fun (a : ℕ → ℝ) => ∀ d ∈ Finset.Icc 1 N,
    (∑ x ∈ Finset.Icc 1 (2*N), (TH.D a N d x)^2) ≤
      (10:ℝ)^21*d*N*(Real.log (2*(N:ℝ)/d))^2
  let ok := fun A : Finset ℕ =>
    A ⊆ Finset.Icc 1 N ∧ A.card*q=N ∧ E (GS03Support.value q A)
  let good := fun U : Finset ℕ => ∀ A B, ok A → ok B →
    (∀ k ∈ U, TH.C (GS03Support.value q A) N k = TH.C (GS03Support.value q B) N k) →
    |P (GS03Support.value q A)-P (GS03Support.value q B)| ≤ D*N*(Real.log N)^2
  letI : DecidablePred good := fun U => Classical.propDecidable (good U)
  have hg : (1-1/(q:ℝ))*V.card ≤ ((V.filter good).card:ℝ) := hh q hq
  have hsub : V.filter good ⊆ (Finset.range N).powerset := by
    intro U hu
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).1
  obtain ⟨U,hu,A,B,⟨ha,hac,hae⟩,⟨hb,hbc,hbe⟩,hc,hp⟩ :=
    GS03.witness s (V.filter good) hsub hg
  have hE (a : ℕ → ℝ) (h : TH.Energy a N (10^21)) : E a :=
    fun d hd => h d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
  have hs := (Finset.mem_filter.mp hu).2 A B ⟨ha,hac,hE _ hae⟩ ⟨hb,hbc,hE _ hbe⟩ hc
  have hP (a : ℕ → ℝ) : P a = TH.P a N := by
    have hS (t : ℕ) : S a t = TH.S a N t := (GS03Support.S_mass a N t).symm
    unfold P TH.P
    simp_rw [hS]
  rw [hP,hP] at hs
  exact (GS03.enough s hD (by rw [he];exact lt_of_le_of_lt (le_max_right _ _) hm)).not_ge
    (hp.trans hs)
