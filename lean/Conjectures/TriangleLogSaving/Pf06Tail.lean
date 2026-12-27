import Mathlib
import Conjectures.TriangleLogSaving.Pf06Tail.Part50

open GoldbachResearchTail.PF06 GoldbachResearchTail.PF06.Strata GoldbachResearchTail.PF06.Balance
open Real Filter Finset
open scoped Classical
noncomputable section

private theorem middle_eq (X : ℕ) : ⌊3 * (X:ℝ) / 2⌋₊ = Broad.middle X := by
  unfold Broad.middle Broad.span
  congr 1
  ring

private def same (u : ℕ → ℕ) (R S : Finset ℕ) (k : ℕ) : Prop :=
  let bit := fun q j : ℕ => if jacobiSym (u j : ℤ) q = -1 then (1:ℕ) else 0
  let read := fun (P V : Finset ℕ) => ∑ q ∈ P,
    if (∑ j ∈ V, bit q j) % 2 = 0 then (1:ℤ) else -1
  ∀ V ∈ (Finset.range k).powerset, read R V = read S V

private theorem same_iff (u : ℕ → ℕ) (R S : Finset ℕ) (k : ℕ) :
    same u R S k ↔ Agree (Candidate.table u) R S k := by
  simp only [same,Agree,reading,walsh_parity]
  simp [digit,Candidate.table]

theorem Conjectures.TriangleLogSaving.Pf06Tail : (by
  classical
  exact
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    let L := Real.log X
    let P := (Finset.Ioc X (2*X)).filter Nat.Prime
    let n := P.card
    let m := ⌊(n:ℝ) / L⌋₊
    let A := P.powersetCard m
    let K := fun t : ℝ => ⌊(Real.log n + t * Real.log L) / Real.log 2⌋₊
    let mid := ⌊3 * (X:ℝ) / 2⌋₊
    let count := fun (R : Finset ℕ) (z : ℕ) => ((R.filter fun q => q ≤ z).card : ℝ)
    let km := K (1-δ)
    let kp := K (1+δ)
    1 ≤ m ∧ ∃ r : ℕ, ∃ u : ℕ → ℕ,
      r ≤ km ∧ km ≤ kp ∧ (kp:ℝ) - r ≤ C * Real.log L ∧
      (∀ i < r, u i = Nat.nth Nat.Prime i) ∧
      Set.InjOn u (↑(Finset.range kp) : Set ℕ) ∧
      (∀ i < kp, Nat.Prime (u i) ∧ u i ≤ X) ∧
      (let bit := fun q j : ℕ => if jacobiSym (u j : ℤ) q = -1 then (1:ℕ) else 0
       let read := fun (R V : Finset ℕ) => ∑ q ∈ R,
         if (∑ j ∈ V, bit q j) % 2 = 0 then (1:ℤ) else -1
       let agree := fun (R S : Finset ℕ) (k : ℕ) =>
         ∀ V ∈ (Finset.range k).powerset, read R V = read S V
       (∃ R ∈ A, ∃ S ∈ A, agree R S km ∧ |count R mid - count S mid| = m) ∧
       (∀ R ∈ A, ∀ S ∈ A, agree R S kp →
         ∀ z ∈ Finset.Icc X (2*X), L ^ (δ/2) * |count R z - count S z| ≤ B * m))) := by
  obtain ⟨b,B,_,p,H⟩ := Candidate.near
  refine ⟨16,B,by norm_num,p,fun δ d e => ?_⟩
  obtain ⟨D,_,h⟩ := H δ d e
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h.and ((Candidate.length b).and
    ((Flow.level_small b).and (F_top.eventually (eventually_ge_atTop 0)))))
  refine ⟨max 16 M,le_max_left _ _,fun X hX => ?_⟩
  obtain ⟨⟨u,i,j,v,_,_,m,w,R,t,S,y,g,f⟩,l,s,z⟩ := hM X ((le_max_right _ _).trans hX)
  have a := s.trans (columns_mono z (show 0 ≤ 1-δ by linarith))
  have q := columns_mono z (show 1-δ ≤ 1+δ by linarith)
  have r : (cols X (1+δ):ℝ) ≤ cols X 2 := Nat.cast_le.mpr
    (columns_mono z (show 1+δ ≤ 2 by linarith))
  refine ⟨m,Broad.level b X,u,a,q,(sub_le_sub r (le_refl (Broad.level b X : ℝ))).trans l,i,j,
    fun k hk => ⟨(v k hk).1,(v k hk).2.1⟩,?_,?_⟩
  · refine ⟨R,t,S,y,(same_iff u R S _).mpr g,?_⟩
    rw [middle_eq]
    exact f
  · intro T ht U hu hc
    exact w T ht U hu ((same_iff u T U _).mp hc)
