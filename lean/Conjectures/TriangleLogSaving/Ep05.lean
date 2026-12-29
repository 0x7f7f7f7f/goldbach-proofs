import Mathlib
import Conjectures.TriangleLogSaving.Em05

theorem Conjectures.TriangleLogSaving.Ep05 : (open scoped Classical in
∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max 4 N, Even n ∧
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
 @Finset.filter _ f (fun _ => Classical.propDecidable _) H
let A := E.filter fun e => Odd e.1.1 ∧ Odd e.1.2
let F := pick A fun e => pos e.1.1 ∧ pos e.1.2 ∧
 (∃ f ∈ A, sr f = sr e ∧ neg f.1.2) ∧ (∃ g ∈ A, sc g = sc e ∧ neg g.1.1)
δ*n/L^2 ≤ (F.card:ℝ)) := by
  classical
  have avg : ∃ d : ℝ, 0 < d ∧ ∃ M : ℕ, 4 ≤ M ∧ ∀ X : ℕ, M ≤ X →
      d * (X : ℝ)^2 / (1 + Real.log X)^2 ≤
        ∑ n ∈ EM.seg X, EM.W (EM.graph n) :=
    Conjectures.TriangleLogSaving.Em05
  obtain ⟨d, hd, M, hM, havg⟩ := avg
  refine ⟨d / 4, by positivity, ?_⟩
  intro N
  let X := max M N
  have hx : M ≤ X := le_max_left _ _
  have hxN : N ≤ X := le_max_right _ _
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hx1
  have hpos : 0 < 1 + Real.log X := add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hx1)
  let B := d * X / 2 / (1 + Real.log X)^2
  have hB : 0 < B := by unfold B; positivity
  have someRow : ∃ n ∈ EM.seg X, B ≤ EM.W (EM.graph n) := by
    by_contra! hn
    have hc : (EM.seg X).card ≤ X := by
      exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
    have bound : (∑ n ∈ EM.seg X, EM.W (EM.graph n)) ≤ (X : ℝ) * B := by
      calc
        _ ≤ ∑ _n ∈ EM.seg X, B := Finset.sum_le_sum fun n h => (hn n h).le
        _ = ((EM.seg X).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hB.le
    have twice : d * (X : ℝ)^2 / (1 + Real.log X)^2 = 2 * ((X : ℝ) * B) := by
      unfold B
      ring
    have h := (havg X hx).trans bound
    rw [twice] at h
    linarith only [h, mul_pos hx0 hB]
  obtain ⟨n, hseg, hw⟩ := someRow
  obtain ⟨hmem, heven⟩ := Finset.mem_filter.mp hseg
  obtain ⟨hn, hlt⟩ := Finset.mem_Ico.mp hmem
  refine ⟨n, by omega, heven, ?_⟩
  intro L m J E c sig sr sc pos neg pick A F
  have scale : d / 4 * n / L^2 ≤ B := by
    have hn' : (n : ℝ) ≤ 2 * X := by exact_mod_cast hlt.le
    have hl : 1 + Real.log X ≤ L := by
      unfold L
      linarith only [Real.log_le_log hx0 (Nat.cast_le.mpr hn)]
    exact div_le_div₀ (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hn' hd.le])
      (by positivity) (pow_le_pow_left₀ hpos.le hl 2)
  apply scale.trans
  apply hw.trans
  have pk {S : Finset EM.Ed} {P : EM.Ed → Prop} {e : EM.Ed} :
      e ∈ pick S P ↔ e ∈ S ∧ P e :=
    @Finset.mem_filter _ P (fun _ => Classical.propDecidable _) S e
  have hcard : EM.F (EM.graph n) ⊆ F := by
    intro e he
    obtain ⟨hpp, hr, hc⟩ := Finset.mem_filter.mp he
    obtain ⟨hh, hl, ht⟩ := pk.mp hpp
    obtain ⟨_, hallowed⟩ := pk.mp hh
    obtain ⟨hen, hao, hbo, _⟩ := hallowed
    refine pk.mpr ⟨Finset.mem_filter.mpr ⟨hen, hao, hbo⟩, hl, ht, ?_, ?_⟩
    · obtain ⟨f, hf⟩ := Finset.card_pos.mp hr
      obtain ⟨hm, hrow⟩ := Finset.mem_filter.mp hf
      obtain ⟨hhf, _, hneg⟩ := pk.mp hm
      obtain ⟨_, hef, hfo, hgo, _⟩ := pk.mp hhf
      exact ⟨f, Finset.mem_filter.mpr ⟨hef, hfo, hgo⟩, hrow, hneg⟩
    · obtain ⟨g, hg⟩ := Finset.card_pos.mp hc
      obtain ⟨hm, hcol⟩ := Finset.mem_filter.mp hg
      obtain ⟨hhg, hneg, _⟩ := pk.mp hm
      obtain ⟨_, heg, hfo, hgo, _⟩ := pk.mp hhg
      exact ⟨g, Finset.mem_filter.mpr ⟨heg, hfo, hgo⟩, hcol, hneg⟩
  calc
    EM.W (EM.graph n) ≤ ∑ _e ∈ EM.F (EM.graph n), (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => min_le_left _ _
    _ = ((EM.F (EM.graph n)).card : ℝ) := by simp
    _ ≤ (F.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hcard)
