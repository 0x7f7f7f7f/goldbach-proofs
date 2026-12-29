import Mathlib

namespace PoleEstimate

def cost : ℕ → ℕ
  | 0 => 1
  | d+1 => 2 * cost d + (d+2)

lemma altBound (f : ℕ → ℕ) (n : ℕ) :
    |∑ i ∈ Finset.range n, (-1 : ℤ)^i * (f i:ℤ)| ≤
    ((∑ i ∈ Finset.range n, f i : ℕ) : ℤ) := by
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  simp [abs_mul,abs_pow]

lemma mass (f : ℤ →₀ ℕ) (A : Finset ℤ) (c : ℤ) :
    (∑ i ∈ A, f (i+c)) ≤ f.sum (fun _ n => n) := by
  let T := A.image (fun i => i+c)
  have eq : (∑ i ∈ T, f i) = ∑ i ∈ A, f (i+c) :=
    Finset.sum_image (fun i _ j _ he => add_right_cancel he)
  rw [← eq,f.sum_of_support_subset (Finset.subset_union_left (s₁:=f.support) (s₂:=T))
    _ (by intros;rfl)]
  exact Finset.sum_le_sum_of_subset Finset.subset_union_right

end PoleEstimate
open PoleEstimate


theorem Conjectures.LanglandsBridges.FinitePoleUniformBettiWindow : (by
  classical
  exact
    ∀ (g : ℕ) (a b : ℤ) (Ω : Type)
      (p m e : Ω → ℕ) (B S : Ω → ℤ →₀ ℕ),
      let N := 81 * (g - 1)
      let J := Finset.Icc a b
      let total := fun u : ℤ →₀ ℕ => u.sum fun _ t => t
      let alt := fun h : ℕ → ℕ => fun d : ℕ =>
        ∑ j ∈ Finset.range (d+1), (-1 : ℤ) ^ j * (h j : ℤ)
      let window := fun (u : ℤ →₀ ℕ) (s l h : ℤ) =>
        ∀ i : ℤ, (u (i+s) ≠ 0 → l ≤ i ∧ i ≤ h)
      1 < g → a ≤ b →
      (∀ x, p x < N ∧ N + 2 ≤ m x ∧ e x ≤ 1) →
      (∀ x, S x = B x) →
      ∀ (F : Ω → ℤ → ℤ →₀ ℕ) (L : Ω → ℕ → ℕ → ℕ) (K : ℕ),
        (∀ x i, B x i ≤ ∑ j ∈ J, F x j (i - j + 2 * (N : ℤ))) →
        (∀ x, ∀ j ∈ J, ∀ i, (F x j i ≠ 0 →
          ∃ u v : ℕ, u ≤ 2*N ∧ v ≤ 2*N ∧ i = (u : ℤ) + v)) →
        (∀ x, ∀ j ∈ J, total (F x j) ≤ K *
          (∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d+1), L x d i)) →
        (∀ x d, (d < N →
          alt (L x d) d = alt (fun i => Nat.choose (m x - 1) i) d)) →
        (∀ x d i, (d+1 < N → i < d+1 → L x (d+1) i ≤ L x d i)) →
        ∃ C : ℕ, ∀ x : Ω,
          let l := a - 2 * (N : ℤ)
          let h := b + 2 * (N : ℤ)
          let legs := ((p x + m x : ℕ) : ℤ)
          let shift := 34 * legs + e x
          ∀ u ∈ ({B x, S x} : Set (ℤ →₀ ℕ)),
            total u ≤ C * (1 + m x) ^ (N - 1) ∧
            (∀ s : ℤ, window u s (l-s) (h-s)) ∧
            window u (-shift) (l+shift) (h+shift) ∧
            window u legs (l-legs) (h-legs)) := by
  classical
  intro g a b Ω p m e B S N J total alt window _ _ _ eq F L K hB hF hK hAlt hDesc
  refine ⟨J.card * K * (∑ d ∈ Finset.range N, cost d),?_⟩
  intro x l h legs shift u hu
  have eqU : u = B x := by simpa [eq x] using hu
  subst u
  let W := (1 + m x)^(N-1)
  have altLe (d : ℕ) (hd : d < N) : |alt (L x d) d| ≤ (((d+1)*W:ℕ) : ℤ) := by
    rw [hAlt x d hd]
    apply le_trans (altBound _ _)
    apply Int.ofNat_le.mpr
    calc
      _ ≤ ∑ _ ∈ Finset.range (d+1), W := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        exact (Nat.choose_le_pow _ _).trans
          ((Nat.pow_le_pow_left (show m x - 1 ≤ 1 + m x by omega) i).trans
           (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = _ := by simp
  -- Weak Lefschetz bounds all terms below the top degree. The alternating sum controls the last term.
  have row (d : ℕ) (hd : d < N) :
      (∑ i ∈ Finset.range (d+1), L x d i) ≤ cost d * W := by
    induction d with
    | zero =>
      have z := altLe 0 hd
      simpa [alt,cost] using z
    | succ d ih =>
      have prev : (∑ i ∈ Finset.range (d+1), L x (d+1) i) ≤ cost d * W :=
        (Finset.sum_le_sum fun i hi => hDesc x d i hd (Finset.mem_range.mp hi)).trans
          (ih (by omega))
      have last : (L x (d+1) (d+1):ℤ) ≤ (((d+2)*W:ℕ):ℤ) +
          ((∑ i ∈ Finset.range (d+1), L x (d+1) i:ℕ):ℤ) := by
        have ha := altLe (d+1) hd
        have hp := altBound (L x (d+1)) (d+1)
        have hm := abs_sub (alt (L x (d+1)) (d+1))
          (∑ i ∈ Finset.range (d+1), (-1:ℤ)^i * (L x (d+1) i:ℤ))
        have hz := hm.trans (add_le_add ha hp)
        unfold alt at hz
        rw [Finset.sum_range_succ _ (d+1),add_sub_cancel_left] at hz
        simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast] using hz
      rw [Finset.sum_range_succ,cost,add_mul,mul_assoc]
      omega
  have allL : (∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d+1), L x d i) ≤
      (∑ d ∈ Finset.range N, cost d) * W := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun d hd => row d (Finset.mem_range.mp hd)
  have win (s : ℤ) : window (B x) s (l-s) (h-s) := by
    intro i hi
    have hn := (Nat.pos_of_ne_zero hi).trans_le (hB x (i+s))
    obtain ⟨j,hj,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn.ne'
    obtain ⟨v,w,hv,hw,hvw⟩ := hF x j hj _ ne
    obtain ⟨aj,jb⟩ := Finset.mem_Icc.mp hj
    dsimp only [l,h]
    omega
  refine ⟨?_,win,by simpa only [sub_neg_eq_add] using win (-shift),win legs⟩
  calc
    total (B x) ≤ ∑ i ∈ (B x).support, ∑ j ∈ J, F x j (i-j+2*(N:ℤ)) :=
      Finset.sum_le_sum fun i _ => hB x i
    _ = ∑ j ∈ J, ∑ i ∈ (B x).support, F x j (i-j+2*(N:ℤ)) := Finset.sum_comm
    _ ≤ ∑ _ ∈ J, K * ((∑ d ∈ Finset.range N, cost d) * W) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have h1 := mass (F x j) (B x).support (-j + 2*(N:ℤ))
      simp only [← add_assoc, ← sub_eq_add_neg] at h1
      exact h1.trans ((hK x j hj).trans (Nat.mul_le_mul_left _ allL))
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]; unfold W;ring
