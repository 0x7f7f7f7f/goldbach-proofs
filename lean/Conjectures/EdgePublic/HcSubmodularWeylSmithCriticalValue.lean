import Conjectures.EdgePublic.HcSubmodularWeylSmithCriticalValue.Index
import Conjectures.EdgePublic.HcSubmodularWeylSmithCriticalValue.Transfer
import Conjectures.EdgePublic.HcSubmodularWeylSmithCriticalValue.Orbit
import Conjectures.EdgePublic.HcSubmodularWeylSmithCriticalValue.Formula
import Conjectures.EdgePublic.HcSubmodularWeylSmithCriticalValue.Cases
import Conjectures.EdgePublic.HcSubmodularWeylSmithCriticalValue.Smith
import Conjectures.EdgePublic.HcSubmodularWeylSmithCriticalValue.PCount

theorem Conjectures.EdgePublic.HcSubmodularWeylSmithCriticalValue : (by
  classical
  exact ((∀ (I G : Type) [Fintype I] [Nonempty I] [Group G] [Fintype G] [MulAction G I]
      (q : ℕ), 1 < q →
      ∀ (W : (I → ℕ) → ℕ) (H : (I → ℝ) → ℝ) (c : ℝ),
      let Q := {x : I → ℝ | ∀ i, 0 ≤ x i}
      let T := fun x : I → ℝ => H x = c * ∑ i, x i
      (∀ l : ℕ, ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A)
        (z : A → I → ℕ) (K : (I → ℕ) → Subgroup A),
        (∀ g : G, ∃ σ : Equiv.Perm A, ∀ a i, z (σ a) i = z a (g • i)) ∧
        ∀ n : I → ℕ, (∀ i, n i ≤ l) →
        (∀ a, a ∈ K n ↔ ∀ i, n i ≤ z a i) ∧
        Nat.card A = Nat.card (K n) * q ^ W n) →
      ContinuousOn H Q →
      (∀ x ∈ Q, ∀ t : ℝ, 0 ≤ t → H (fun i => t*x i) = t*H x) →
      (∃ C : ℝ, ∀ n : I → ℕ, |(W n : ℝ) - H (fun i => (n i : ℝ))| ≤ C) →
      (∀ x ∈ Q, c * (∑ i, x i) ≤ H x) → (∃ x ∈ Q, x ≠ 0 ∧ T x) →
      (∀ x y : I → ℕ, W (x ⊔ y) + W (x ⊓ y) ≤ W x + W y) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, H (x ⊔ y) + H (x ⊓ y) ≤ H x + H y) ∧
      (∀ g : G, ∀ x ∈ Q, H (fun i => x (g • i)) = H x) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, T x → T y → T (x ⊔ y) ∧ T (x ⊓ y)) ∧
      (∀ x ∈ Q, x ≠ 0 → T x →
        ∃ y ∈ Q, y ≠ 0 ∧ T y ∧
          (∀ i, (∀ g : G, x (g • i) ≤ y i) ∧ ∃ g : G, y i = x (g • i)) ∧
          (∀ g : G, ∀ i, y (g • i) = y i)) ∧
      ((∀ i j : I, ∃ g : G, g • i = j) →
        ∀ (r p : ℕ), p.Prime → ∀ e : Fin r → ℕ,
        (∀ n : ℕ, W (fun _ => n) =
          ∑ d ∈ Finset.range n, if p ∣ d+1 then 0 else
          ∑ j, (((List.range n).filter
            (fun a => decide ((d+1) * p^a < n))).length - e j)) →
        (∀ n : ℕ, W (fun _ => n) = ∑ j, (n - 1) / p^(e j)) ∧
        c = (∑ j, 1 / (p:ℝ)^(e j)) / Fintype.card I ∧
        (∀ d m : ℕ, (r,d,m) ∈ [(6,3,36),(7,2,63),(8,1,120)] → Fintype.card I = m →
          ((∀ j, e j = 0) →
            c = (if r = 6 then 1/6 else if r = 7 then 1/9 else 1/15)) ∧
          ((∀ j, e j = (if j.val+1 = r ∧ p ∣ d then 1 else 0)) →
            c = (if r = 6 ∧ p = 3 then 4/27 else if r = 7 ∧ p = 2 then 13/126 else (r:ℝ)/m))))) ∧
    (∀ (n d m : ℕ), (n,d,m) ∈ [(6,3,36),(7,2,63),(8,1,120)] →
      let C : Matrix (Fin n) (Fin n) ℤ := fun i j =>
        if i = j then 2 else
        if (i.val+1 = j.val ∧ j.val < n-1) ∨ (j.val+1 = i.val ∧ i.val < n-1) ∨
          (i.val = 2 ∧ j.val = n-1) ∨ (j.val = 2 ∧ i.val = n-1) then -1 else 0
      (∃ U V : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ IsUnit V.det ∧
         U * C * V = Matrix.diagonal (fun i => if i.val+1 = n then (d:ℤ) else 1)) ∧
      (n:ℚ)/m = (if n = 6 then 1/6 else if n = 7 then 1/9 else 1/15) ∧
      (∀ p : ℕ, p.Prime →
        ((n:ℚ)-1 + (if p ∣ d then 1/(p:ℚ) else 1))/m =
        (if n = 6 ∧ p = 3 then 4/27 else if n = 7 ∧ p = 2 then 13/126 else (n:ℚ)/m))))) := by
  classical
  refine ⟨?_, Weyl.smith⟩
  intro I G _ _ _ _ _ q hq W H c Q T h0 hc hh hb hl hne
  obtain ⟨hw,hg⟩ := Weyl.idx I G q hq W h0
  obtain ⟨hs,hi⟩ := Weyl.transfer I G W H hc hh hb hw hg
  obtain ⟨ht,horb⟩ := Weyl.orbit I G H c hl hs hi
  refine ⟨hw,hs,hi,ht,horb,?_⟩
  intro trans r p hp e hW
  have hcount (n : ℕ) : W (fun _ => n) = ∑ j, (n-1) / p^(e j) :=
    (hW n).trans (Weyl.count r p hp e n)
  obtain ⟨x,hx,hxn,hxt⟩ := hne
  obtain ⟨y,hy,hyn,hyt,_,hinv⟩ := horb x hx hxn hxt
  obtain ⟨i⟩ := ‹Nonempty I›
  have hyc : y = fun _ => y i := by
    ext j
    obtain ⟨g,rfl⟩ := trans i j
    exact hinv g i
  have hy0 : y i ≠ 0 := by
    intro h
    exact hyn (funext fun k => (congrFun hyc k).trans h)
  let z : I → ℝ := fun _ => 1
  have hz : z ∈ Q := fun _ => zero_le_one
  have h1 : H z = c * Fintype.card I := by
    apply mul_left_cancel₀ hy0
    rw [← hh z hz (y i) (hy i), show (fun j => y i*z j) = y by
      ext j; exact (mul_one _).trans (congrFun hyc j).symm, hyt]
    conv_lhs => rw [hyc]
    simp
    ring
  have hval : c = (∑ j, 1 / (p:ℝ)^(e j)) / Fintype.card I := by
    apply Weyl.number (I:=I) c r p hp e
    obtain ⟨C,hC⟩ := hb
    refine ⟨C,fun n => ?_⟩
    have hc' : H (fun _ => (n:ℝ)) = c * Fintype.card I * n := by
      simpa only [z,mul_one,one_mul,h1,mul_comm (n:ℝ)] using hh z hz (n:ℝ) (Nat.cast_nonneg _)
    rw [← hcount,← hc']
    exact hC (fun _ => n)
  refine ⟨hcount,hval,?_⟩
  intro d m hcase hm
  obtain ⟨_,hA,hB⟩ := Weyl.smith r d m hcase
  have hr : 0 < r := by simp at hcase; omega
  rw [hm] at hval
  exact Weyl.casesEq r p e c d m hr hval hA (hB p hp)
