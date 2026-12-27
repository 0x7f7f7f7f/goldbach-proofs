import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout



theorem Conjectures.Bsd.ClosureHwLayoutDenominatorProductUniformity : ((∀ {α : Type} {I E : α → Type} [∀ a, Fintype (I a)] [∀ a, Fintype (E a)] (L : ∀ a, OAI.NumberTheory.RankCircuits.Assembly.Layout (I a) (E a)) (n D : ℕ) (K0 : ℝ), 1 ≤ K0 → 1 ≤ D → (∀ a, ((Finset.univ : Finset (I a × Bool)).card ≤ n ∧ (Finset.univ : Finset (E a)).card ≤ n ∧ (∀ j : I a × Bool, |((L a).slot j).b * ((L a).slot j).m| ≤ K0 ∧ |((L a).slot j).ℓ| ≤ K0 ∧ |((L a).slot j).taxLog (L a).d| ≤ K0 ∧ (∃ u : ℤ, ((L a).slot j).ℓ = (u : ℝ) / (D : ℝ)) ∧ (∃ u : ℤ, ((L a).slot j).b * ((L a).slot j).m = (u : ℝ) / (D : ℝ))) ∧ |(L a).cover| ≤ K0 ∧ |(L a).cost| ≤ K0 ∧ ((L a).ret.p.val : ℝ) ≤ K0 ∧ (∀ x : E a, (((L a).step x).q.1.val : ℝ) ≤ K0) ∧ |(L a).d.η| ≤ K0 ∧ ((L a).d.N : ℝ) ≤ K0 ∧ (∃ u : ℤ, (L a).d.η = (u : ℝ) / (D : ℝ)))) → ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ K = ((n : ℝ) + 1) * (K0 ^ 2 + K0 + 1) ∧ δ = (D : ℝ)⁻¹ ∧ ∀ a, ((∀ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m ≤ K ∧ |((L a).slot j).ℓ| ≤ K ∧ ((L a).slot j).taxLog (L a).d ≤ K ∧ |((L a).slot j).b * ((L a).slot j).m| ≤ K) ∧ (L a).cover ≤ K ∧ (L a).cost ≤ K ∧ ((L a).ret.p.val : ℝ) ≤ K ∧ (∀ x : E a, (((L a).step x).q.1.val : ℝ) ≤ K) ∧ ((Finset.univ.image (fun j : I a × Bool => ((L a).slot j).ℓ)).card : ℝ) ≤ ((Finset.univ : Finset (I a × Bool)).card : ℝ) ∧ (∀ j1 j2 : I a × Bool, ((L a).slot j1).ℓ ≠ ((L a).slot j2).ℓ → δ ≤ |((L a).slot j1).ℓ - ((L a).slot j2).ℓ|) ∧ (∀ j : I a × Bool, ((L a).slot j).ℓ ≠ 0 → δ ≤ |((L a).slot j).ℓ|) ∧ (∀ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m ≠ 0 → δ ≤ |((L a).slot j).b * ((L a).slot j).m|) ∧ (L a).cover ≤ K * (|(L a).cost| + 1) ∧ (L a).cost ≤ K * (|(L a).cover| + 1) ∧ (∑ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m) ≤ K ∧ (∑ j : I a × Bool, (((L a).slot j).b * ((L a).slot j).m) ^ 2) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).b * ((L a).slot j).m|) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).ℓ|) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).taxLog (L a).d|) ≤ K ∧ (∑ x : E a, (((L a).step x).q.1.val : ℝ)) ≤ K ∧ ((L a).ret.p.val : ℝ) + (∑ x : E a, (((L a).step x).q.1.val : ℝ)) ≤ K ∧ |(L a).d.η| ≤ K ∧ ((L a).d.N : ℝ) ≤ K ∧ ((L a).d.η ≠ 0 → δ ≤ |(L a).d.η|) ∧ |(L a).cover| ≤ K ∧ |(L a).cost| ≤ K))) := by
  intro α I E _ _ L n D B hb hd' H
  let d := (D : ℝ)⁻¹
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd'
  have hd : 0 < d := inv_pos.mpr (by linarith)
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ hD
  simp only [div_eq_mul_inv] at H
  let A := B^2 + B + 1
  let K := ((n:ℝ)+1)*A
  have h0 : 0 ≤ B := by linarith
  have h1 : B ≤ A := by unfold A; nlinarith
  have h2 : B^2 ≤ A := by unfold A; nlinarith
  have ha : 0 ≤ A := h0.trans h1
  have haK : A ≤ K := by unfold K; nlinarith [(show 0 ≤ (n:ℝ) by positivity)]
  have hk := h1.trans haK
  have hk0 := h0.trans hk
  have grid (x : ℝ) (w : ∃ u : ℤ, x = (u:ℝ)*d) (hx : x ≠ 0) : d ≤ |x| := by
    obtain ⟨u,rfl⟩ := w
    have hu : u ≠ 0 := by intro he; simp [he] at hx
    have hi : (1:ℝ) ≤ |(u:ℝ)| := by
      have t : (1:ℤ) ≤ |u| := by have := abs_pos.mpr hu; omega
      exact_mod_cast t
    rw [abs_mul, abs_of_pos hd]
    nlinarith
  have total {β : Type} [Fintype β] (hc : (Finset.univ : Finset β).card ≤ n)
      (f : β → ℝ) (hf : ∀ i, f i ≤ A) : ∑ i, f i ≤ (n:ℝ)*A := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha
  have room : (n:ℝ)*A ≤ K := by unfold K; linarith
  refine ⟨K,d,hb.trans hk,hd,hd1,rfl,rfl,?_⟩
  intro a
  obtain ⟨hn,hm,J,c,v,p,q,e,N,ew⟩ := H a
  have qs := total hm (fun x => (((L a).step x).q.1.val : ℝ)) (fun x => (q x).trans h1)
  have fwd := (le_abs_self _).trans (c.trans hk)
  have rev := (le_abs_self _).trans (v.trans hk)
  refine ⟨?_,fwd,rev,p.trans hk,fun x => (q x).trans hk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,qs.trans room,?_,e.trans hk,N.trans hk,grid _ ew,c.trans hk,v.trans hk⟩
  · intro j
    obtain ⟨b,l,t,_⟩ := J j
    exact ⟨(le_abs_self _).trans (b.trans hk),l.trans hk,(le_abs_self _).trans (t.trans hk),b.trans hk⟩
  · exact Nat.cast_le.mpr Finset.card_image_le
  · intro i j ne
    refine grid _ ?_ (sub_ne_zero.mpr ne)
    obtain ⟨u,hu⟩ := (J i).2.2.2.1
    obtain ⟨w,hw⟩ := (J j).2.2.2.1
    exact ⟨u-w, by rw [Int.cast_sub,sub_mul,hu,hw]⟩
  · exact fun j => grid _ (J j).2.2.2.1
  · exact fun j => grid _ (J j).2.2.2.2
  · exact fwd.trans (le_mul_of_one_le_right hk0 (by simp))
  · exact rev.trans (le_mul_of_one_le_right hk0 (by simp))
  · exact (total hn _ (fun j => (le_abs_self _).trans ((J j).1.trans h1))).trans room
  · apply le_trans _ room
    apply total hn
    intro j
    apply le_trans _ h2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (J j).1 _
  · exact (total hn _ (fun j => (J j).1.trans h1)).trans room
  · exact (total hn _ (fun j => (J j).2.1.trans h1)).trans room
  · exact (total hn _ (fun j => (J j).2.2.1.trans h1)).trans room
  · apply (add_le_add (p.trans h1) qs).trans
    unfold K
    exact le_of_eq (by ring)
