import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

theorem Conjectures.Bsd.ClosureHwLayoutBoundedClassUniformity : ((∀ {α : Type} {I E : α → Type} [∀ a, Fintype (I a)] [∀ a, Fintype (E a)] (L : ∀ a, OAI.NumberTheory.RankCircuits.Assembly.Layout (I a) (E a)) (n : ℕ) (K0 δ0 : ℝ), 1 ≤ K0 → 0 < δ0 → δ0 ≤ 1 → (∀ a, ((Finset.univ : Finset (I a × Bool)).card ≤ n ∧ (Finset.univ : Finset (E a)).card ≤ n ∧ (∀ j : I a × Bool, |((L a).slot j).b| ≤ K0 ∧ |((L a).slot j).m| ≤ K0 ∧ |((L a).slot j).ℓ| ≤ K0 ∧ |((L a).slot j).taxLog (L a).d| ≤ K0 ∧ (∃ u : ℤ, ((L a).slot j).ℓ = (u : ℝ) * δ0) ∧ (∃ u : ℤ, ((L a).slot j).b = (u : ℝ) * δ0) ∧ (∃ u : ℤ, ((L a).slot j).m = (u : ℝ) * δ0)) ∧ |(L a).cover| ≤ K0 ∧ |(L a).cost| ≤ K0 ∧ ((L a).ret.p.val : ℝ) ≤ K0 ∧ (∀ x : E a, (((L a).step x).q.1.val : ℝ) ≤ K0))) → ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ K = ((n : ℝ) + 1) * (K0 ^ 4 + K0 ^ 2 + K0 + 1) ∧ δ = δ0 ^ 2 ∧ ∀ a, ((∀ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m ≤ K ∧ ((L a).slot j).b ≤ K ∧ ((L a).slot j).m ≤ K ∧ |((L a).slot j).ℓ| ≤ K ∧ ((L a).slot j).taxLog (L a).d ≤ K) ∧ (L a).cover ≤ K ∧ (L a).cost ≤ K ∧ ((L a).ret.p.val : ℝ) ≤ K ∧ (∀ x : E a, (((L a).step x).q.1.val : ℝ) ≤ K) ∧ ((Finset.univ.image (fun j : I a × Bool => ((L a).slot j).ℓ)).card : ℝ) ≤ ((Finset.univ : Finset (I a × Bool)).card : ℝ) ∧ (∀ j1 j2 : I a × Bool, ((L a).slot j1).ℓ ≠ ((L a).slot j2).ℓ → δ ≤ |((L a).slot j1).ℓ - ((L a).slot j2).ℓ|) ∧ (∀ j : I a × Bool, ((L a).slot j).ℓ ≠ 0 → δ ≤ |((L a).slot j).ℓ|) ∧ (∀ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m ≠ 0 → δ ≤ |((L a).slot j).b * ((L a).slot j).m|) ∧ (∀ j : I a × Bool, ((L a).slot j).b ≠ 0 → δ ≤ |((L a).slot j).b|) ∧ (∀ j : I a × Bool, ((L a).slot j).m ≠ 0 → δ ≤ |((L a).slot j).m|) ∧ (L a).cover ≤ K * (|(L a).cost| + 1) ∧ (L a).cost ≤ K * (|(L a).cover| + 1) ∧ (∑ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m) ≤ K ∧ (∑ j : I a × Bool, (((L a).slot j).b * ((L a).slot j).m) ^ 2) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).b|) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).m|) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).ℓ|) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).taxLog (L a).d|) ≤ K ∧ (∑ x : E a, (((L a).step x).q.1.val : ℝ)) ≤ K ∧ ((L a).ret.p.val : ℝ) + (∑ x : E a, (((L a).step x).q.1.val : ℝ)) ≤ K))) := by
  classical
  intro α I E _ _ L n K δ hk hd hu h
  let D := K^4+K^2+K+1
  let M := ((n:ℝ)+1)*D
  have kn : 0 ≤ K := by linarith
  have kd : K ≤ D := by unfold D; nlinarith [sq_nonneg (K^2)]
  have sd : K^2 ≤ D := by unfold D; nlinarith [sq_nonneg (K^2)]
  have fd : K^4 ≤ D := by unfold D; nlinarith
  have dn := kn.trans kd
  have dm : D ≤ M := le_mul_of_one_le_left dn (by simp)
  have km := kd.trans dm
  have d2 : δ^2 ≤ δ := by nlinarith
  have sep (x : ℝ) (e : ∃ z : ℤ, x=z*δ) (hx : x ≠ 0) : δ ≤ |x| := by
    obtain ⟨z,rfl⟩ := e
    have hn : z ≠ 0 := by intro hz; simp [hz] at hx
    have hz : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |z| by have h := abs_pos.mpr hn; omega)
    rw [abs_mul,abs_of_pos hd]
    exact le_mul_of_one_le_left hd.le hz
  refine ⟨M,δ^2,hk.trans km,by positivity,d2.trans hu,rfl,rfl,?_⟩
  intro a
  obtain ⟨hi,he,hs,hc,ht,hp,hq⟩ := h a
  have sumle {β : Type} [Fintype β] (hb : (Finset.univ : Finset β).card ≤ n)
      (f : β → ℝ) (hf : ∀ i, f i ≤ D) : ∑ i, f i ≤ (n:ℝ)*D := by
    have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hf i)
    rw [Finset.sum_const, nsmul_eq_mul] at z
    exact z.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) dn)
  have sm : (n:ℝ)*D ≤ M := by unfold M; nlinarith
  have prod (j : I a × Bool) : |((L a).slot j).b * ((L a).slot j).m| ≤ K^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hs j).1 (hs j).2.1 (abs_nonneg _) kn
  have add (x : ℝ) : M ≤ M*(|x|+1) :=
    le_mul_of_one_le_right (kn.trans km) (by simp)
  have qsum := sumle he (fun x => (((L a).step x).q.1.val : ℝ)) (fun x => (hq x).trans kd)
  refine ⟨?_, ((le_abs_self _).trans hc).trans km, ((le_abs_self _).trans ht).trans km,
    hp.trans km, fun x => (hq x).trans km, ?_, ?_, ?_, ?_, ?_, ?_,
    (((le_abs_self _).trans hc).trans km).trans (add _),
    (((le_abs_self _).trans ht).trans km).trans (add _),
    ?_, ?_, ?_, ?_, ?_, ?_, qsum.trans sm, ?_⟩
  · intro j
    obtain ⟨b,m,l,t,_⟩ := hs j
    exact ⟨((le_abs_self _).trans (prod j)).trans (sd.trans dm),
      ((le_abs_self _).trans b).trans km, ((le_abs_self _).trans m).trans km, l.trans km,
      ((le_abs_self _).trans t).trans km⟩
  · exact_mod_cast Finset.card_image_le
  · intro j k ne
    obtain ⟨u,e⟩ := (hs j).2.2.2.2.1
    obtain ⟨v,f⟩ := (hs k).2.2.2.2.1
    apply d2.trans (sep _ _ (sub_ne_zero.mpr ne))
    exact ⟨u-v,by rw [e,f,Int.cast_sub,sub_mul]⟩
  · exact fun j ne => d2.trans (sep _ (hs j).2.2.2.2.1 ne)
  · intro j ne
    rw [sq,abs_mul]
    exact mul_le_mul (sep _ (hs j).2.2.2.2.2.1 (left_ne_zero_of_mul ne))
      (sep _ (hs j).2.2.2.2.2.2 (right_ne_zero_of_mul ne)) hd.le (abs_nonneg _)
  · exact fun j ne => d2.trans (sep _ (hs j).2.2.2.2.2.1 ne)
  · exact fun j ne => d2.trans (sep _ (hs j).2.2.2.2.2.2 ne)
  · exact (sumle hi _ (fun j => ((le_abs_self _).trans (prod j)).trans sd)).trans sm
  · refine (sumle hi _ (fun j => le_trans ?_ fd)).trans sm
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (prod j) 2
    rwa [sq_abs,←pow_mul] at h2
  · exact (sumle hi _ (fun j => (hs j).1.trans kd)).trans sm
  · exact (sumle hi _ (fun j => (hs j).2.1.trans kd)).trans sm
  · exact (sumle hi _ (fun j => (hs j).2.2.1.trans kd)).trans sm
  · exact (sumle hi _ (fun j => (hs j).2.2.2.1.trans kd)).trans sm
  · unfold M
    rw [add_mul,one_mul,add_comm]
    exact add_le_add qsum (hp.trans kd)
