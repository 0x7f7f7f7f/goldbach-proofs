import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Discrete
import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Grouped
import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Zeta
import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Positive
import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Analytic
import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Grid

theorem Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints : (by
  classical
  exact (∀ (r p K : Nat) (hp : 2 ≤ p), 0 < K →
    ∀ (M : (Fin r → Nat) → Int) (e : Fin r → Nat),
    M (fun _ => 0) = 0 →
    (∀ x i, ((x i - e i : Nat) : Int) ≤ M x) →
    (∀ x : Fin r → Nat, M x - M (fun i => x i - 1) =
      M (fun i => min (x i) K) - M (fun i => min (x i) K - 1)) →
    let k := fun (n : Fin r → Nat) (d : Nat) (i : Fin r) =>
      if hd : 0 < d then Nat.find (show ∃ a : Nat, n i ≤ d * p ^ a from
        ⟨n i, (Nat.le_of_lt Nat.lt_two_pow_self).trans
          ((Nat.pow_le_pow_left hp (n i)).trans (Nat.le_mul_of_pos_left _ hd))⟩)
      else 0
    let W := fun (n : Fin r → Nat) =>
      ((List.range (Finset.univ.sup n)).map (fun t =>
        if p ∣ t+1 then 0 else M (k n (t+1)))).sum
    let m := fun x : Fin r → Nat => M x - M (fun i => x i - 1)
    let V := fun n : Fin r → Nat =>
      ((List.range (Finset.univ.sup n)).map (fun t => m (fun i =>
       ((List.range K).filter (fun a => decide ((t+1) * p^a < n i))).length))).sum
    let B := fun (x : Fin r → ℝ) (u : Fin r × Fin K) => x u.1 / (p:ℝ)^u.2.val
    let H := fun x : Fin r → ℝ =>
      let S := Finset.univ.image (B x)
      ∑ t ∈ S, (t - ((insert 0 (S.filter (fun s => s < t))).max'
        (by exact ⟨0, Finset.mem_insert_self _ _⟩))) *
        (m (fun i => (Finset.univ.filter (fun a : Fin K => t ≤ B x (i,a))).card) : ℝ)
    let Q := {x : Fin r → ℝ | ∀ i, 0 ≤ x i}
    (∀ n d, 0 < d → ∀ i a, (a < k n d i ↔ d * p ^ a < n i)) ∧
    (∀ n : Fin r → Nat, ∀ d : Nat,
       Finset.univ.sup n < d → M (k n d) = 0 ∧
       m (fun i => ((List.range K).filter (fun a => decide (d * p^a < n i))).length) = 0) ∧
    (∀ n, W n = V n) ∧
    (∀ n, W n = W (fun i => max 1 (n i))) ∧
    (∀ n i, (((n i - 1) / p^(e i) : Nat) : Int) ≤ W n) ∧
    (∀ n : Fin r → Nat,
      let L := p^(K-1)
      let z := fun i => max 1 (n i)
      let Y := fun i (a : Fin K) => (z i - 1) / p^a.val
      let S := (Finset.univ : Finset (Fin r × Fin K)).image (fun u => Y u.1 u.2)
      let prev := fun t => (S.filter (fun s => s < t)).sup id
      (∀ i (a : Fin K), Y i a + (if z i % L = 0 then 1 else 0) =
          (z i / L) * (L / p^a.val) + (z i % L - 1) / p^a.val) ∧
      W n = ∑ t ∈ S, ((t - prev t : Nat) : Int) *
        m (fun i => (Finset.univ.filter (fun a : Fin K => t ≤ Y i a)).card)) ∧
    ContinuousOn H Q ∧
    (∀ x ∈ Q, ∀ c : ℝ, 0 ≤ c → H (fun i => c*x i) = c*H x) ∧
    (∀ x ∈ Q, ∃ w : Fin r → ℚ, ∀ y ∈ Q,
      (∀ i j, B x i ≤ B x j → B y i ≤ B y j) →
      H y = ∑ i, (w i : ℝ)*y i) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n : Fin r → Nat, |(W n : ℝ) - H (fun i => (n i : ℝ))| ≤ C) ∧
    (∀ x ∈ Q, x ≠ 0 → 0 < H x))) := by
  classical
  intro r p K hp hK M e h0 he ht k W m V B H Q
  obtain ⟨hk,hout,hV,hW,hlo⟩ := Depth.discrete r p K hp hK M e h0 he ht
  have hm : m (fun _ => 0) = 0 := by simp [m]
  have hg := Depth.grouped r p K hp hK m hm
  refine ⟨hk,hout,hV,hW,hlo,fun n => ⟨(hg n).1,(hV n).trans (hg n).2⟩,?_⟩
  let g := Depth.val (K:=K) m
  have g0 : g ∅ = 0 := by simpa [g, Depth.val] using hm
  obtain ⟨d,hd⟩ := Depth.expand g g0
  have eq : H = fun x => Depth.layer g (Depth.coords K p x) := by
    funext x
    dsimp only [H,Depth.layer,g,Depth.val]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    refine congrArg (HMul.hMul _) ?_
    apply congrArg (Int.cast : ℤ → ℝ)
    apply congrArg m
    funext i
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro a _
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  obtain ⟨cont,lin,C,hC,hbound⟩ := Depth.analytic g p d hd
  have cH : ContinuousOn H Q := by rw [eq]; exact cont
  have hlin : ∀ x ∈ Q, ∃ w : Fin r → ℚ, ∀ y ∈ Q,
      (∀ i j, B x i ≤ B x j → B y i ≤ B y j) →
      H y = ∑ i, (w i : ℝ)*y i := by rw [eq]; exact lin
  have hom : ∀ x ∈ Q, ∀ c : ℝ, 0 ≤ c → H (fun i => c*x i) = c*H x := by
    intro x hx c hc
    obtain ⟨w,hw⟩ := hlin x hx
    have hcx : (fun i => c*x i) ∈ Q := fun i => mul_nonneg hc (hx i)
    rw [hw _ hcx,hw x hx (fun _ _ h => h),Finset.mul_sum]
    · exact Finset.sum_congr rfl (fun i _ => by ring)
    intro i j hij
    dsimp only [B] at *
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hij hc
  have err : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Fin r → Nat,
      |(W n : ℝ) - H (fun i => (n i : ℝ))| ≤ C := by
    refine ⟨C,hC,fun n => ?_⟩
    let Y := fun i (a : Fin K) => (max 1 (n i) - 1) / p^a.val
    have hgrid : (W n : ℝ) = Depth.layer g (fun u => (Y u.1 u.2 : ℝ)) :=
      (congrArg (Int.cast : ℤ → ℝ) ((hV n).trans (hg n).2)).trans (Depth.grid m Y).symm
    rw [hgrid,eq]
    exact hbound _ _ (fun i => Nat.cast_nonneg _) (fun i =>
      div_nonneg (Nat.cast_nonneg _) (by positivity)) (Depth.floorDist p hp n)
  exact ⟨cH,hom,hlin,err,Depth.approxPos r p K hp e m W hlo cH hom err⟩
