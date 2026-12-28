import Mathlib

/-!
换位平均与同层连通性的部分论证沿用已核验的 L-goldbach-digital-symmetric-layers。
先分解任意符号的层内平方离差，再证明有限实节点的降次判据，最后合并成稳定性判据。
-/

open Finset Polynomial
namespace DigitSieve.Layers
noncomputable section
variable {n : ℕ}

/-- 次数不超过 d 的多线性多项式在集合指示向量上的值。 -/
def value (d : ℕ) (c : Finset (Fin n) → ℝ) (x : Finset (Fin n)) :=
  ∑ u ∈ x.powerset, if u.card ≤ d then c u else 0

/-- 每个点都取其层号对应的权重，允许正负号。 -/
def quad (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) (c : Finset (Fin n) → ℝ) :=
  ∑ x ∈ s.powerset, W x.card * (value d c x)^2

/-- 只测试同阶系数相同的多项式。 -/
def Radial (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) :=
  ∀ b : ℕ → ℝ, quad s d W (fun u => b u.card) ≤ 0
private theorem layers (s : Finset (Fin n)) (f : ℕ → ℝ) :
    (∑ x ∈ s.powerset, f x.card) =
    ∑ k ∈ range (s.card + 1), (s.card.choose k : ℝ) * f k := by
  rw [sum_powerset]
  refine sum_congr rfl (fun k hk => ?_)
  calc
    _ = ∑ _x ∈ powersetCard k s, f k :=
      sum_congr rfl fun x hx => congrArg f (mem_powersetCard.mp hx).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard]

private def poly (d : ℕ) (b : ℕ → ℝ) (k : ℕ) :=
  ∑ a ∈ range (k + 1), (k.choose a : ℝ) * (if a ≤ d then b a else 0)
private theorem radial_eq (s : Finset (Fin n)) (d : ℕ) (W b : ℕ → ℝ) :
    quad s d W (fun u => b u.card) =
    ∑ k ∈ range (s.card+1), (s.card.choose k : ℝ) * (W k * (poly d b k)^2) := by
  rw [← layers s (fun k => W k * (poly d b k)^2)]
  unfold quad
  refine sum_congr rfl fun x hx => ?_
  have h : value d (fun u => b u.card) x = poly d b x.card :=
    layers x (fun a => if a ≤ d then b a else 0)
  rw [h]

private theorem step_choose {m k : ℕ} (hk : k ≤ m) :
    ((m+1).choose (k+1) : ℝ) * (k+1 : ℝ) = (m.choose k : ℝ) * (m+1 : ℝ) := by
  have h : (m+1).choose (k+1) * (k+1) = m.choose k * (m+1) := by
    rw [Nat.choose_succ_succ, add_mul, Nat.choose_succ_right_eq, ← mul_add]
    congr 1
    omega
  exact_mod_cast h

/-- 对所有多线性系数作平方检验，权重按点给出。 -/
def Full (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) :=
  ∀ c, quad s d W c ≤ 0

/-- 在一条分层链上检验实一元多项式。 -/
def Line (m d : ℕ) (W : ℕ → ℝ) :=
  ∀ p : ℝ[X], p.natDegree ≤ d →
    ∑ k ∈ range (m+1), (m.choose k : ℝ) * (W k * (p.eval (k:ℝ))^2) ≤ 0

-- 二项式基与幂基描述同一类函数，递归时先去掉常数项。
private def lower (b : ℕ → ℝ) (a : ℕ) := b (a+1) / (a+1 : ℝ)
private theorem poly_step (d k : ℕ) (b : ℕ → ℝ) :
    poly (d+1) b (k+1) = b 0 + (k+1 : ℝ) * poly d (lower b) k := by
  unfold poly
  rw [sum_range_succ' _ (k+1)]
  simp only [Nat.zero_le, ite_true, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.add_le_add_iff_right]
  rw [add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  by_cases h : a ≤ d
  · rw [ite_eq_left h, ite_eq_left h]
    unfold lower
    have ht := step_choose (Nat.le_of_lt_succ (mem_range.mp ha))
    have hn : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linear_combination b (a+1) * ht
  · simp [h]

private theorem to_poly (d : ℕ) (b : ℕ → ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ k : ℕ, p.eval (k:ℝ) = poly d b k := by
  induction d generalizing b with
  | zero =>
    refine ⟨C (b 0), by simp, fun k => ?_⟩
    unfold poly
    rw [sum_range_succ']
    simp
  | succ d ih =>
    obtain ⟨q,hq,he⟩ := ih (lower b)
    refine ⟨C (b 0) + X * q.comp (X - 1), ?_, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      simp only [natDegree_comp, natDegree_X, ← C_1, natDegree_X_sub_C]
      omega
    · rintro (_|k)
      · simp [poly]
      · rw [poly_step]
        simp [eval_comp,he]

private theorem from_poly (d : ℕ) (p : ℝ[X]) (h : p.natDegree ≤ d) :
    ∃ b : ℕ → ℝ, ∀ k : ℕ, p.eval (k:ℝ) = poly d b k := by
  induction d generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0,fun k => ?_⟩
    unfold poly
    rw [sum_range_succ',eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)]
    simp
  | succ d ih =>
    have hq : (p.divX.comp (X+1)).natDegree ≤ d := by
      rw [natDegree_comp, ← C_1, natDegree_X_add_C, mul_one]
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro N hN
      rw [coeff_divX]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    obtain ⟨b,hb⟩ := ih _ hq
    let f : ℕ → ℝ := fun k => if k = 0 then p.coeff 0 else (k:ℝ) * b (k-1)
    have he : lower f = b := by
      funext a
      simp [lower,f]
      field_simp
    refine ⟨f, ?_⟩
    rintro (_|k)
    · have ht := congrArg (fun q : ℝ[X] => q.eval 0) (divX_mul_X_add p)
      simpa [poly,f] using ht.symm
    · rw [poly_step,he,← hb,eval_comp]
      have ht := congrArg (fun q : ℝ[X] => q.eval ((k:ℝ)+1)) (divX_mul_X_add p)
      simp only [eval_add, eval_mul, eval_X, eval_C] at ht
      simp [f]
      linarith

theorem radial_iff_line (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) :
    Radial s d W ↔ Line s.card d W := by
  constructor
  · intro h p hp
    obtain ⟨b,hb⟩ := from_poly d p hp
    simpa only [radial_eq,hb] using h b
  · intro h b
    obtain ⟨p,hp,hb⟩ := to_poly d b
    simpa only [radial_eq,hb] using h p hp

-- 交换一对坐标，逐项跟踪系数能量和检验值的变化。
private def balance (i j : Fin n) (c : Finset (Fin n) → ℝ) (u : Finset (Fin n)) :=
  if i ∈ u then
    if j ∈ u then c u else (c u + c (insert j (u.erase i))) / 2
  else if j ∈ u then (c (insert i (u.erase j)) + c u) / 2 else c u

private theorem four {i j : Fin n} {t : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t) (f : Finset (Fin n) → ℝ) :
    ∑ x ∈ (insert i (insert j t)).powerset, f x =
    ∑ x ∈ t.powerset, (f x + f (insert j x) + (f (insert i x) + f (insert i (insert j x)))) := by
  have hi' : i ∉ insert j t := by simp [hij,hi]
  rw [sum_powerset_insert hi' f, sum_powerset_insert hj, sum_powerset_insert hj,
      sum_add_distrib, sum_add_distrib, sum_add_distrib]

private theorem at_pair {i j : Fin n} {x : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ x) (hj : j ∉ x) (c : Finset (Fin n) → ℝ) :
    balance i j c x = c x ∧
    balance i j c (insert i x) = (c (insert i x) + c (insert j x)) / 2 ∧
    balance i j c (insert j x) = (c (insert i x) + c (insert j x)) / 2 ∧
    balance i j c (insert i (insert j x)) = c (insert i (insert j x)) := by
  simp [balance,hi,hj,hij,hij.symm]

private theorem expand_one {i : Fin n} {x : Finset (Fin n)} (hi : i ∉ x)
    (c : Finset (Fin n) → ℝ) (d : ℕ) :
    value (d+1) c (insert i x) = value (d+1) c x + value d (fun u => c (insert i u)) x := by
  unfold value
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have h : i ∉ u := fun e => hi (mem_powerset.mp hu e)
  simp [card_insert_of_notMem h]

private theorem balance_eval {i j : Fin n} {x : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ x) (hj : j ∉ x) (c : Finset (Fin n) → ℝ) (d : ℕ) :
    let w := value (d+1) (balance i j c)
    let v := value (d+1) c
    w x = v x ∧
    w (insert i x) = (v (insert i x) + v (insert j x)) / 2 ∧
    w (insert j x) = (v (insert i x) + v (insert j x)) / 2 ∧
    w (insert i (insert j x)) = v (insert i (insert j x)) := by
  dsimp only
  have hp (u) (hu : u ∈ x.powerset) :=
    at_pair hij (show i ∉ u from fun e => hi (mem_powerset.mp hu e))
      (fun e => hj (mem_powerset.mp hu e)) c
  have he : value (d+1) (balance i j c) x = value (d+1) c x := by
    unfold value
    exact sum_congr rfl fun u hu => by rw [(hp u hu).1]
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [expand_one hi, he, expand_one hi, expand_one hj]
    have h : value d (fun u => balance i j c (insert i u)) x =
        (value d (fun u => c (insert i u)) x + value d (fun u => c (insert j u)) x) / 2 := by
      unfold value
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun u hu => ?_
      dsimp only
      rw [(hp u hu).2.1]
      split <;> ring
    rw [h]
    ring
  · rw [expand_one hj, he, expand_one hi, expand_one hj]
    have h : value d (fun u => balance i j c (insert j u)) x =
        (value d (fun u => c (insert i u)) x + value d (fun u => c (insert j u)) x) / 2 := by
      unfold value
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun u hu => ?_
      dsimp only
      rw [(hp u hu).2.2.1]
      split <;> ring
    rw [h]
    ring
  · unfold value
    rw [four hij hi hj, four hij hi hj]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨h0,h1,h2,h3⟩ := hp u hu
    have ha : i ∉ u := fun e => hi (mem_powerset.mp hu e)
    have hb : j ∉ u := fun e => hj (mem_powerset.mp hu e)
    rw [h0,h1,h2,h3,card_insert_of_notMem ha,card_insert_of_notMem hb]
    by_cases ht : u.card+1 ≤ d+1 <;> simp only [ht,ite_true,ite_false]
    ring

private def energy (s : Finset (Fin n)) (W : ℕ → ℝ) (f : Finset (Fin n) → ℝ) :=
  ∑ x ∈ s.powerset, W x.card * (f x)^2

private theorem energy_gap {i j : Fin n} {t : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t) (W : ℕ → ℝ)
    (v w : Finset (Fin n) → ℝ)
    (he : ∀ x ⊆ t, w x = v x ∧
      w (insert i x) = (v (insert i x) + v (insert j x)) / 2 ∧
      w (insert j x) = (v (insert i x) + v (insert j x)) / 2 ∧
      w (insert i (insert j x)) = v (insert i (insert j x))) :
    energy (insert i (insert j t)) W v - energy (insert i (insert j t)) W w =
    (∑ x ∈ t.powerset, W (x.card+1) * (v (insert i x) - v (insert j x))^2) / 2 := by
  unfold energy
  rw [four hij hi hj, four hij hi hj, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun x hx => ?_
  have hu := mem_powerset.mp hx
  obtain ⟨h0,h1,h2,h3⟩ := he x hu
  rw [h0,h1,h2,h3,card_insert_of_notMem (show i ∉ x from fun e => hi (hu e)),
    card_insert_of_notMem (show j ∉ x from fun e => hj (hu e))]
  ring

private theorem quad_gap {i j : Fin n} {t : Finset (Fin n)}
    (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t) (W : ℕ → ℝ)
    (d : ℕ) (c : Finset (Fin n) → ℝ) :
    quad (insert i (insert j t)) (d+1) W c -
    quad (insert i (insert j t)) (d+1) W (balance i j c) =
    quad t d (fun k => W (k+1)) (fun u => c (insert i u) - c (insert j u)) / 2 := by
  refine (energy_gap hij hi hj W (value (d+1) c) (value (d+1) (balance i j c))
    (fun x hx => balance_eval hij (fun e => hi (hx e)) (fun e => hj (hx e)) c d)).trans ?_
  unfold quad
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have hu := mem_powerset.mp hx
  have h : value (d+1) c (insert i x) - value (d+1) c (insert j x) =
      value d (fun u => c (insert i u) - c (insert j u)) x := by
    rw [expand_one (show i ∉ x from fun e => hi (hu e)),
        expand_one (show j ∉ x from fun e => hj (hu e)), add_sub_add_left_eq_sub]
    unfold value
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    split <;> simp
  rw [h]

-- 把相邻换位不变性推广到每个等势层。
private def EqualPairs (s : Finset (Fin n)) (b : Finset (Fin n) → ℝ) :=
  ∀ (i j : Fin n) (t : Finset (Fin n)), i ≠ j → i ∉ t → j ∉ t →
    s = insert i (insert j t) → ∀ x ⊆ t, b (insert i x) = b (insert j x)

private theorem by_card {s : Finset (Fin n)} {b : Finset (Fin n) → ℝ} (hp : EqualPairs s b)
    (u v : Finset (Fin n)) (hu : u ⊆ s) (hv : v ⊆ s) (hc : u.card = v.card) : b u = b v := by
  suffices h : ∀ m : ℕ, ∀ x ⊆ s, x.card = v.card → (x \ v).card ≤ m → b x = b v from
    h _ u hu hc le_rfl
  intro m
  induction m with
  | zero =>
    intro x hx he hz
    have hsub : x ⊆ v := by
      intro a ha
      by_contra hn
      have hpos := card_pos.mpr (show (x \ v).Nonempty from ⟨a,mem_sdiff.mpr ⟨ha,hn⟩⟩)
      omega
    rw [eq_of_subset_of_card_le hsub he.ge]
  | succ m ih =>
    intro x hx he hm
    by_cases heq : x = v
    · rw [heq]
    obtain ⟨i,hi,hin⟩ := Finset.not_subset.mp
      (show ¬ x ⊆ v from fun h => heq (eq_of_subset_of_card_le h he.ge))
    obtain ⟨j,hj,hjn⟩ := Finset.not_subset.mp
      (show ¬ v ⊆ x from fun h => heq (eq_of_subset_of_card_le h he.le).symm)
    have hij : i ≠ j := fun h => hin (h.symm ▸ hj)
    let t := (s.erase i).erase j
    have hs : s = insert i (insert j t) := by
      unfold t
      rw [insert_erase (mem_erase.mpr ⟨hij.symm,hv hj⟩),insert_erase (hx hi)]
    have hxj : j ∉ x.erase i := fun h => hjn (mem_erase.mp h).2
    have hxt : x.erase i ⊆ t := subset_erase.mpr
      ⟨subset_erase.mpr ⟨(erase_subset _ _).trans hx, notMem_erase _ _⟩,hxj⟩
    have hpair := hp i j t hij (by simp [t]) (by simp [t]) hs (x.erase i) hxt
    rw [insert_erase hi] at hpair
    refine hpair.trans (ih _ (insert_subset (hv hj) ((erase_subset i x).trans hx)) ?_ ?_)
    · rw [card_insert_of_notMem hxj, card_erase_add_one hi, he]
    · have hdiff : x.erase i \ v = (x \ v).erase i := by
        ext a
        simp [and_assoc]
      rw [insert_sdiff_of_mem _ hj, hdiff, card_erase_of_mem (mem_sdiff.mpr ⟨hi,hin⟩)]
      omega

private theorem represent {s : Finset (Fin n)} {b : Finset (Fin n) → ℝ}
    (hp : EqualPairs s b) : ∃ f : ℕ → ℝ, ∀ u ⊆ s, b u = f u.card := by
  have h (k : ℕ) : ∃ z : ℝ, ∀ u ⊆ s, u.card = k → b u = z := by
    by_cases hex : ∃ v ⊆ s, v.card = k
    · obtain ⟨v,hv,hk⟩ := hex
      exact ⟨b v, fun u hu he => by_card hp u v hu hv (he.trans hk.symm)⟩
    · exact ⟨0, fun u hu he => False.elim (hex ⟨u,hu,he⟩)⟩
  choose f hf using h
  exact ⟨f, fun u hu => hf u.card u hu rfl⟩

-- 从不降低检验值的系数中，取欧氏范数最小者。
private def box (M : ℝ) : Set (Finset (Fin n) → ℝ) :=
  Set.Icc (fun _ => -M) (fun _ => M)
private theorem in_box {M : ℝ} {b : Finset (Fin n) → ℝ} (hb : b ∈ box M) (i j : Fin n) :
    balance i j b ∈ box M := by
  have hl (u) : -M ≤ b u := hb.1 u
  have hr (u) : b u ≤ M := hb.2 u
  have hl' (u v) : -M ≤ (b u + b v)/2 := by linarith [hl u,hl v]
  have hr' (u v) : (b u + b v)/2 ≤ M := by linarith [hr u,hr v]
  constructor
  · intro u
    change -M ≤ balance i j b u
    unfold balance
    split_ifs <;> first | apply hl | apply hl'
  · intro u
    change balance i j b u ≤ M
    unfold balance
    split_ifs <;> first | apply hr | apply hr'

private theorem cont_value (d : ℕ) (x : Finset (Fin n)) :
    Continuous (fun c => value d c x) := by
  unfold value
  apply continuous_finsetSum
  intro u _
  by_cases he : u.card ≤ d
  · simp only [he,ite_true]
    exact continuous_apply _
  · simp only [he,ite_false]
    exact continuous_const

private theorem cont_quad (s : Finset (Fin n)) (W : ℕ → ℝ) (d : ℕ) :
    Continuous (quad s d W) := by
  unfold quad
  apply continuous_finsetSum
  intro x _
  exact continuous_const.mul ((cont_value d x).pow 2)

private theorem best (s : Finset (Fin n)) (J : (Finset (Fin n) → ℝ) → ℝ) (hq : Continuous J)
    (c : Finset (Fin n) → ℝ) :
    ∃ b, J c ≤ J b ∧
      ∀ i j, J b ≤ J (balance i j b) →
        energy s (fun _ => 1) b ≤ energy s (fun _ => 1) (balance i j b) := by
  let M := ∑ u, |c u|
  let K := box M ∩ {b | J c ≤ J b}
  have hM (u) : |c u| ≤ M :=
    single_le_sum (f := fun x => |c x|) (fun _ _ => abs_nonneg _) (mem_univ u)
  have hc : c ∈ K := ⟨⟨fun u => (abs_le.mp (hM u)).1,fun u => (abs_le.mp (hM u)).2⟩, le_refl (J c)⟩
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const hq)
  have hf : Continuous (energy s (fun _ => 1)) := by
    unfold energy
    apply continuous_finsetSum
    intro x hx
    exact continuous_const.mul ((continuous_apply x).pow 2)
  obtain ⟨b,hb,hmin⟩ := hk.exists_isMinOn ⟨c,hc⟩ hf.continuousOn
  have hbc : J c ≤ J b := hb.2
  exact ⟨b,hbc,fun i j hij => hmin ⟨in_box hb.1 i j,hbc.trans hij⟩⟩

private theorem force_eq {s : Finset (Fin n)} {W : ℕ → ℝ} {d : ℕ}
    {b : Finset (Fin n) → ℝ}
    (hmin : ∀ i j (t : Finset (Fin n)), i ≠ j → i ∉ t → j ∉ t → s = insert i (insert j t) →
      quad s (d+1) W b ≤ quad s (d+1) W (balance i j b) →
      energy s (fun _ => 1) b ≤ energy s (fun _ => 1) (balance i j b))
    (hlow : ∀ t : Finset (Fin n), s.card = t.card+2 →
      ∀ c, quad t d (fun k => W (k+1)) c ≤ 0) : EqualPairs s b := by
  intro i j t hij hi hj hs x hx
  have hcard : s.card = t.card+2 := by
    rw [hs,card_insert_of_notMem (show i ∉ insert j t by simp [hij,hi]),card_insert_of_notMem hj]
  have hle : quad s (d+1) W b ≤ quad s (d+1) W (balance i j b) := by
    rw [← sub_nonpos,hs,quad_gap hij hi hj]
    exact div_nonpos_of_nonpos_of_nonneg (hlow t hcard _) (by norm_num)
  have hg := sub_nonpos.mpr (hmin i j t hij hi hj hs hle)
  rw [hs,energy_gap hij hi hj _ b (balance i j b)
    (fun y hy => at_pair hij (fun e => hi (hy e)) (fun e => hj (hy e)) b)] at hg
  simp only [one_mul] at hg
  have hu := single_le_sum (f := fun y => (b (insert i y) - b (insert j y))^2)
    (fun _ _ => sq_nonneg _) (mem_powerset.mpr hx)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith only [hu,hg]) (sq_nonneg _)))

/-- 若删去任意一对坐标后降一次的检验成立，则只需再检查本层的对称系数。 -/
private theorem assemble (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ)
    (hr : Radial s d W)
    (hlow : ∀ t : Finset (Fin n), s.card = t.card+2 → 0 < d →
      Full t (d-1) (fun k => W (k+1))) : Full s d W := by
  intro c
  cases d with
  | zero =>
    apply le_trans _ (hr (fun _ => c ∅))
    unfold quad
    refine le_of_eq (sum_congr rfl fun x hx => ?_)
    have he : value 0 c x = value 0 (fun _ => c ∅) x := by
      unfold value
      refine sum_congr rfl fun u hu => ?_
      by_cases h : u.card ≤ 0
      · rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
      · simp [h]
    rw [he]
  | succ d =>
    obtain ⟨b,hbc,hmin⟩ := best s _ (cont_quad s W (d+1)) c
    obtain ⟨f,hf⟩ := represent (force_eq (W := W) (d := d)
      (fun i j _ _ _ _ _ => hmin i j) (fun t ht => hlow t ht (by omega)))
    refine hbc.trans (le_trans ?_ (hr f))
    unfold quad
    refine le_of_eq (sum_congr rfl fun x hx => ?_)
    have he : value (d+1) b x = value (d+1) (fun u => f u.card) x := by
      unfold value
      refine sum_congr rfl fun u hu => ?_
      rw [hf u ((mem_powerset.mp hu).trans (mem_powerset.mp hx))]
    rw [he]

-- 在一对坐标上乘以差函数，其余位置使用任意系数。
private def anti (i j : Fin n) (c : Finset (Fin n) → ℝ) (u : Finset (Fin n)) : ℝ :=
  if i ∈ u then (if j ∈ u then 0 else c (u.erase i))
  else if j ∈ u then -c (u.erase j) else 0

private theorem anti_balance {i j : Fin n} (hij : i ≠ j) (c : Finset (Fin n) → ℝ) :
    balance i j (anti i j c) = fun _ => 0 := by
  funext u
  by_cases h1 : i ∈ u <;> by_cases h2 : j ∈ u <;>
    simp [balance,anti,h1,h2,hij,hij.symm]

private theorem anti_quad {i j : Fin n} {t : Finset (Fin n)} {d : ℕ} {W : ℕ → ℝ}
    (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t) (c : Finset (Fin n) → ℝ) :
    quad (insert i (insert j t)) (d+1) W (anti i j c) =
      2 * quad t d (fun k => W (k+1)) c := by
  let b := anti i j c
  have he : balance i j b = fun _ => 0 := anti_balance hij c
  have hd : (fun u => b (insert i u) - b (insert j u)) =
      (fun u => if i ∉ u ∧ j ∉ u then 2*c u else b (insert i u) - b (insert j u)) := by
    funext u
    split
    · next hh =>
        simp [b,anti,hh.1,hh.2,hij,hij.symm]
        ring
    · rfl
  have hn := quad_gap hij hi hj W d b
  rw [he,hd] at hn
  have hzero : quad (insert i (insert j t)) (d+1) W (fun _ => 0) = 0 := by
    simp [quad,value]
  rw [hzero,sub_zero] at hn
  let a := fun u => if i ∉ u ∧ j ∉ u then 2*c u else b (insert i u) - b (insert j u)
  have hv (x) (hx : x ∈ t.powerset) : value d a x = 2 * value d c x := by
    unfold value
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hsub := (mem_powerset.mp hu).trans (mem_powerset.mp hx)
    have hi' : i ∉ u := fun e => hi (hsub e)
    have hj' : j ∉ u := fun e => hj (hsub e)
    simp [a,hi',hj',mul_ite]
  have hq : quad t d (fun k => W (k+1)) a = 4 * quad t d (fun k => W (k+1)) c := by
    unfold quad
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [hv x hx]
    ring
  change quad _ _ _ b = quad t d (fun k => W (k+1)) a / 2 at hn
  rw [hq] at hn
  exact hn.trans (by ring)

private theorem detach {i j : Fin n} {t : Finset (Fin n)} {d : ℕ} {W : ℕ → ℝ}
    (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t)
    (h : Full (insert i (insert j t)) (d+1) W) : Full t d (fun k => W (k+1)) := by
  intro c
  have he := h (anti i j c)
  rw [anti_quad hij hi hj c] at he
  linarith

private theorem full_line {s : Finset (Fin n)} {d : ℕ} {W : ℕ → ℝ}
    (h : Full s d W) : Line s.card d W :=
  (radial_iff_line s d W).mp (fun _ => h _)

private theorem strip {s : Finset (Fin n)} {d : ℕ} {W : ℕ → ℝ}
    (h : Full s (d+1) W) (hs : 2 ≤ s.card) :
    ∃ t : Finset (Fin n), s.card = t.card+2 ∧ Full t d (fun k => W (k+1)) := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hs
  let t := (s.erase i).erase j
  have he : s = insert i (insert j t) := by
    unfold t
    rw [insert_erase (mem_erase.mpr ⟨hij.symm,hj⟩),insert_erase hi]
  have hi' : i ∉ t := by simp [t]
  have hj' : j ∉ t := by simp [t]
  refine ⟨t,?_,detach hij hi' hj' (he ▸ h)⟩
  conv => lhs; rw [he]
  rw [card_insert_of_notMem (show i ∉ insert j t by simp [hij,hi']),card_insert_of_notMem hj']

/-- 任意符号的层权都可以精确分解。第 j 项删去 j 对坐标，每对强制有且仅有一位为一。 -/
theorem full_iff_lines (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) :
    Full s d W ↔
      ∀ j : ℕ, j ≤ d → 2*j ≤ s.card → Line (s.card-2*j) (d-j) (fun k => W (k+j)) := by
  induction d generalizing s W with
  | zero =>
    constructor
    · intro h j hj _
      have : j = 0 := by omega
      simpa [this] using full_line h
    · intro h
      apply assemble s 0 W
      · exact (radial_iff_line s 0 W).mpr (by simpa using h 0 le_rfl (by omega))
      · intro _ _ hd
        omega
  | succ d ih =>
    constructor
    · intro h j hj hk
      cases j with
      | zero => simpa using full_line h
      | succ j =>
        obtain ⟨t,hs,ht⟩ := strip h (by omega)
        have ht' := (ih t _).mp ht j (by omega) (by omega)
        rw [show s.card - 2*(j+1) = t.card - 2*j by omega,
            show d+1-(j+1) = d-j by omega]
        simpa only [Nat.add_assoc] using ht'
    · intro h
      apply assemble s (d+1) W
      · exact (radial_iff_line s _ _).mpr (by simpa using h 0 (by omega) (by omega))
      · intro t ht _
        apply (ih t _).mpr
        intro j hj hk
        have he := h (j+1) (by omega) (by omega)
        rw [show s.card - 2*(j+1) = t.card - 2*j by omega,
            show d+1-(j+1) = d-j by omega] at he
        simpa only [Nat.add_assoc] using he

private theorem trim_sum (m : ℕ) (W f : ℕ → ℝ) :
    (∑ k ∈ range (m+2+1), ((m+2).choose k : ℝ) *
      (W k * ((k:ℝ) * ((m+2:ℝ)-k) * f k))) =
    ((m+2:ℝ)*(m+1:ℝ)) *
      (∑ k ∈ range (m+1), (m.choose k : ℝ) * (W (k+1) * f (k+1))) := by
  rw [sum_range_succ' _ (m+2), sum_range_succ _ (m+1)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rw [show (m:ℝ)+2-(m+1+1) = 0 by ring]
  simp only [mul_zero, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m+1 := (mem_range.mp hk).le
  have h1 := step_choose hk'
  push_cast at h1
  have h2 := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_succ_eq m k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk', Nat.cast_add, Nat.cast_one] at h2
  linear_combination
    W (k+1) * f (k+1) * ((m:ℝ)+1-k) * h1 -
    W (k+1) * f (k+1) * ((m:ℝ)+2) * h2

/-- 层内一对坐标取不同值的比例，省略与层号无关的常数。 -/
def kernel (m k : ℕ) : ℝ := (k:ℝ) * ((m:ℝ)-k)

/-- 用原来的坐标表示去掉一对坐标后的检验。 -/
theorem line_iff_kernel (m d : ℕ) (W : ℕ → ℝ) :
    Line m d (fun k => W (k+1)) ↔ ∀ q : ℝ[X], q.natDegree ≤ d →
      ∑ k ∈ range (m+2+1), ((m+2).choose k : ℝ) *
        (W k * (kernel (m+2) k * (q.eval (k:ℝ))^2)) ≤ 0 := by
  have hsum (q : ℝ[X]) :
      (∑ k ∈ range (m+2+1), ((m+2).choose k : ℝ) *
        (W k * (kernel (m+2) k * (q.eval (k:ℝ))^2))) =
      ((m+2:ℝ)*(m+1:ℝ)) *
        (∑ k ∈ range (m+1), (m.choose k : ℝ) * (W (k+1) * (q.eval ((k+1:ℕ):ℝ))^2)) := by
    unfold kernel
    push_cast
    simpa using trim_sum m W (fun k => (q.eval (k:ℝ))^2)
  constructor
  · intro h q hq
    have he := h (q.comp (X+1)) (by rw [natDegree_comp,← C_1,natDegree_X_add_C,mul_one];exact hq)
    rw [hsum]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    simpa [eval_comp] using he
  · intro h q hq
    have he := h (q.comp (X-1)) (by rw [natDegree_comp,← C_1,natDegree_X_sub_C,mul_one];exact hq)
    rw [hsum] at he
    simpa [eval_comp] using nonpos_of_mul_nonpos_right he (by positivity)

/-- 固定一层的总和，未除以该层大小。 -/
def layerSum (s : Finset (Fin n)) (d : ℕ) (c : Finset (Fin n) → ℝ) (k : ℕ) :=
  ∑ x ∈ powersetCard k s, value d c x

/-- 每层平方和中由均值贡献的部分。 -/
def meanEnergy (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) (c : Finset (Fin n) → ℝ) :=
  ∑ k ∈ range (s.card+1), W k * (layerSum s d c k)^2 / (s.card.choose k : ℝ)

/-- 点权加权的层内离差平方和。 -/
def spread (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) (c : Finset (Fin n) → ℝ) :=
  quad s d W c - meanEnergy s d W c

theorem spread_eq (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) (c : Finset (Fin n) → ℝ) :
    spread s d W c =
      ∑ k ∈ range (s.card+1), ∑ x ∈ powersetCard k s,
        W k * (value d c x - layerSum s d c k / (s.card.choose k : ℝ))^2 := by
  unfold spread quad meanEnergy
  rw [sum_powerset,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  let t := (s.card.choose k : ℝ)
  let v := layerSum s d c k
  have ht : 0 < t := by
    unfold t
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))
  have he : (∑ x ∈ powersetCard k s, W k * (value d c x - v/t)^2) =
      ∑ x ∈ powersetCard k s, (W x.card * (value d c x)^2 -
        (2*W k*v/t) * value d c x + W k * (v/t)^2) := by
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_powersetCard.mp hx).2]
    ring
  rw [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_powersetCard]
  change _ - W k * v^2 / t = _ - (2*W k*v/t) * v + t * (W k * (v/t)^2)
  field_simp
  ring

private theorem sum_balance {i j : Fin n} {t : Finset (Fin n)} (k d : ℕ)
    (c : Finset (Fin n) → ℝ) (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t) :
    layerSum (insert i (insert j t)) (d+1) (balance i j c) k =
    layerSum (insert i (insert j t)) (d+1) c k := by
  unfold layerSum
  rw [powersetCard_eq_filter,sum_filter,sum_filter,four hij hi hj,four hij hi hj]
  refine sum_congr rfl fun x hx => ?_
  have hu := mem_powerset.mp hx
  have ha : i ∉ x := fun e => hi (hu e)
  have hb : j ∉ x := fun e => hj (hu e)
  obtain ⟨h0,h1,h2,h3⟩ := balance_eval hij ha hb c d
  rw [h0,h1,h2,h3,card_insert_of_notMem ha,card_insert_of_notMem hb]
  by_cases ht : x.card + 1 = k <;> simp only [ht,ite_true,ite_false]
  ring

private theorem mean_balance {i j : Fin n} {t : Finset (Fin n)} (W : ℕ → ℝ) (d : ℕ)
    (c : Finset (Fin n) → ℝ) (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t) :
    meanEnergy (insert i (insert j t)) (d+1) W (balance i j c) =
    meanEnergy (insert i (insert j t)) (d+1) W c := by
  unfold meanEnergy
  exact sum_congr rfl fun k _ => by rw [sum_balance k d c hij hi hj]

private theorem cont_mean (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) :
    Continuous (meanEnergy s d W) := by
  unfold meanEnergy
  apply continuous_finsetSum
  intro k _
  have h : Continuous (fun c => layerSum s d c k) :=
    continuous_finsetSum _ fun x _ => cont_value _ _
  exact (continuous_const.mul (h.pow 2)).div_const _

private theorem cont_spread (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) :
    Continuous (spread s d W) := (cont_quad s W d).sub (cont_mean s d W)

private theorem same_spread {s : Finset (Fin n)} {b : Finset (Fin n) → ℝ}
    (hp : EqualPairs s b) (d : ℕ) (W : ℕ → ℝ) : spread s d W b = 0 := by
  obtain ⟨f,hf⟩ := represent hp
  rw [spread_eq]
  refine sum_eq_zero fun k hk => ?_
  have hc : (s.card.choose k:ℝ) ≠ 0 :=
    (show 0 < (s.card.choose k:ℝ) by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))).ne'
  have he (x) (hx : x ∈ powersetCard k s) : value d b x = poly d f k := by
    have h := mem_powersetCard.mp hx
    rw [← h.2]
    refine Eq.trans ?_ (layers x (fun a => if a ≤ d then f a else 0))
    unfold value
    refine sum_congr rfl fun u hu => ?_
    rw [hf u ((mem_powerset.mp hu).trans h.1)]
  have hs : layerSum s d b k = (s.card.choose k:ℝ) * poly d f k := by
    unfold layerSum
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_powersetCard]
  refine sum_eq_zero fun x hx => ?_
  rw [he x hx,hs,mul_div_cancel_left₀ _ hc]
  ring

private theorem spread_assemble {s : Finset (Fin n)} {d : ℕ} {W : ℕ → ℝ}
    (hlow : ∀ t : Finset (Fin n), s.card = t.card+2 → Full t d (fun k => W (k+1))) :
    ∀ c, spread s (d+1) W c ≤ 0 := by
  intro c
  obtain ⟨b,hbc,hmin⟩ := best s _ (cont_spread s (d+1) W) c
  have he : EqualPairs s b := by
    refine force_eq (d := d) (W := W) ?_ hlow
    intro i j t hij hi hj hs h
    apply hmin
    unfold spread
    rw [hs] at h ⊢
    rw [mean_balance W d b hij hi hj]
    exact sub_le_sub h le_rfl
  exact hbc.trans (same_spread he (d+1) W).le

private theorem centered_detach {s : Finset (Fin n)} {d : ℕ} {W : ℕ → ℝ}
    (h : ∀ c, (∀ V, meanEnergy s (d+1) V c = 0) → quad s (d+1) W c ≤ 0)
    (hs : 2 ≤ s.card) :
    ∃ t : Finset (Fin n), s.card = t.card+2 ∧ Full t d (fun k => W (k+1)) := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hs
  let t := (s.erase i).erase j
  have he : s = insert i (insert j t) := by
    unfold t
    rw [insert_erase (mem_erase.mpr ⟨hij.symm,hj⟩),insert_erase hi]
  have hi' : i ∉ t := by simp [t]
  have hj' : j ∉ t := by simp [t]
  refine ⟨t,?_,?_⟩
  · conv => lhs; rw [he]
    rw [card_insert_of_notMem (show i ∉ insert j t by simp [hij,hi']),card_insert_of_notMem hj']
  intro c
  have hz (V : ℕ → ℝ) : meanEnergy s (d+1) V (anti i j c) = 0 := by
    rw [he,← mean_balance V d _ hij hi' hj',anti_balance hij c]
    simp [meanEnergy,layerSum,value]
  have hu := h (anti i j c) hz
  rw [he,anti_quad hij hi' hj' c] at hu
  linarith

private theorem spread_detach {s : Finset (Fin n)} {d : ℕ} {W : ℕ → ℝ}
    (h : ∀ c, spread s (d+1) W c ≤ 0) (hs : 2 ≤ s.card) :
    ∃ t : Finset (Fin n), s.card = t.card+2 ∧ Full t d (fun k => W (k+1)) :=
  centered_detach (fun c hc => by simpa [spread,hc] using h c) hs

/-- 对层内离差作检验恰好删去首项，对其他项没有任何损失。 -/
theorem spread_iff_lines (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) :
    (∀ c, spread s (d+1) W c ≤ 0) ↔
      ∀ j : ℕ, j ≤ d → 2*(j+1) ≤ s.card →
        Line (s.card-2*(j+1)) (d-j) (fun k => W (k+(j+1))) := by
  constructor
  · intro h j hj hk
    obtain ⟨t,ht,hh⟩ := spread_detach h (by omega)
    rw [show s.card-2*(j+1) = t.card-2*j by omega]
    exact (full_iff_lines t d _).mp hh j hj (by omega)
  · intro h
    apply spread_assemble
    intro t ht
    rw [full_iff_lines]
    intro j hj hk
    have hh := h j hj (by omega)
    rw [show s.card-2*(j+1) = t.card-2*j by omega] at hh
    exact hh

/-- 离差界只需检验各层均值都为零的多项式。 -/
theorem spread_iff_centered (s : Finset (Fin n)) (d : ℕ) (W : ℕ → ℝ) :
    (∀ c, spread s (d+1) W c ≤ 0) ↔
      (∀ c, (∀ V, meanEnergy s (d+1) V c = 0) → quad s (d+1) W c ≤ 0) := by
  constructor
  · exact fun h c hc => by simpa [spread,hc] using h c
  · intro h
    rw [spread_iff_lines]
    intro j hj hk
    obtain ⟨t,ht,hh⟩ := centered_detach h (by omega)
    rw [show s.card-2*(j+1) = t.card-2*j by omega]
    exact (full_iff_lines t d _).mp hh j hj (by omega)

/-- 若对称检验成立，任意多项式的各层均值也满足同一界。 -/
theorem mean_nonpos {s : Finset (Fin n)} {d : ℕ} {W : ℕ → ℝ} (hr : Radial s (d+1) W)
    (c : Finset (Fin n) → ℝ) : meanEnergy s (d+1) W c ≤ 0 := by
  obtain ⟨b,hbc,hmin⟩ := best s _ (cont_mean s (d+1) W) c
  have he : EqualPairs s b := by
    refine force_eq (d := d) (W := fun _ => 0) ?_ ?_
    · intro i j t hij hi hj hs _
      apply hmin
      rw [hs,mean_balance W d b hij hi hj]
    · intro t _ a
      simp [quad]
  have := same_spread he (d+1) W
  unfold spread at this
  rw [← sub_eq_zero.mp this] at hbc
  obtain ⟨f,hf⟩ := represent he
  refine hbc.trans (le_trans ?_ (hr f))
  unfold quad
  refine le_of_eq (sum_congr rfl fun x hx => ?_)
  have hv : value (d+1) b x = value (d+1) (fun u => f u.card) x := by
    unfold value
    refine sum_congr rfl fun u hu => ?_
    rw [hf u ((mem_powerset.mp hu).trans (mem_powerset.mp hx))]
  rw [hv]

end
end DigitSieve.Layers

/-!
# 任意有限实节点的平方比较与降次

比较两组非负测度对次数不超过 d+r 的所有平方的积分。
两组测度分别乘以给定的非负函数后，问何时必然对所有 d 次平方仍有比较。
只要代价节点数大于 d+r，充要条件只取决于 r。
-/

open Finset Polynomial
namespace DigitSieve.Transfer
noncomputable section

/-- 全部次数不超过 d 的平方检验。A 为代价节点，B 为收益节点。 -/
def Test (d : ℕ) (A B : Finset ℝ) (u v : ℝ → ℝ) :=
  ∀ p : ℝ[X], p.natDegree ≤ d →
    ∑ x ∈ B, v x * (p.eval x)^2 ≤ ∑ x ∈ A, u x * (p.eval x)^2

/-- 原次数为 d+r，目标次数为 d。两侧的质量任取，乘子 c 和 g 固定。 -/
def Safe (d r : ℕ) (A B : Finset ℝ) (c g : ℝ → ℝ) :=
  ∀ u v : ℝ → ℝ, (∀ x ∈ A, 0 ≤ u x) → (∀ x ∈ B, 0 ≤ v x) →
    Test (d+r) A B u v → Test d A B (fun x => u x * c x) (fun x => v x * g x)

/-- 夹在两侧指定数据之间，要求在整条实轴非负。 -/
def Cover (r : ℕ) (A B : Finset ℝ) (c g : ℝ → ℝ) :=
  ∃ p : ℝ[X], p.natDegree ≤ 2*r ∧ (∀ x, 0 ≤ p.eval x) ∧
    (∀ x ∈ A, p.eval x ≤ c x) ∧ (∀ x ∈ B, g x ≤ p.eval x)

variable {d r : ℕ} {A B : Finset ℝ} {c g u v : ℝ → ℝ}

/-- 实零点至少有二重。除去这一平方后，商在根处也非负。 -/
private theorem remove_root {p : ℝ[X]} {a : ℝ} (hp : p.natDegree ≤ 2*(r+1))
    (hn : ∀ x, 0 ≤ p.eval x) (ha : p.eval a = 0) :
    ∃ q : ℝ[X], q.natDegree ≤ 2*r ∧ (∀ x, 0 ≤ q.eval x) ∧ p = (X-C a)^2 * q := by
  have hm : IsLocalMin (fun t => p.eval t) a :=
    (show IsMinOn (fun t => p.eval t) Set.univ a from
      fun x _ => ha.le.trans (hn x)).isLocalMin (Filter.univ_mem)
  have hz := hm.hasDerivAt_eq_zero (p.hasDerivAt a)
  obtain ⟨t,ht⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from ha)
  rw [ht,derivative_mul,derivative_X_sub_C] at hz
  have ht' : t.IsRoot a := by simpa [IsRoot.def] using hz
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ht'
  have he : p = (X-C a)^2 * q := by rw [ht,hq,pow_two,mul_assoc]
  refine ⟨q,?_,?_,he⟩
  · by_cases h : q = 0
    · simp [h]
    rw [he,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) h,
      natDegree_pow,natDegree_X_sub_C] at hp
    omega
  · have hi : ({a}ᶜ : Set ℝ) ⊆ {x : ℝ | 0 ≤ q.eval x} := by
      intro x hx
      have hn' := hn x
      rw [he,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hn'
      exact nonneg_of_mul_nonneg_right hn' (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
    have hc := closure_minimal hi (isClosed_le continuous_const q.continuous)
    rw [closure_compl_singleton] at hc
    exact fun x => hc (Set.mem_univ x)

private theorem many_roots {p : ℝ[X]} (hp : p.natDegree ≤ 2*r)
    (hn : ∀ x, 0 ≤ p.eval x) (ha : r < A.card) (h : ∀ x ∈ A, p.eval x = 0) : p = 0 := by
  induction r generalizing p A with
  | zero =>
    obtain ⟨a,hmem⟩ := card_pos.mp ha
    have he := h a hmem
    rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)] at he ⊢
    simpa using congrArg (C : ℝ → ℝ[X]) he
  | succ r ih =>
    obtain ⟨a,hmem⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨q,hq,hnq,he⟩ := remove_root hp hn (h a hmem)
    have hq0 : q = 0 := by
      apply ih (A := A.erase a) hq hnq
      · rw [card_erase_of_mem hmem]; omega
      intro x hx
      obtain ⟨hxa,hx⟩ := mem_erase.mp hx
      simpa [he,sub_ne_zero.mpr hxa] using h x hx
    rw [he,hq0,mul_zero]

/-- 比较所有平方也就比较同次数上限内一切全局非负多项式。
取最小值后减掉常数，再逐次去掉一个二重根。 -/
theorem Test.nonneg (h : Test r A B u v) (p : ℝ[X]) (hp : p.natDegree ≤ 2*r)
    (hn : ∀ x, 0 ≤ p.eval x) :
    ∑ x ∈ B, v x * p.eval x ≤ ∑ x ∈ A, u x * p.eval x := by
  induction r generalizing u v p with
  | zero =>
    have ht : ∑ x ∈ B, v x ≤ ∑ x ∈ A, u x := by simpa using h 1 (by simp)
    have hc := hn 0
    rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)] at hc ⊢
    simp only [eval_C, ← sum_mul] at hc ⊢
    exact mul_le_mul_of_nonneg_right ht hc
  | succ r ih =>
    obtain ⟨a,ha⟩ := p.exists_forall_norm_le
    have hm (x) : 0 ≤ (p-C (p.eval a)).eval x := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hn a),abs_of_nonneg (hn x),
        eval_sub,eval_C,sub_nonneg] using ha x
    have hdeg : (p-C (p.eval a)).natDegree ≤ 2*(r+1) :=
      (natDegree_sub_le _ _).trans (by rw [natDegree_C];omega)
    obtain ⟨q,hq,hnq,he⟩ := remove_root (a := a) hdeg hm (by simp)
    have ht : Test r A B (fun x => u x * (x-a)^2) (fun x => v x * (x-a)^2) := by
      intro z hz
      have hm := h ((X-C a)*z) (natDegree_mul_le.trans (by rw [natDegree_X_sub_C];omega))
      simpa only [eval_mul,eval_sub,eval_X,eval_C,mul_pow,mul_assoc] using hm
    have h₁ := ih ht q hq hnq
    have ht' : ∑ x ∈ B, v x ≤ ∑ x ∈ A, u x := by simpa using h 1 (by simp)
    have h₂ := mul_le_mul_of_nonneg_right ht' (hn a)
    have hid (x : ℝ) : p.eval x = (x-a)^2 * q.eval x + p.eval a := by
      simpa using congrArg (eval x) (sub_eq_iff_eq_add.mp he)
    calc
      _ = (∑ x ∈ B, v x * (x-a)^2 * q.eval x) + (∑ x ∈ B, v x) * p.eval a := by
        rw [sum_mul,← sum_add_distrib]
        exact sum_congr rfl fun x _ => by rw [hid x,mul_add,mul_assoc]
      _ ≤ (∑ x ∈ A, u x * (x-a)^2 * q.eval x) + (∑ x ∈ A, u x) * p.eval a :=
        by exact add_le_add h₁ h₂
      _ = _ := by
        rw [sum_mul,← sum_add_distrib]
        exact sum_congr rfl fun x _ => by rw [hid x,mul_add,mul_assoc]

/-- 全局非负多项式给出对任意原次数适用的上界。 -/
theorem Cover.safe (h : Cover r A B c g) (d : ℕ) : Safe d r A B c g := by
  obtain ⟨p,hp,hn,ha,hb⟩ := h
  intro u v hu hv ht q hq
  have hm := ht.nonneg (p*q^2) (natDegree_mul_le.trans (by rw [natDegree_pow];omega))
    (fun x => by rw [eval_mul,eval_pow]; exact mul_nonneg (hn x) (sq_nonneg _))
  simp only [eval_mul,eval_pow,← mul_assoc] at hm
  exact le_trans (sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x hx) (hv x hx)) (sq_nonneg _))
    (hm.trans (sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha x hx) (hu x hx)) (sq_nonneg _)))

section Separation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- 若没有非零线性泛函将所有约束压在同一侧，每个方向都落在它们的正锥中。
private theorem interior_convex {S : Set E} (hz : 0 ∈ S)
    (h : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ S, f x ≤ 0) → f = 0) :
    (0 : E) ∈ interior (convexHull ℝ S) := by
  let T := convexHull ℝ S
  have ht : Convex ℝ T := convex_convexHull _ _
  have hs : S ⊆ T := subset_convexHull _ _
  have h0 := subset_affineSpan ℝ T (hs hz)
  have hi : (interior T).Nonempty := by
    rw [ht.interior_nonempty_iff_affineSpan_eq_top,
      ← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0,h0⟩]
    by_contra hn
    obtain ⟨f,hf,hfk⟩ :=
      (affineSpan ℝ T).direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
    apply hf
    apply h
    intro x hx
    have hy := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ T (hs hx)) h0
    rw [vsub_eq_sub,sub_zero] at hy
    exact (LinearMap.mem_ker.mp (hfk hy)).le
  by_contra hn
  obtain ⟨f,hf,hf'⟩ := geometric_hahn_banach_of_nonempty_interior_point ht hn hi
  have hz' : f.toLinearMap = 0 := h _ (fun x hx => by simpa using hf' x (hs hx))
  apply hf
  ext x
  exact LinearMap.congr_fun hz' x

-- 在固定有限支撑上消去一个线性相关的约束，同时保留所有非负系数。
private theorem shrink {ι : Type} {s : Finset ι} {z : ι → E} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hsize : Module.finrank ℝ E < s.card) :
    ∃ t : Finset ι, ∃ u : ι → ℝ, t ⊂ s ∧ (∀ i ∈ t, 0 < u i) ∧
      ∑ i ∈ t, u i • z i = ∑ i ∈ s, w i • z i := by
  classical
  have hn : ¬ LinearIndependent ℝ (fun i : s => z i) := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  let a := fun i : ι => if hi : i ∈ s then g j * g ⟨i,hi⟩ else 0
  have ha : ∑ i ∈ s, a i • z i = 0 := by
    rw [← sum_coe_sort s (fun i => a i • z i)]
    simpa [a,← smul_smul,← Finset.smul_sum] using congrArg (fun t : E => g j • t) hg
  have hj' : 0 < a j := by simpa [a] using mul_self_pos.mpr hj
  obtain ⟨k,hk,hmin⟩ := (s.filter fun i => 0 < a i).exists_min_image (fun i => w i/a i)
    ⟨j,mem_filter.mpr ⟨j.property,hj'⟩⟩
  obtain ⟨hks,hk'⟩ := mem_filter.mp hk
  let b := w k/a k
  have hb : 0 < b := div_pos (hw k hks) hk'
  let u := fun i => w i - b*a i
  have hu : ∀ i ∈ s, 0 ≤ u i := by
    intro i hi
    apply sub_nonneg.mpr
    by_cases hp : 0 < a i
    · exact (le_div_iff₀ hp).mp (hmin i (mem_filter.mpr ⟨hi,hp⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt hp)).trans (hw i hi).le
  have hz : u k = 0 := by simp [u,b,ne_of_gt hk']
  refine ⟨s.filter (fun i => 0 < u i),u,⟨filter_subset _ _,?_⟩,
    fun i hi => (mem_filter.mp hi).2,?_⟩
  · intro hsub
    exact (lt_irrefl 0) (hz ▸ (mem_filter.mp (hsub hks)).2)
  · rw [sum_filter_of_ne (fun i hi hne => (hu i hi).lt_of_ne (fun h' =>
        hne (by rw [← h',zero_smul])))]
    simp only [u,sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum,ha,smul_zero,sub_zero]

private theorem short_support {ι : Type} (s : Finset ι) (z : ι → E) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    ∃ t : Finset ι, ∃ u : ι → ℝ, t.card ≤ Module.finrank ℝ E ∧ (∀ i ∈ t, 0 < u i) ∧
      ∑ i ∈ t, u i • z i = ∑ i ∈ s, w i • z i := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases le_or_gt s.card (Module.finrank ℝ E) with h|h
    · exact ⟨s,w,h,hw,rfl⟩
    obtain ⟨t,v,ht,hv,he⟩ := shrink (z := z) hw h
    obtain ⟨a,b,ha,hb,hab⟩ := ih t ht v hv
    exact ⟨a,b,ha,hb,hab.trans he⟩

open Filter Topology in
private theorem short_cone {S : Set E} (hz : 0 ∈ S)
    (h : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ S, f x ≤ 0) → f = 0) (e : E) :
    ∃ (ι : Type) (s : Finset ι) (z : ι → E) (w : ι → ℝ) (b : ℝ),
      s.card ≤ Module.finrank ℝ E ∧ (∀ i, z i ∈ S) ∧ (∀ i ∈ s, 0 < w i) ∧
      0 < b ∧ ∑ i ∈ s, w i • z i = b • e := by
  have ht : Tendsto (fun b : ℝ => b • e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun b : ℝ => b • e) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hi : ∀ᶠ b : ℝ in 𝓝[>] 0, b • e ∈ convexHull ℝ S :=
    ht.eventually (p := fun x => x ∈ convexHull ℝ S)
      (mem_interior_iff_mem_nhds.mp (interior_convex hz h))
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,he⟩ := (hpos.and hi).exists
  obtain ⟨ι,inst,w,z,hw,_,hs,heq⟩ := mem_convexHull_iff_exists_fintype.mp he
  let t := univ.filter (fun i => 0 < w i)
  have ht' (i) (hmem : i ∈ t) := (mem_filter.mp hmem).2
  obtain ⟨a,u,ha,hu,hau⟩ := short_support t z w ht'
  refine ⟨ι,a,z,u,b,ha,hs,hu,hb,hau.trans ?_⟩
  unfold t
  rw [sum_filter_of_ne (fun i _ hne => (hw i).lt_of_ne (fun h' =>
    hne (by rw [← h',zero_smul])))]
  exact heq

end Separation

-- 第一分量记录目标的缺口，其余分量记录 0 到 2r 阶矩。
private abbrev Vec (r : ℕ) := ℝ × (Fin (2*r+1) → ℝ)
private def axis (r : ℕ) : Vec r := (1,0)
private def basisAt (r : ℕ) (i : Fin (2*r+1)) : Vec r := (0,Pi.single i 1)
private def moment (r : ℕ) (x : ℝ) : Fin (2*r+1) → ℝ := fun i => x^i.val

private def expand (r : ℕ) (f : Vec r →ₗ[ℝ] ℝ) : ℝ[X] :=
  ∑ i : Fin (2*r+1), C (f (basisAt r i)) * X^i.val

private theorem expand_degree (f : Vec r →ₗ[ℝ] ℝ) : (expand r f).natDegree ≤ 2*r := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add];exact Nat.le_of_lt_succ i.isLt)

private theorem vec_eq (z : Vec r) :
    z = z.1 • axis r + ∑ i, z.2 i • basisAt r i := by
  ext i
  · simp [axis,basisAt,Prod.fst_sum]
  · simp [axis,basisAt,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

private theorem eval_vec (f : Vec r →ₗ[ℝ] ℝ) (t b x : ℝ) :
    f (t,b • moment r x) = t * f (axis r) + b * (expand r f).eval x := by
  conv_lhs => rw [vec_eq (r := r) (t,b • moment r x)]
  simp only [expand,Polynomial.eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,
    map_add,map_smul,map_sum,smul_eq_mul,Pi.smul_apply,moment,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

private theorem vec_ne (f : Vec r →ₗ[ℝ] ℝ) (h : f (axis r) = 0) (hp : expand r f = 0) :
    f = 0 := by
  have hi (i : Fin (2*r+1)) : f (basisAt r i) = 0 := by
    have he := congrArg (fun p : ℝ[X] => p.coeff i.val) hp
    simpa [expand,coeff_sum,coeff_C_mul_X_pow,Fin.val_inj] using he
  apply LinearMap.ext
  intro z
  conv_lhs => rw [vec_eq z]
  simp [h,hi]

private def extVal (B : Finset ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := if x ∈ B then g x else 0

private def constraints (r : ℕ) (A B : Finset ℝ) (c g : ℝ → ℝ) : Set (Vec r) :=
  {z | ∃ x a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*b = 0 ∧ (0 < a → x ∈ A) ∧
      z.1 ≤ b*extVal B g x - a*c x ∧ z.2 = (a-b) • moment r x}

private theorem constraints_zero (r : ℕ) (A B : Finset ℝ) (c g : ℝ → ℝ) :
    0 ∈ constraints r A B c g :=
  ⟨0,0,0,le_rfl,le_rfl,by simp,by simp,by simp,by simp⟩

private theorem constraints_span (ha : r < A.card) (hg : ∀ x ∈ B, 0 ≤ g x)
    (hn : ¬Cover r A B c g) (f : Vec r →ₗ[ℝ] ℝ)
    (hf : ∀ z ∈ constraints r A B c g, f z ≤ 0) : f = 0 := by
  let t := f (axis r)
  let p := expand r f
  have h0 : 0 ≤ t := by
    have he := hf (-(axis r)) ⟨0,0,0,le_rfl,le_rfl,by simp,by simp,
      by simp [axis],by simp [axis]⟩
    simpa [t] using he
  have hA (x) (hx : x ∈ A) : p.eval x ≤ t * c x := by
    have he := hf (-c x,(1:ℝ) • moment r x)
      ⟨x,1,0,by norm_num,le_rfl,by simp,fun _ => hx,by simp,by simp⟩
    rw [eval_vec] at he
    unfold p t
    linarith
  have hl (x) : t * extVal B g x ≤ p.eval x := by
    have he := hf (extVal B g x,(-1:ℝ) • moment r x)
      ⟨x,0,1,le_rfl,by norm_num,by simp,by simp,by simp,by simp⟩
    rw [eval_vec] at he
    unfold p t
    linarith
  have hp (x) : 0 ≤ p.eval x := le_trans (mul_nonneg h0 (by
    unfold extVal; split
    · exact hg x (by assumption)
    · exact le_rfl)) (hl x)
  rcases h0.eq_or_lt with he|ht
  · exact vec_ne f he.symm (many_roots (expand_degree f) hp ha
      fun x hx => le_antisymm ((hA x hx).trans (by rw [← he,zero_mul])) (hp x))
  exfalso
  apply hn
  refine ⟨C t⁻¹ * p,natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact expand_degree f),
    fun x => by rw [eval_mul,eval_C];exact mul_nonneg (by positivity) (hp x),?_,?_⟩
  · intro x hx
    rw [eval_mul,eval_C,inv_mul_le_iff₀ ht]
    exact hA x hx
  · intro x hx
    rw [eval_mul,eval_C,le_inv_mul_iff₀ ht]
    simpa [extVal,hx] using hl x

private theorem read_moments {ι : Type} (s : Finset ι) (x u v : ι → ℝ)
    (he : ∑ i ∈ s, (u i-v i) • moment r (x i) = 0)
    (p : ℝ[X]) (hp : p.natDegree ≤ 2*r) :
    ∑ i ∈ s, u i * p.eval (x i) = ∑ i ∈ s, v i * p.eval (x i) := by
  have hm (k : ℕ) (hk : k ∈ range (2*r+1)) : ∑ i ∈ s, (u i-v i) * (x i)^k = 0 := by
    simpa [moment,Finset.sum_apply] using congrFun he ⟨k,mem_range.mp hk⟩
  rw [← sub_eq_zero,← sum_sub_distrib]
  have hpoly (y) : p.eval y = ∑ k ∈ range (2*r+1), p.coeff k * y^k := by
    simpa only [Polynomial.eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using
      congrArg (eval y) (p.as_sum_range_C_mul_X_pow' (n := 2*r+1) (by omega))
  simp only [← sub_mul]
  simp only [hpoly,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  calc
    _ = p.coeff k * ∑ i ∈ s, (u i-v i)*(x i)^k := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = 0 := by rw [hm k hk,mul_zero]

-- 分离给出的点允许在两组数据以外。这些点只会给收益侧增加非负的平方。
private theorem sparse_relation (ha : r < A.card) (hg : ∀ x ∈ B, 0 ≤ g x)
    (hn : ¬Cover r A B c g) :
    ∃ (ι : Type) (s : Finset ι) (x u v : ι → ℝ),
      s.card ≤ 2*r+2 ∧
      (∀ i ∈ s, 0 ≤ u i ∧ 0 ≤ v i ∧ u i * v i = 0 ∧ (0 < u i → x i ∈ A)) ∧
      (∑ i ∈ s, u i * c (x i)) < (∑ i ∈ s, v i * extVal B g (x i)) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2*r →
        ∑ i ∈ s, u i * p.eval (x i) = ∑ i ∈ s, v i * p.eval (x i)) := by
  obtain ⟨ι,s,z,w,t,hs,hz,hw,ht,he⟩ := short_cone (constraints_zero r A B c g)
    (constraints_span ha hg hn) (axis r)
  unfold constraints at hz
  simp only [Set.mem_ofPred_eq] at hz
  choose x a b hab using hz
  refine ⟨ι,s,x,(fun i => w i*a i),(fun i => w i*b i),?_,?_,?_,?_⟩
  · simp [Vec,Module.finrank_prod] at hs
    omega
  · intro i hi
    obtain ⟨ha',hb',h0,hA,_⟩ := hab i
    refine ⟨mul_nonneg (hw i hi).le ha',mul_nonneg (hw i hi).le hb',?_,?_⟩
    · linear_combination (w i)^2 * h0
    · exact fun h => hA (pos_of_mul_pos_right h (hw i hi).le)
  · have he' : ∑ i ∈ s, w i * (z i).1 = t := by
      simpa [axis,Prod.fst_sum] using congrArg Prod.fst he
    rw [← sub_pos,← sum_sub_distrib]
    refine (ht.trans_le ?_)
    rw [← he']
    apply sum_le_sum
    intro i hi
    simp only [mul_assoc,← mul_sub]
    exact mul_le_mul_of_nonneg_left (hab i).2.2.2.2.1 (hw i hi).le
  · apply read_moments
    have hsnd : ∑ i ∈ s, w i • (z i).2 = 0 := by
      simpa [axis,Prod.snd_sum] using congrArg Prod.snd he
    rw [← hsnd]
    exact sum_congr rfl fun i _ => by rw [(hab i).2.2.2.2.2,smul_smul,mul_sub]

private def vanish (T : Finset ℝ) : ℝ[X] := ∏ a ∈ T, (X-C a)

private theorem vanish_degree (T : Finset ℝ) : (vanish T).natDegree ≤ T.card := by
  unfold vanish
  refine (natDegree_prod_le _ _).trans ?_
  simp

private theorem vanish_iff (T : Finset ℝ) (y : ℝ) : (vanish T).eval y = 0 ↔ y ∈ T := by
  simp [vanish,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

-- 两侧之一至多有 r 个节点时，用一个平方迫使另一侧的支撑包含在这一侧内。
private theorem few {ι : Type} {s : Finset ι} {x u v : ι → ℝ}
    (hs : s.card ≤ 2*r+2) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hv : ∀ i ∈ s, u i * v i = 0)
    (hm : ∀ p : ℝ[X], p.natDegree ≤ 2*r →
      ∑ i ∈ s, u i * p.eval (x i) = ∑ i ∈ s, v i * p.eval (x i)) :
    ((s.filter (fun i => 0 < u i)).image x).card ≤ r+1 := by
  classical
  let t := s.filter (fun i => ¬0 < u i)
  let D := t.image x
  by_cases h : (s.filter (fun i => 0 < u i)).card ≤ r+1
  · exact card_image_le.trans h
  have ht : t.card ≤ r := by
    have := card_filter_add_card_filter_not (s := s) (fun i => 0 < u i)
    unfold t
    omega
  have hd : D.card ≤ r := card_image_le.trans ht
  have he := hm ((vanish D)^2) (by rw [natDegree_pow]; have := vanish_degree D; omega)
  simp only [eval_pow] at he
  have he' : ∑ i ∈ s, u i * ((vanish D).eval (x i))^2 = 0 := by
    rw [he]
    apply sum_eq_zero
    intro i hi
    by_cases hpos : 0 < u i
    · rw [(mul_eq_zero.mp (hv i hi)).resolve_left hpos.ne',zero_mul]
    · have hi' : x i ∈ D := mem_image_of_mem _ (mem_filter.mpr ⟨hi,hpos⟩)
      simp [(vanish_iff _ _).mpr hi']
  have hm0 := (sum_eq_zero_iff_of_nonneg fun i hi =>
    mul_nonneg (hu i hi) (sq_nonneg _)).mp he'
  apply le_trans (card_le_card (t := D) ?_) (by omega)
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hi,hpos⟩ := mem_filter.mp hi
  exact (vanish_iff _ _).mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hm0 i hi)).resolve_left hpos.ne'))

private def collect {ι : Type} (s : Finset ι) (x w : ι → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ s, if x i = y then w i else 0

private theorem collect_nn {ι : Type} {s : Finset ι} {x w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (y : ℝ) : 0 ≤ collect s x w y :=
  sum_nonneg fun i hi => ite_nonneg (hw i hi) le_rfl

private theorem collect_eq {ι : Type} (s : Finset ι) (x w : ι → ℝ)
    (D : Finset ℝ) (f : ℝ → ℝ) :
    ∑ y ∈ D, collect s x w y * f y = ∑ i ∈ s, w i * extVal D f (x i) := by
  simp only [collect,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul,extVal,mul_ite]

/-- 若非负插值失败，至多 r+1 个代价节点已足以使降到常数的比较失败。 -/
theorem obstruction (ha : r < A.card) (hg : ∀ x ∈ B, 0 ≤ g x)
    (hn : ¬Cover r A B c g) :
    ∃ S ⊆ A, S.card ≤ r+1 ∧ ∃ u v : ℝ → ℝ,
      (∀ y, 0 ≤ u y) ∧ (∀ y, 0 ≤ v y) ∧ Test r S B u v ∧
      (∑ y ∈ S, u y * c y) < ∑ y ∈ B, v y * g y := by
  obtain ⟨ι,s,x,u,v,hs,hw,ht,hm⟩ := sparse_relation ha hg hn
  let S := (s.filter (fun i => 0 < u i)).image x
  have hu (i) (hi : i ∈ s) := (hw i hi).1
  have hv (i) (hi : i ∈ s) := (hw i hi).2.1
  have he (f : ℝ → ℝ) : ∑ y ∈ S, collect s x u y * f y = ∑ i ∈ s, u i * f (x i) := by
    rw [collect_eq]
    refine sum_congr rfl fun i hi => ?_
    rcases (hu i hi).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    · have hmem : x i ∈ S := mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩)
      simp [extVal,hmem]
  refine ⟨S,?_,few hs hu (fun i hi => (hw i hi).2.2.1) hm,
    collect s x u,collect s x v,collect_nn hu,collect_nn hv,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,hpos⟩ := mem_filter.mp hi
    exact (hw i hi).2.2.2 hpos
  · intro p hp
    rw [he (fun t => (p.eval t)^2),collect_eq _ _ _ B (fun t => (p.eval t)^2)]
    have hm' := hm (p^2) (by rw [natDegree_pow];omega)
    simp only [eval_pow] at hm'
    rw [hm']
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv i hi)
    unfold extVal
    split
    · exact le_rfl
    · exact sq_nonneg _
  · rw [he c,collect_eq]
    exact ht

private theorem remove_many {p : ℝ[X]} (D : Finset ℝ)
    (hp : p.natDegree ≤ 2*(D.card+r)) (hn : ∀ x, 0 ≤ p.eval x)
    (hz : ∀ x ∈ D, p.eval x = 0) :
    ∃ t : ℝ[X], t.natDegree ≤ 2*r ∧ (∀ x, 0 ≤ t.eval x) ∧ p = (vanish D)^2 * t := by
  induction D using Finset.induction_on generalizing p with
  | empty =>
    exact ⟨p,by simpa using hp,hn,by simp [vanish]⟩
  | @insert a D ha ih =>
    rw [card_insert_of_notMem ha,add_right_comm] at hp
    obtain ⟨q,hq,hnq,he⟩ := remove_root hp hn (hz a (mem_insert_self _ _))
    have hqz (x) (hx : x ∈ D) : q.eval x = 0 := by
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      simpa [he,sub_ne_zero.mpr hxa] using hz x (mem_insert_of_mem hx)
    obtain ⟨t,ht,hnt,he'⟩ := ih hq hnq hqz
    refine ⟨t,ht,hnt,?_⟩
    rw [he,he']
    simp only [vanish,prod_insert ha,mul_pow,mul_assoc]

-- 固定一个目标多项式，把它的平方暂时并入两侧的乘子。
private theorem cover_for_test (ha : d+r < A.card) (hg : ∀ x ∈ B, 0 ≤ g x)
    (hs : Safe d r A B c g) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    Cover (d+r) A B (fun x => c x * (q.eval x)^2) (fun x => g x * (q.eval x)^2) := by
  by_contra hn
  obtain ⟨S,hS,_,u,v,hu,hv,ht,hbad⟩ :=
    obstruction ha (fun x hx => mul_nonneg (hg x hx) (sq_nonneg _)) hn
  have he (f : ℝ → ℝ) : ∑ x ∈ A, extVal S u x * f x = ∑ x ∈ S, u x * f x := by
    rw [← sum_subset hS (f := fun x => extVal S u x * f x) (fun x _ hx => by simp [extVal,hx])]
    exact sum_congr rfl fun x hx => by simp [extVal,hx]
  have ht' : Test (d+r) A B (extVal S u) v := by
    intro p hp
    rw [he (fun x => (p.eval x)^2)]
    exact ht p hp
  have h := hs (extVal S u) v (fun x _ => ite_nonneg (hu x) le_rfl)
    (fun x _ => hv x) ht' q hq
  simp only [mul_assoc] at h
  rw [he (fun x => c x * (q.eval x)^2)] at h
  exact hbad.not_ge h

-- 在没有用到的 d 个代价节点上强制零点，除去这些平方后只剩 2r 次。
private theorem cover_on_subset (ha : d+r < A.card) (hab : Disjoint A B)
    (hg : ∀ x ∈ B, 0 ≤ g x) (hs : Safe d r A B c g)
    {S : Finset ℝ} (hsub : S ⊆ A) (hsmall : S.card ≤ r+1) :
    Cover r S B c g := by
  have hd : d ≤ (A \ S).card := by rw [card_sdiff_of_subset hsub];omega
  obtain ⟨D,hD,hcard⟩ := exists_subset_card_eq hd
  obtain ⟨p,hp,hn,hA,hB⟩ := cover_for_test ha hg hs
    ((vanish_degree D).trans_eq hcard)
  have hz (x) (hx : x ∈ D) : p.eval x = 0 := by
    have h := hA x (mem_sdiff.mp (hD hx)).1
    simp only [(vanish_iff _ _).mpr hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero] at h
    exact le_antisymm h (hn x)
  obtain ⟨t,ht,hnt,he⟩ := remove_many (r := r) D (by rw [hcard];exact hp) hn hz
  refine ⟨t,ht,hnt,?_,?_⟩
  · intro x hx
    have hxD : x ∉ D := fun h => (mem_sdiff.mp (hD h)).2 hx
    have h := hA x (hsub hx)
    rw [he,eval_mul,eval_pow,mul_comm] at h
    exact le_of_mul_le_mul_right h (sq_pos_of_ne_zero (mt (vanish_iff D x).mp hxD))
  · intro x hx
    have hxD : x ∉ D := fun h => disjoint_left.mp hab (mem_sdiff.mp (hD h)).1 hx
    have h := hB x hx
    rw [he,eval_mul,eval_pow,mul_comm ((vanish D).eval x ^ 2)] at h
    exact le_of_mul_le_mul_right h (sq_pos_of_ne_zero (mt (vanish_iff D x).mp hxD))

/-- 代价节点足够多时，所有至多 r+1 个节点的局部非负插值可合并为一个全局解。 -/
theorem cover_iff_subsets (ha : r < A.card) (hg : ∀ x ∈ B, 0 ≤ g x) :
    Cover r A B c g ↔ ∀ S ⊆ A, S.card ≤ r+1 → Cover r S B c g := by
  constructor
  · rintro ⟨p,hp,hn,hA,hB⟩ S hS _
    exact ⟨p,hp,hn,fun x hx => hA x (hS hx),hB⟩
  · intro hall
    by_contra hn
    obtain ⟨S,hsub,hsmall,u,v,hu,hv,ht,hbad⟩ := obstruction ha hg hn
    obtain ⟨p,hp,hnp,hA,hB⟩ := hall S hsub hsmall
    apply hbad.not_ge
    exact (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hB x hx) (hv x)).trans
      ((ht.nonneg p hp hnp).trans (sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hA x hx) (hu x)))

/-- 最优通用比较只取决于降次量。代价节点足够多时，不再依赖原次数。 -/
theorem safe_iff_cover (ha : d+r < A.card) (hab : Disjoint A B)
    (hg : ∀ x ∈ B, 0 ≤ g x) :
    Safe d r A B c g ↔ Cover r A B c g := by
  exact ⟨fun hs => (cover_iff_subsets (by omega : r < A.card) hg).mpr
    (fun _ hsub hsmall => cover_on_subset ha hab hg hs hsub hsmall),fun h => h.safe d⟩

private theorem no_gain (ha : A.card ≤ d+r) (hab : Disjoint A B)
    (hc : ∀ x ∈ A, 0 ≤ c x) : Safe d r A B c g := by
  intro u v hu hv ht p _
  have h := ht (vanish A) ((vanish_degree A).trans ha)
  have hz : ∑ x ∈ A, u x * ((vanish A).eval x)^2 = 0 := by
    exact sum_eq_zero fun x hx => by simp [(vanish_iff _ _).mpr hx]
  rw [hz] at h
  have hnn (x) (hx : x ∈ B) := mul_nonneg (hv x hx) (sq_nonneg ((vanish A).eval x))
  have he := (sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm h (sum_nonneg hnn))
  apply le_trans _ (sum_nonneg (fun x hx =>
    mul_nonneg (mul_nonneg (hu x hx) (hc x hx)) (sq_nonneg _)))
  apply le_of_eq
  apply sum_eq_zero
  intro x hx
  have hx' : x ∉ A := fun h => disjoint_left.mp hab h hx
  have hne : (vanish A).eval x ≠ 0 := mt (vanish_iff _ _).mp hx'
  simp [(mul_eq_zero.mp (he x hx)).resolve_right (pow_ne_zero _ hne)]

/-- 含原次数超过支撑大小的情形。 -/
theorem safe_iff (hab : Disjoint A B) (hc : ∀ x ∈ A, 0 ≤ c x) (hg : ∀ x ∈ B, 0 ≤ g x) :
    Safe d r A B c g ↔ A.card ≤ d+r ∨ Cover r A B c g := by
  rcases le_or_gt A.card (d+r) with h|h
  · exact iff_of_true (no_gain h hab hc) (Or.inl h)
  · rw [safe_iff_cover h hab hg,or_iff_right h.not_ge]

end
end DigitSieve.Transfer

/-!
# 分层立方体上全部离差的通用最优乘数

把一元实节点的降次判据与布尔立方体的换位分解合用。
这里 u、v 都是每层的总质量，K 为直接作用于平方和的乘数。
-/

open Finset Polynomial
namespace DigitSieve.LayerBridge
open DigitSieve.Layers DigitSieve.Transfer
noncomputable section

variable {n d j : ℕ} {A B : Finset ℝ} {K : ℝ}

/-- 合法的实层号恰为从零到 n 的整数。 -/
def grid (n : ℕ) : Finset ℝ := (range (n+1)).image (fun k : ℕ => (k:ℝ))

/-- j 对坐标差贡献的下降阶乘。 -/
def R (n j : ℕ) (x : ℝ) : ℝ := ∏ i ∈ range j, (x-i)*((n:ℝ)-x-i)

private theorem rec_R (m j : ℕ) (x : ℝ) :
    R (m+2) (j+1) x = R m j (x-1) * (x*((m:ℝ)+2-x)) := by
  unfold R
  rw [prod_range_succ']
  push_cast
  simp only [sub_zero]
  congr 1
  exact prod_congr rfl fun i _ => by ring

/-- 在整数层上核非负，并且只在删去两端各 j 层后保留的区间内严格正。 -/
theorem R_grid {x : ℝ} (h : x ∈ grid n) (j : ℕ) :
    0 ≤ R n j x ∧ (0 < R n j x ↔ (j:ℝ) ≤ x ∧ x+j ≤ n) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  by_cases hi : j ≤ k ∧ k+j ≤ n
  · have hp : 0 < R n j (k:ℝ) := by
      apply prod_pos
      intro i hi'
      have he := mem_range.mp hi'
      refine mul_pos (sub_pos.mpr ?_) (sub_pos.mpr ?_)
      · exact_mod_cast (by omega : i < k)
      · rw [lt_sub_iff_add_lt]
        exact_mod_cast (by omega : i+k < n)
    exact ⟨hp.le,iff_of_true hp (by exact_mod_cast hi)⟩
  · have hz : R n j (k:ℝ) = 0 := by
      apply prod_eq_zero_iff.mpr
      by_cases hj : j ≤ k
      · exact ⟨n-k,mem_range.mpr (by omega),by rw [Nat.cast_sub hk',sub_self,mul_zero]⟩
      · exact ⟨k,mem_range.mpr (by omega),by simp⟩
    rw [hz]
    exact ⟨le_rfl,iff_of_false (lt_irrefl _) (by exact_mod_cast hi)⟩

private theorem one_step (m d : ℕ) (W : ℕ → ℝ) :
    Line m d (fun k => W (k+1)) ↔ Line (m+2) d (fun k => W k * kernel (m+2) k) := by
  rw [line_iff_kernel]
  simp only [Line,mul_assoc]

/-- 将删去任意多对坐标后的一元检验写回最初的层号。 -/
theorem shift_iff (h : 2*j ≤ n) (W : ℕ → ℝ) (d : ℕ) :
    Line (n-2*j) d (fun k => W (k+j)) ↔ Line n d (fun k => W k * R n j k) := by
  induction j generalizing n W with
  | zero => simp [R]
  | succ j ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    rw [show m+2-2*(j+1) = m-2*j by omega]
    have ht := ih (n := m) (by omega) (fun k => W (k+1))
    simp only [show ∀ k : ℕ, k+(j+1) = k+j+1 from fun k => by omega]
    rw [ht]
    have ht' := one_step m d (fun k => W k * R m j ((k:ℝ)-1))
    simpa only [rec_R,kernel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_sub_cancel_right,
      mul_assoc] using ht'

/-- 将带符号总质量均分到每层所有点，负项另乘 K。 -/
def weights (n : ℕ) (A B : Finset ℝ) (u v : ℝ → ℝ) (K : ℝ) (k : ℕ) : ℝ :=
  ((if (k:ℝ) ∈ B then v k else 0) - (if (k:ℝ) ∈ A then K*u k else 0)) /
    (n.choose k : ℝ)

private theorem sum_grid (n : ℕ) (f : ℝ → ℝ) :
    ∑ x ∈ grid n, f x = ∑ k ∈ range (n+1), f k := by
  exact sum_image (f := f) (fun i _ j _ h => by exact_mod_cast h)

private theorem sum_part (hA : A ⊆ grid n) (f : ℝ → ℝ) :
    ∑ k ∈ range (n+1), (if (k:ℝ) ∈ A then f k else 0) = ∑ x ∈ A, f x := by
  rw [← sum_grid n (fun x => if x ∈ A then f x else 0)]
  rw [← sum_filter,show (grid n).filter (fun x => x ∈ A) = A by
    ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hx => hA hx]

private theorem to_test (hA : A ⊆ grid n) (hB : B ⊆ grid n)
    (u v H : ℝ → ℝ) (K : ℝ) (d : ℕ) :
    Line n d (fun k => weights n A B u v K k * H k) ↔
    Test d A B (fun x => u x * (K * H x)) (fun x => v x * H x) := by
  unfold Line Test
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  conv_rhs => rw [← sub_nonpos,← sum_part hA,← sum_part hB,← sum_sub_distrib]
  apply Iff.of_eq
  congr 1
  apply sum_congr rfl
  intro k hk
  have hp : 0 < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))
  dsimp only [weights]
  split_ifs <;> field_simp <;> ring

/-- 所有非负层质量中，对称检验都能推出加权后的全部层内离差检验。 -/
def Controls {N : ℕ} (s : Finset (Fin N)) (d : ℕ) (A B : Finset ℝ) (K : ℝ) : Prop :=
  ∀ u v : ℝ → ℝ, (∀ x ∈ A, 0 ≤ u x) → (∀ x ∈ B, 0 ≤ v x) →
    Radial s d (weights s.card A B u v 1) →
      ∀ b, spread s d (weights s.card A B u v K) b ≤ 0

variable {N : ℕ} {s : Finset (Fin N)}

private theorem zero_spread (s : Finset (Fin N)) (W : ℕ → ℝ) (b : Finset (Fin N) → ℝ) :
    spread s 0 W b = 0 := by
  have hv (x : Finset (Fin N)) : value 0 b x = b ∅ := by
    unfold value
    rw [sum_eq_single_of_mem ∅ (by simp) (fun a _ h => ite_eq_right (by simpa using h))]
    simp
  rw [spread_eq]
  apply sum_eq_zero
  intro k hk
  have h : (s.card.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))).ne'
  have he : layerSum s 0 b k = (s.card.choose k : ℝ)*b ∅ := by
    simp [layerSum,hv,nsmul_eq_mul]
  simp [hv,he,h]

theorem radial_test (hA : A ⊆ grid s.card) (hB : B ⊆ grid s.card)
    (u v : ℝ → ℝ) (d : ℕ) :
    Radial s d (weights s.card A B u v 1) ↔ Test d A B u v := by
  rw [radial_iff_line]
  simpa using to_test hA hB u v (fun _ => 1) 1 d

private theorem spread_tests (hA : A ⊆ grid s.card) (hB : B ⊆ grid s.card)
    (u v : ℝ → ℝ) (d : ℕ) :
    (∀ b, spread s d (weights s.card A B u v K) b ≤ 0) ↔
    ∀ j : ℕ, 0 < j → j ≤ d → 2*j ≤ s.card →
      Test (d-j) A B (fun x => u x * (K * R s.card j x)) (fun x => v x * R s.card j x) := by
  cases d with
  | zero =>
    simp only [zero_spread,le_refl,implies_true]
    exact iff_of_true trivial (fun j hj hj' => by omega)
  | succ d =>
    rw [spread_iff_lines]
    constructor
    · intro h j hj hd hn
      cases j with
      | zero => omega
      | succ j =>
        rw [Nat.succ_sub_succ_eq_sub]
        exact (to_test hA hB u v (R s.card (j+1)) K (d-j)).mp
          ((shift_iff hn _ _).mp (h j (by omega) hn))
    · intro h j hd hn
      have ht := h (j+1) (by omega) (by omega) hn
      rw [Nat.succ_sub_succ_eq_sub] at ht
      exact (shift_iff hn _ _).mpr ((to_test hA hB u v (R s.card (j+1)) K (d-j)).mpr ht)

/-- 层内离差的通用比较等价于每个可行的降次量分别通过实节点比较。 -/
theorem controls_iff_safe (hA : A ⊆ grid s.card) (hB : B ⊆ grid s.card) :
    Controls s d A B K ↔
      ∀ j : ℕ, 0 < j → j ≤ d → 2*j ≤ s.card →
        Safe (d-j) j A B (fun x => K * R s.card j x) (R s.card j) := by
  constructor
  · intro h j hj hd hn u v hu hv ht
    rw [Nat.sub_add_cancel hd] at ht
    exact (spread_tests hA hB u v d).mp
      (h u v hu hv ((radial_test hA hB u v d).mpr ht)) j hj hd hn
  · intro h u v hu hv hr
    apply (spread_tests hA hB u v d).mpr
    intro j hj hd hn
    apply h j hj hd hn u v hu hv
    rw [Nat.sub_add_cancel hd]
    exact (radial_test hA hB u v d).mp hr

/-- 所有非负层质量与全部层内离差的精确判据。每个 j 只需求一个 2j 次的全局非负多项式。 -/
theorem controls_iff (hA : A ⊆ grid s.card) (hB : B ⊆ grid s.card)
    (hab : Disjoint A B) (hK : 0 ≤ K) :
    Controls s d A B K ↔ A.card ≤ d ∨
      ∀ j : ℕ, 0 < j → j ≤ d → 2*j ≤ s.card →
        Cover j A B (fun x => K * R s.card j x) (R s.card j) := by
  rw [controls_iff_safe hA hB]
  have h (j : ℕ) (hd : j ≤ d) :
      Safe (d-j) j A B (fun x => K * R s.card j x) (R s.card j) ↔
      A.card ≤ d ∨ Cover j A B (fun x => K * R s.card j x) (R s.card j) := by
    rw [safe_iff hab (fun x hx => mul_nonneg hK (R_grid (hA hx) j).1)
      (fun x hx => (R_grid (hB hx) j).1),Nat.sub_add_cancel hd]
  constructor
  · intro hs
    refine or_iff_not_imp_left.mpr fun he j hj hd hn =>
      ((h j hd).mp (hs j hj hd hn)).resolve_left he
  · intro hc j hj hd hn
    exact (h j hd).mpr (hc.imp_right fun h' => h' j hj hd hn)

/-- 单独取代价层上的原始点质量。 -/
def penalty (n : ℕ) (A : Finset ℝ) (u : ℝ → ℝ) (k : ℕ) : ℝ :=
  (if (k:ℝ) ∈ A then u k else 0) / (n.choose k : ℝ)

private theorem spread_shift (K : ℝ) (s : Finset (Fin N)) (d : ℕ) (A B : Finset ℝ)
    (u v : ℝ → ℝ) (b : Finset (Fin N) → ℝ) :
    spread s d (weights s.card A B u v K) b =
      spread s d (weights s.card A B u v 1) b + (1-K)*spread s d (penalty s.card A u) b := by
  rw [spread_eq,spread_eq,spread_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  dsimp only [weights,penalty]
  split_ifs <;> ring

/-- 同一个乘数对含有最优值缺口的稳定性不等式也是充要的。 -/
theorem controls_iff_stability (s : Finset (Fin N)) (d : ℕ) (A B : Finset ℝ) (K : ℝ) :
    Controls s d A B K ↔
      ∀ u v : ℝ → ℝ, (∀ x ∈ A, 0 ≤ u x) → (∀ x ∈ B, 0 ≤ v x) →
        Radial s d (weights s.card A B u v 1) →
        ∀ b, quad s d (weights s.card A B u v 1) b +
          (1-K)*spread s d (penalty s.card A u) b ≤ 0 := by
  cases d with
  | zero =>
    refine iff_of_true (fun _ _ _ _ _ _ => (zero_spread _ _ _).le) ?_
    intro u v hu hv hr b
    rw [zero_spread,mul_zero,add_zero]
    have hf : Full s 0 (weights s.card A B u v 1) := by
      rw [full_iff_lines]
      intro j hj _
      have he : j = 0 := by omega
      simpa [he] using (radial_iff_line _ _ _).mp hr
    exact hf b
  | succ d =>
    constructor
    · intro h u v hu hv hr b
      have ht := h u v hu hv hr b
      rw [spread_shift] at ht
      have hm := mean_nonpos hr b
      unfold spread at ht ⊢
      linarith only [ht,hm]
    · intro h u v hu hv hr
      apply (spread_iff_centered s d _).mpr
      intro b h0
      have he := spread_shift K s (d+1) A B u v b
      simp only [spread,h0,sub_zero] at he
      rw [he]
      simpa only [spread,h0,sub_zero] using h u v hu hv hr b

end
end DigitSieve.LayerBridge

-- @@ L-goldbach-digital-layer-stability
theorem Conjectures.Goldbach.DigitalLayerStability :
  (by
  classical
  exact ∀ (N d : ℕ) (s : Finset (Fin N)) (A B : Finset ℝ) (K : ℝ),
    let n := s.card
    let G := (Finset.range (n+1)).image (fun k : ℕ => (k : ℝ))
    A ⊆ G → B ⊆ G → Disjoint A B → 0 ≤ K →
    let P := fun (c : Finset (Fin N) → ℝ) (x : Finset (Fin N)) =>
      ∑ t ∈ x.powerset, if t.card ≤ d then c t else 0
    let M := fun c k => (∑ x ∈ Finset.powersetCard k s, P c x) / (n.choose k : ℝ)
    let R := fun (j : ℕ) (x : ℝ) => ∏ i ∈ Finset.range j, (x-i)*((n:ℝ)-x-i)
    ((∀ u v : ℝ → ℝ, (∀ x ∈ A, 0 ≤ u x) → (∀ x ∈ B, 0 ≤ v x) →
       (∀ p : Polynomial ℝ, p.natDegree ≤ d →
         ∑ x ∈ B, v x * (p.eval x)^2 ≤ ∑ x ∈ A, u x * (p.eval x)^2) →
       ∀ c : Finset (Fin N) → ℝ,
         (∑ x ∈ s.powerset,
           ((if (x.card:ℝ) ∈ B then v x.card else 0) -
            (if (x.card:ℝ) ∈ A then u x.card else 0)) /
              (n.choose x.card : ℝ) * (P c x)^2) +
         (1-K)*(∑ k ∈ Finset.range (n+1), ∑ x ∈ Finset.powersetCard k s,
           (if (k:ℝ) ∈ A then u k else 0) / (n.choose k : ℝ) * (P c x - M c k)^2) ≤ 0) ↔
     (A.card ≤ d ∨
       ∀ j : ℕ, 0 < j → j ≤ d → 2*j ≤ n →
         ∃ T : Polynomial ℝ, T.natDegree ≤ 2*j ∧ (∀ x, 0 ≤ T.eval x) ∧
           (∀ x ∈ A, T.eval x ≤ K * R j x) ∧ (∀ x ∈ B, R j x ≤ T.eval x)))) := by
  classical
  intro N d s A B K
  dsimp only
  intro hA hB hab hK
  change A ⊆ DigitSieve.LayerBridge.grid s.card at hA
  change B ⊆ DigitSieve.LayerBridge.grid s.card at hB
  have h := (DigitSieve.LayerBridge.controls_iff_stability s d A B K).symm.trans
    (DigitSieve.LayerBridge.controls_iff hA hB hab hK)
  simp only [DigitSieve.LayerBridge.radial_test (s := s) hA hB] at h
  simp only [DigitSieve.Layers.spread_eq, DigitSieve.Layers.quad,
    DigitSieve.LayerBridge.weights, one_mul] at h
  exact h
