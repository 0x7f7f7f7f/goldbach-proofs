import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup086PdOperators
import Mathlib.Analysis.Normed.Group.Tannery
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup087PdSplit

section zPdEntries

/- Adapted from Entries.lean, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J A : Type} [Fintype I] {r s : Radius}

def residueSum (a : A → K) (m : A → Index I) (v : Index I) (q : ℕ) : K :=
  ∑' j, if ∀ i, q ∣ q - v i + m j i then a j else 0

def collect (a : A → K) (m : A → Index I) (v : Index I) : K :=
  ∑' j, if m j = v then a j else 0

omit [BasePrime] in
lemma residue_eq {q u v : ℕ} (hu : u < q) (hv : v < q) : q ∣ q - v + u ↔ u = v := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h
    rcases n with _ | (_ | n)
    · simp only [mul_zero] at hn
      omega
    · rw [Nat.mul_succ,Nat.mul_zero] at hn
      omega
    · rw [Nat.mul_succ,Nat.mul_succ] at hn
      omega
  · rintro rfl
    rw [Nat.sub_add_cancel hu.le]

lemma collect_limit (a : A → K) (m : A → Index I) (v : Index I)
    (ha : Summable (fun j => ‖a j‖)) :
    Tendsto (residueSum a m v) atTop (𝓝 (collect a m v)) := by
  unfold residueSum collect
  refine tendsto_tsum_of_dominated_convergence ha (fun j => ?_) (Eventually.of_forall ?_)
  · have h : ∀ᶠ q : ℕ in atTop, ∀ i, m j i < q ∧ v i < q :=
      eventually_all.mpr fun i => (eventually_gt_atTop _).and (eventually_gt_atTop _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with q hq
    have he : (∀ i, q ∣ q - v i + m j i) ↔ m j = v := by
      rw [funext_iff]
      exact forall_congr' fun i => residue_eq (hq i).1 (hq i).2
    simp only [he]
  · intro n j
    split
    · exact le_rfl
    · simp

section Tests
variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
    (u : L →*₀ K) (hu : Function.Injective u)
    {q : ℕ} (hq : Fintype.card L = q + 1) (v : Index I) (hv : ∀ i, v i < q)

include hu hq hv in
lemma test_one (m : Index I) :
    (∑ x : I → L, (∏ i, u (x i) ^ (q - v i)) * mon m (fun i => u (x i))) =
      if ∀ i, q ∣ q - v i + m i then (q:K)^Fintype.card I else 0 := by
  have he (i) : (∑ x : L, u x ^ (q - v i + m i)) =
      if q ∣ q - v i + m i then (q:K) else 0 := by
    rw [geo_sum u hu,ite_eq_right (show q - v i + m i ≠ 0 by have := hv i; omega),
      hq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  simp only [mon, ← prod_mul_distrib, ← pow_add]
  rw [← Fintype.prod_sum (κ := fun _ => L) (f := fun i x => u x ^ (q - v i + m i))]
  simp_rw [he]
  split
  next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

include hu hq hv in
lemma test_eval (a : A → K) (m : A → Index I)
    (hs : ∀ x : I → L, Summable (fun j => a j * mon (m j) (fun i => u (x i)))) :
    (∑ x : I → L, (∏ i, u (x i) ^ (q - v i)) *
      ∑' j, a j * mon (m j) (fun i => u (x i))) =
        (q:K)^Fintype.card I * residueSum a m v q := by
  have hh : ∀ x ∈ (univ : Finset (I → L)),
      HasSum (fun j => (∏ i, u (x i) ^ (q - v i)) *
        (a j * mon (m j) (fun i => u (x i)))) ((∏ i, u (x i) ^ (q - v i)) *
          ∑' j, a j * mon (m j) (fun i => u (x i))) :=
    fun x _ => (hs x).hasSum.mul_left _
  rw [← (hasSum_sum hh).tsum_eq, residueSum, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp_rw [mul_left_comm _ (a j), ← mul_sum, test_one u hu hq v hv]
  split <;> ring

end Tests

lemma res_agree (a : A → K) (m : A → Index I) (b : J → K) (w : J → Index I)
    (ha : Summable (fun j => ‖a j‖)) (hb : Summable (fun j => ‖b j‖))
    (he : ∀ x, ClosedPoint x → (∑' j, a j * mon (m j) x) = ∑' j, b j * mon (w j) x)
    (v : Index I) {n : ℕ} (hn : 0 < n) (hv : ∀ i, v i < pz^n-1) :
    residueSum a m v (pz^n-1) = residueSum b w v (pz^n-1) := by
  have hq : Fintype.card (FF pz 1 n) = (pz^n-1) + 1 := by
    rw [card_fqSubfield pz 1 n le_rfl hn, one_mul,Nat.sub_add_cancel (Nat.one_le_pow _ _ pprime.pos)]
  have hpos : 0 < pz^n-1 := Nat.sub_pos_of_lt (one_lt_pow₀ pprime.one_lt hn.ne')
  have hc (x : I → FF pz 1 n) : ClosedPoint (fun i => lift pz 1 n (x i)) :=
    fun _ => lift_bound _
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card I)
    (show ((↑(pz^n-1 : ℕ)):K) ≠ 0 by exact_mod_cast hpos.ne'))
  rw [← test_eval _ lift_inj hq v hv a m (fun x => Summable.of_norm_bounded ha (fun j => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mon_bound (hc x) _))),
    ← test_eval _ lift_inj hq v hv b w (fun x => Summable.of_norm_bounded hb (fun j => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mon_bound (hc x) _)))]
  exact sum_congr rfl fun x _ => by rw [he _ (hc x)]

lemma collect_agree (a : A → K) (m : A → Index I) (b : J → K) (w : J → Index I)
    (ha : Summable (fun j => ‖a j‖)) (hb : Summable (fun j => ‖b j‖))
    (he : ∀ x, ClosedPoint x → (∑' j, a j * mon (m j) x) = ∑' j, b j * mon (w j) x)
    (v : Index I) : collect a m v = collect b w v := by
  have ht : Tendsto (fun n : ℕ => pz^n-1 : ℕ → ℕ) atTop atTop := by
    refine tendsto_atTop_mono (f := id) (fun n => ?_) tendsto_id
    have h := Nat.lt_two_pow_self (n := n)
    have h' := Nat.pow_le_pow_left pprime.two_le n
    change n ≤ pz^n-1
    omega
  apply tendsto_nhds_unique ((collect_limit a m v ha).comp ht)
  refine ((collect_limit b w v hb).comp ht).congr' ?_
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, v i < pz^n-1 :=
    eventually_all.mpr fun i => ht.eventually (eventually_gt_atTop _)
  filter_upwards [h,eventually_gt_atTop 0] with n hv hn
  exact (res_agree a m b w ha hb he v hn hv).symm

end
end DSWBlock.Phase.Germ

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {r : Radius} {Q : ℕ}

omit [Fintype I] in
theorem expansion_sum (e : Expansion pz I r) : Summable (fun j => ‖e.a j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r.hi.le)) e.decay

theorem act_entry (e : Expansion pz I r) (hQ : pz ≤ Q) (he : e.fits Q) (s u v : Index I) :
    matrixEntry (e.act s hQ) v u =
      collect e.a (fun j => u + e.m j) (Q • v + s) := by
  let g : Op pz I r →L[K] K :=
    (WeightedC0.coordCLM (p := pz) (w := rad pz r) v).comp
      (ContinuousLinearMap.apply K (TSeries pz I r) (basic pz r u))
  have hh : HasSum (fun j => g (e.elem s hQ j)) (g (e.act s hQ)) :=
    (e.op_sum s hQ he).hasSum.map g.toLinearMap.toAddMonoidHom g.continuous
  change g (e.act s hQ) = _
  rw [← hh.tsum_eq, collect]
  refine tsum_congr fun j => ?_
  change e.a j * matrixEntry (EvalSum.drop r s (e.m j) hQ) v u = _
  rw [drop_entry]
  split <;> simp

def extension0 (x : I → K) (i : Option I) := i.elim 0 x

def faceA (e : Expansion pz (Option I) r) (u : Index (Option I)) (j : e.J) : K :=
  if (u + e.m j) none = 0 then e.a j else 0

abbrev rest (u : Index (Option I)) : Index I := fun i => u (some i)

omit [Fintype I] in
theorem faceA_sum (e : Expansion pz (Option I) r) (u : Index (Option I)) :
    Summable (fun j => ‖faceA e u j‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (expansion_sum e)
  intro j
  unfold faceA
  split <;> simp

theorem faceCollect (e : Expansion pz (Option I) r) (u v : Index (Option I)) (hv : v none = 0) :
    collect e.a (fun j => u + e.m j) v =
      collect (faceA e u) (fun j => rest (u + e.m j)) (rest v) := by
  unfold collect
  refine tsum_congr fun j => ?_
  have he : u + e.m j = v ↔ (u + e.m j) none = 0 ∧ rest (u + e.m j) = rest v := by
    constructor
    · intro h
      rw [h]
      exact ⟨hv,rfl⟩
    · rintro ⟨h,h'⟩
      funext i
      cases i with
      | none => exact h.trans hv.symm
      | some i => exact congrFun h' i
  simp only [he, faceA]
  split_ifs <;> tauto

theorem shift_eval (e : Expansion pz I r) (u : Index I) (x : I → K) (hx : ClosedPoint x) :
    (∑' j, e.a j * mon (u + e.m j) x) = mon u x * e.eval x := by
  rw [Expansion.eval, ← (e.eval_sum hx).tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [mon, Pi.add_apply, pow_add, prod_mul_distrib]
  ring

theorem faceEval (e : Expansion pz (Option I) r) (u : Index (Option I)) (x : I → K)
    (hx : ClosedPoint x) :
    (∑' j, faceA e u j * mon (rest (u + e.m j)) x) =
      mon u (extension0 x) * e.eval (extension0 x) := by
  have h : ClosedPoint (extension0 x) := by
    rintro (_ | i)
    · simp [extension0]
    · exact hx i
  rw [← shift_eval e u _ h]
  refine tsum_congr fun j => ?_
  rw [mon,mon,Fintype.prod_option]
  unfold faceA
  split
  next h => simp [h,extension0,rest]
  next h =>
    rw [show extension0 x none = 0 from rfl, zero_pow h, zero_mul,zero_mul,mul_zero]

end
end DSWBlock.Phase.Germ

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
variable {I A : Type} [Fintype I] {k : ℕ}

lemma pi_abs_sum (a : Fin k → A → K) (h : ∀ i, Summable (fun j => ‖a i j‖)) :
    Summable (fun j : Fin k → A => ‖∏ i, a i (j i)‖) := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
    apply e.summable_iff.mp
    have hf := h 0
    have hg := ih (fun i => a i.succ) (fun i => h i.succ)
    refine (hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr ?_
    rintro ⟨x,y⟩
    simp only [e, Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, norm_mul]

lemma pi_tsum (a : Fin k → A → K) (h : ∀ i, Summable (fun j => ‖a i j‖)) :
    (∑' j : Fin k → A, ∏ i, a i (j i)) = ∏ i, ∑' j, a i j := by
  induction k with
  | zero =>
    rw [tsum_fintype]
    simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
    rw [← e.tsum_eq, Fin.prod_univ_succ, ← ih (fun i => a i.succ) (fun i => h i.succ),
      Expansion.smul_aux (h 0).of_norm
        (pi_abs_sum (fun i => a i.succ) (fun i => h i.succ)).of_norm]
    refine tsum_congr ?_
    rintro ⟨x,y⟩
    simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

def blockExp (m : A → Index I) (j : Fin k → A) : Index (Fin k × I) :=
  fun i => m (j i.1) i.2

abbrev rowOf (u : Index (Fin k × I)) (i : Fin k) : Index I := fun l => u (i,l)

lemma collect_blocks (a : A → K) (m : A → Index I) (u v : Index (Fin k × I))
    (h : Summable (fun j => ‖a j‖)) :
    collect (fun j : Fin k → A => ∏ i, a (j i)) (fun j => u + blockExp m j) v =
      ∏ i, collect a (fun j => rowOf u i + m j) (rowOf v i) := by
  let f (i : Fin k) (j : A) := if rowOf u i + m j = rowOf v i then a j else 0
  have hs (i : Fin k) : Summable (fun j => ‖f i j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h
    intro j
    unfold f
    split <;> simp
  refine Eq.trans ?_ (pi_tsum f hs)
  unfold collect
  refine tsum_congr fun j => ?_
  have he : u + blockExp m j = v ↔ ∀ i, rowOf u i + m (j i) = rowOf v i := by
    constructor
    · exact fun h i => congrArg (fun a => rowOf a i) h
    · rintro h
      ext ⟨i,l⟩
      exact congrFun (h i) l
  simp only [he]
  split
  next hp => simp [f,hp]
  next hp =>
    obtain ⟨i,hi⟩ := not_forall.mp hp
    exact (prod_eq_zero (mem_univ i) (show f i (j i) = 0 from ite_eq_right hi)).symm

end
end DSWBlock.Phase.Germ

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {k Q : ℕ} {r s : Radius}

lemma mon_blocks (u : Index (Fin k × I)) (x : Fin k × I → K) :
    mon u x = ∏ i : Fin k, mon (rowOf u i) (fun l => x (i,l)) := by
  rw [mon, Fintype.prod_prod_type]
  rfl

lemma shift_blocks (e : Expansion pz I r) (u : Index (Fin k × I)) (x : Fin k × I → K)
    (hx : ClosedPoint x) :
    (∑' j : Fin k → e.J, (∏ i, e.a (j i)) * mon (u + blockExp e.m j) x) =
      mon u x * ∏ i : Fin k, e.eval (fun l => x (i,l)) := by
  let f (i : Fin k) (j : e.J) :=
    e.a j * mon (rowOf u i + e.m j) (fun l => x (i,l))
  have hs (i : Fin k) : Summable (fun j => ‖f i j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (expansion_sum e)
    intro j
    rw [show f i j = _ from rfl, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mon_bound (fun l => hx (i,l)) _)
  have h (i : Fin k) : (∑' j, f i j) =
      mon (rowOf u i) (fun l => x (i,l)) * e.eval (fun l => x (i,l)) :=
    shift_eval e _ _ (fun l => hx (i,l))
  refine Eq.trans ?_ ((pi_tsum f hs).trans ?_)
  · refine tsum_congr fun j => ?_
    rw [mon_blocks, ← prod_mul_distrib]
    rfl
  · simp_rw [h]
    rw [prod_mul_distrib, mon_blocks]

theorem factored_collect (e : Expansion pz I r) (E : Expansion pz (Option (Fin k × I)) s)
    (he : ∀ x : Fin k × I → K, ClosedPoint x →
      E.eval (extension0 x) = ∏ i : Fin k, e.eval (fun l => x (i,l)))
    (u v : Index (Option (Fin k × I))) (hu : u none = 0) (hv : v none = 0) :
    collect E.a (fun j => u + E.m j) v =
      ∏ i, collect e.a (fun j => rowOf (rest u) i + e.m j) (rowOf (rest v) i) := by
  rw [faceCollect E _ _ hv, ← collect_blocks _ _ _ _ (expansion_sum e)]
  refine collect_agree _ _ _ _ (faceA_sum E u) (pi_abs_sum _ (fun _ => expansion_sum e)) ?_ _
  intro x hx
  rw [faceEval E u x hx, he x hx, shift_blocks e _ x hx]
  congr 1
  rw [mon,Fintype.prod_option]
  simp [hu,extension0,rest,mon]

theorem factored_entry (e : Expansion pz I r) (E : Expansion pz (Option (Fin k × I)) s)
    (hQ : pz ≤ Q) (hf : e.fits Q) (hF : E.fits Q)
    (he : ∀ x : Fin k × I → K, ClosedPoint x →
      E.eval (extension0 x) = ∏ i : Fin k, e.eval (fun l => x (i,l)))
    (b : Index I) (B u v : Index (Option (Fin k × I)))
    (hB : B none = 0) (hb : ∀ i, rowOf (rest B) i = b)
    (hv : v none = 0) :
    matrixEntry (E.act B hQ) v u = if u none = 0 then
      ∏ i, matrixEntry (e.act b hQ) (rowOf (rest v) i) (rowOf (rest u) i) else 0 := by
  have h : (Q • v + B) none = 0 := by simp [hv,hB]
  rw [act_entry E hQ hF]
  split
  next hu =>
    rw [factored_collect e E he u _ hu h]
    refine prod_congr rfl fun i _ => ?_
    rw [act_entry e hQ hf, ← hb i]
    rfl
  next hu =>
    unfold collect
    have hh (j) : u + E.m j ≠ Q • v + B := by
      intro hx
      have hp := (congrFun hx none).trans h
      simp only [Pi.add_apply, Nat.add_eq_zero_iff] at hp
      exact hu hp.1
    simp only [hh, ite_false]
    simp

end
end DSWBlock.Phase.Germ

end zPdEntries

section zPdTensor

/- Adapted from Tensor.lean, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Dwork Finset TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] {k : ℕ} {r s : Radius}

lemma pi_total (f : Fin k → A → K)
    (h : Summable (fun j : Fin k → A => ∏ i, f i (j i))) :
    (∑' j : Fin k → A, ∏ i, f i (j i)) = ∏ i, ∑' x, f i x := by
  induction k with
  | zero => rw [tsum_fintype]; simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
    have he : Summable (fun j : A × (Fin k → A) =>
        f 0 j.1 * ∏ i : Fin k, f i.succ (j.2 i)) := by
      refine (e.summable_iff.mpr h).congr ?_
      rintro ⟨x,y⟩
      simp only [e,Function.comp_apply,Fin.prod_univ_succ,Fin.consEquiv_apply,
        Fin.cons_zero,Fin.cons_succ]
    rw [← e.tsum_eq, Fin.prod_univ_succ]
    refine Eq.trans ?_ (he.tsum_prod.trans ?_)
    · refine tsum_congr ?_
      rintro ⟨x,y⟩
      simp only [e,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    · by_cases h0 : ∀ x, f 0 x = 0
      · simp [h0]
      obtain ⟨x,hx⟩ := not_forall.mp h0
      have ht : Summable (fun j : Fin k → A => ∏ i : Fin k, f i.succ (j i)) := by
        refine ((he.prod_factor x).mul_left (f 0 x)⁻¹).congr ?_
        exact fun j => inv_mul_cancel_left₀ hx _
      simp_rw [tsum_mul_left, tsum_mul_right, ih (fun i => f i.succ) ht]

abbrev Dual (I : Type) [Fintype I] (r : Radius) := TSeries pz I r →L[K] K

lemma dual_expand (l : Dual I r) (x : TSeries pz I r) :
    HasSum (fun u => x u * l (basic pz r u)) (l x) := by
  have he (u) : WeightedC0.single (w := rad pz r) u (x u) = x u • basic pz r u := by
    simpa only [basic,mul_one] using (WeightedC0.single_smul (w := rad pz r) u (x u) 1)
  have hs := l.hasSum (WeightedC0.hasSum_single x)
  simp only [he, map_smul, smul_eq_mul] at hs
  exact hs

lemma dual_ext {l f : Dual I r} (h : ∀ u, l (basic pz r u) = f (basic pz r u)) :
    l = f := by
  ext x
  have hs := dual_expand l x
  simp only [h] at hs
  exact hs.unique (dual_expand f x)

lemma dual_exists (a : Index I → K) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ u, ‖a u‖ ≤ C * (rad pz r u).1) :
    ∃ l : Dual I r, ∀ u, l (basic pz r u) = a u := by
  let T (u : Index I) : TSeries pz I r := WeightedC0.single 0 (a u)
  have h (u) : ‖T u‖ ≤ C * (rad pz r u).1 := by
    rw [show T u = _ from rfl, WeightedC0.norm_single]
    simpa [rad,total] using ha u
  refine ⟨(WeightedC0.coordCLM 0).comp (WeightedC0.mkCLM T C hC h),fun u => ?_⟩
  simp [basic,T]

def faceIndex (j : Fin k → Index I) : Index (Option (Fin k × I)) :=
  fun i => i.elim 0 (fun l => j l.1 l.2)

omit [Fintype I] in
omit [BasePrime] in
lemma faceIndex_inj : Function.Injective (faceIndex (I := I) (k := k)) :=
  fun _ _ h => funext fun i => funext fun l => congrFun h (some (i,l))

omit [Fintype I] in
omit [BasePrime] in
lemma faceIndex_range (u : Index (Option (Fin k × I))) (hu : u none = 0) :
    u ∈ Set.range (faceIndex (I := I) (k := k)) := by
  refine ⟨rowOf (rest u),?_⟩
  funext i
  cases i with
  | none => exact hu.symm
  | some p => rfl

lemma rad_blocks (s : Radius) (u : Index (Option (Fin k × I))) (hu : u none = 0) :
    (rad pz s u).1 = ∏ i, (rad pz s (rowOf (rest u) i)).1 := by
  simp only [rad, total, Fintype.sum_option,hu,zero_add,Fintype.sum_prod_type,
    rowOf,rest,mul_sum, prod_pow_eq_pow_sum]

def faceValue (k : ℕ) (l : Dual I r) (u : Index (Option (Fin k × I))) : K :=
  if u none = 0 then ∏ i, l (basic pz r (rowOf (rest u) i)) else 0

lemma faceDual_exists (k : ℕ) (l : Dual I r) :
    ∃ L : Dual (Option (Fin k × I)) r, ∀ u, L (basic pz r u) = faceValue k l u := by
  refine dual_exists _ (‖l‖^k) (by positivity) ?_
  intro u
  unfold faceValue
  split
  next h =>
    rw [norm_prod,rad_blocks r u h]
    have hl := prod_le_prod₀ (s := (univ : Finset (Fin k))) (fun _ _ => norm_nonneg _)
      (fun i _ => l.le_opNorm (basic pz r (rowOf (rest u) i)))
    simpa only [norm_basic,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using hl
  next =>
    rw [norm_zero]
    exact mul_nonneg (by positivity) (rad pz r u).2.le

end
end DSWBlock.Phase.Germ

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Dwork Finset TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {k : ℕ} {r : Radius}
    {l : Dual I r} {L : Dual (Option (Fin k × I)) r}

lemma faceColumn (h : ∀ u, L (basic pz r u) = faceValue k l u)
    (x : TSeries pz (Option (Fin k × I)) r) :
    HasSum (fun j : Fin k → Index I =>
      x (faceIndex j) * ∏ i, l (basic pz r (j i))) (L x) := by
  have hs := dual_expand L x
  have hz (u : Index (Option (Fin k × I)))
      (hu : u ∉ Set.range (faceIndex (I := I) (k := k))) : x u * L (basic pz r u) = 0 := by
    rw [h, faceValue, ite_eq_right (fun he => hu (faceIndex_range u he)),mul_zero]
  have ht := (faceIndex_inj.hasSum_iff hz).mpr hs
  simp only [h,faceValue] at ht
  exact ht

lemma faceTensor (h : ∀ u, L (basic pz r u) = faceValue k l u)
    (x : TSeries pz (Option (Fin k × I)) r)
    (a : Fin k → TSeries pz I r)
    (hx : ∀ j : Fin k → Index I, x (faceIndex j) = ∏ i, a i (j i)) :
    L x = ∏ i, l (a i) := by
  let f (i : Fin k) (j : Index I) := a i j * l (basic pz r j)
  have hh : HasSum (fun j : Fin k → Index I => ∏ i, f i (j i)) (L x) := by
    simp only [f, prod_mul_distrib]
    simpa only [hx] using faceColumn h x
  rw [← hh.tsum_eq, pi_total f hh.summable]
  exact prod_congr rfl fun i _ => (dual_expand l (a i)).tsum_eq

lemma faceZero (h : ∀ u, L (basic pz r u) = faceValue k l u)
    (x : TSeries pz (Option (Fin k × I)) r)
    (hx : ∀ j : Fin k → Index I, x (faceIndex j) = 0) : L x = 0 := by
  rw [← (faceColumn h x).tsum_eq]
  simp [hx]

lemma faceNonzero (h : ∀ u, L (basic pz r u) = faceValue k l u) (hl : l ≠ 0) :
    L ≠ 0 := by
  have hn : ∃ u, l (basic pz r u) ≠ 0 := by
    by_contra! he
    exact hl (dual_ext fun u => he u)
  obtain ⟨u,hu⟩ := hn
  have he : L (basic pz r (faceIndex (fun _ : Fin k => u))) = (l (basic pz r u))^k := by
    rw [h,faceValue,ite_eq_left (by rfl)]
    change (∏ _ : Fin k, l (basic pz r u)) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  intro hz
  rw [hz,zero_apply] at he
  exact pow_ne_zero k hu he.symm

lemma leftPower (F : Op pz I r) (z : K) (h : ∀ x, z * l (F x) = l x)
    (d : ℕ) (x : TSeries pz I r) : z^d * l ((F^d) x) = l x := by
  induction d with
  | zero => rw [pow_zero,pow_zero,one_mul]; rfl
  | succ d ih =>
    rw [pow_succ,pow_succ',mul_assoc]
    exact (congrArg (z^d * ·) (h ((F^d) x))).trans ih

theorem faceEigen (h : ∀ u, L (basic pz r u) = faceValue k l u)
    (F : Op pz I r) (G : Op pz (Option (Fin k × I)) r) (d : ℕ) (z : K)
    (hf : ∀ x, z * l (F x) = l x)
    (hg : ∀ (u v : Index (Option (Fin k × I))), v none = 0 →
      matrixEntry G v u = if u none = 0 then
        ∏ i, matrixEntry (F^d) (rowOf (rest v) i) (rowOf (rest u) i) else 0) :
    ∀ x, (z^k)^d * L (G x) = L x := by
  suffices H : (z^k)^d • (L.comp G) = L by
    exact fun x => DFunLike.congr_fun H x
  apply dual_ext
  intro u
  change (z^k)^d * L (G (basic pz r u)) = _
  rw [h,faceValue]
  split
  next hu =>
    let a (i : Fin k) := (F^d) (basic pz r (rowOf (rest u) i))
    have ha (j : Fin k → Index I) : G (basic pz r u) (faceIndex j) = ∏ i, a i (j i) := by
      change matrixEntry G (faceIndex j) u = _
      rw [hg _ _ rfl,ite_eq_left hu]
      rfl
    have hz : (z^k)^d = ∏ _i : Fin k, z^d := by
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul,mul_comm k d]
    rw [faceTensor h _ a ha,hz,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => leftPower F z hf d _
  next hu =>
    have ha (j : Fin k → Index I) : G (basic pz r u) (faceIndex j) = 0 :=
      (hg u (faceIndex j) rfl).trans (ite_eq_right hu)
    rw [faceZero h _ ha, mul_zero]

end
end DSWBlock.Phase.Germ

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

theorem Model.mult_unique {v : ℕ → ℤ} (M N : Model v) {z : K} (hz : z ≠ 0) :
    M.mult z = N.mult z := by
  have h := (N.diff.poles N.g0 N.h0 N.entG N.entH z hz).sub
    (M.diff.poles M.g0 M.h0 M.entG M.entH z hz)
  apply sub_eq_zero.mp
  apply atom_pole hz
  convert h using 1
  simp only [Model.mult, scale_atom z (_-_ : ℤ), scale_atom z (weight _ _ _),
    Int.cast_sub, map_sub, sub_mul]
  abel

variable {r : Radius} {I J : Type} [Fintype I] [Fintype J]
    {a : J → FF pz 1 1} {W : J → Index I}

lemma period_operator (R : Realization (by decide : 0 < 1) a W r) {d : ℕ} (hd : 0 < d) :
    ∃ f : Expansion pz I r, f.realizes d (fun j => lift pz 1 1 (a j)) W ∧
      ∀ T, f.operator hd T univ = (R.op T univ)^d := by
  obtain ⟨f,hf,h⟩ := R.realizes.iterate (podd : Odd pz)
    (fun j n hn => fixed_base (by decide : 0 < 1) hn _) (by decide) hd
  rw [one_mul] at hf
  refine ⟨f,hf,fun T => ?_⟩
  have he := h T univ
  simp only [Realization.op, Reduction.L, card_univ, Nat.sub_self, mul_zero, pow_zero, one_smul]
  simpa only [one_mul] using he

lemma top_block_entries {A : Type} [Fintype A] {k d : ℕ} {hd : 0 < d} {s : Radius}
    {y : A → FF pz d 1} {V : A → Index (Option (Fin k × I))}
    (R : Realization (by decide : 0 < 1) a W r) (Z : Realization hd y V s)
    (T : Finset I) (H : Finset (Option (Fin k × I)))
    (he : ∀ x : Fin k × I → K, ClosedPoint x → Z.e.eval (extension0 x) =
      ∏ i : Fin k, ∏ j, Expansion.split pz d (lift pz 1 1 (a j) *
        mon (W j) (fun l => x (i,l))))
    (hB : digit (pz^d) H (univ.erase none) none = 0)
    (hb : ∀ i, rowOf (rest (digit (pz^d) H (univ.erase none))) i = digit (pz^d) T univ)
    (u v : Index (Option (Fin k × I))) (hv : v none = 0) :
    matrixEntry (Z.logOp H none univ) v u = if u none = 0 then
      ∏ i, matrixEntry ((R.op T univ)^d) (rowOf (rest v) i) (rowOf (rest u) i)
    else 0 := by
  obtain ⟨f,hf,hop⟩ := period_operator R hd
  have hg (x : Fin k × I → K) (hx : ClosedPoint x) :
      Z.e.eval (extension0 x) = ∏ i : Fin k, f.eval (fun l => x (i,l)) := by
    rw [he x hx]
    refine prod_congr rfl fun i _ => ?_
    exact (hf.2 (fun l => x (i,l)) (fun l => hx (i,l))).symm
  have ht : Z.logOp H none univ = Z.e.operator hd H (univ.erase none) := by
    rw [Realization.logOp,Reduction.logL,card_univ,Nat.sub_self,mul_zero,pow_zero,one_smul]
    apply congrArg (Z.e.operator hd H)
    ext i
    simp
  rw [ht]
  have h := factored_entry f Z.e (p_le pz hd) hf.1 Z.realizes.1 hg _ _ u v hB hb hv
  refine h.trans ?_
  change (if u none = 0 then ∏ i,
    matrixEntry (f.operator hd T univ) (rowOf (rest v) i) (rowOf (rest u) i) else 0) = _
  rw [hop T]

end
end DSWBlock.Phase.Germ

end zPdTensor
