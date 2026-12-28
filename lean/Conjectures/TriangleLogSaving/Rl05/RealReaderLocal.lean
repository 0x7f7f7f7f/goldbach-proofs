import Conjectures.TriangleLogSaving.Rl05.RealReaderMean

noncomputable section
namespace Twist.RL

open Osc Many Finset Filter MeasureTheory
open PrimeRows (X)
open scoped Classical ComplexConjugate

variable {K : ℕ} {S : Many.Spec K} {b : Base} {T l L : ℝ} {j k : ℤ}

lemma onlyReal_support (f : ℂ → ℂ) : tsupport (onlyReal f) ⊆ tsupport f := by
  apply closure_mono
  intro z hz
  exact fun he => hz (by simp [onlyReal,he])

def realTickets (S : Many.Spec K) (j : ℤ) (x : X K) :=
  (tickets S j x).filter fun i => i.1.im = 0

lemma real_transit (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ neighbors T j)
    (x : X K) {f : ℂ → ℂ} (hf : tsupport f ⊆ tile k 1) :
    S.reader k (onlyReal f) x = ∑ i ∈ realTickets S j x, f i.1 := by
  rw [transit h hj hk x ((onlyReal_support f).trans hf),realTickets,sum_filter]
  rfl

lemma real_pair (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ neighbors T j)
    (p : Pulse b L) (x : X K) :
    (localPairAt S T L j k x).re = ∑ i ∈ realTickets S j x, ∑ d ∈ realTickets S j x,
      spotSide j T i.1 * spotSide k T d.1 * (kernel L i.1 d.1).re := by
  let O := realTickets S j x
  let H (i d : Occ) (v : ℝ) := piece j T (L*v) i.1 * conj (piece k T (L*v) d.1)
  have hc (i d) : Continuous (H i d) := (piece_ct j T L i.1).mul
    (continuous_star.comp (piece_ct k T L d.1))
  have he : localPairAt S T L j k x = sample (fun v => ∑ i ∈ O, ∑ d ∈ O, H i d v) := by
    refine sample_same fun v hv => ?_
    have ht (r) (hr : r ∈ neighbors T j) :
        waveAt S T (L*v) r x = ∑ i ∈ O, piece r T (L*v) i.1 :=
      real_transit h hj hr x ((weigh_piece _ h.large (p.high hv)).support.trans Set.inter_subset_left)
    rw [ht _ (home hj),ht _ hk,map_sum,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum ..
  rw [he,sample_sum O (fun i v => ∑ d ∈ O, H i d v)
    (fun i _ => (continuous_finsetSum _ fun d _ => hc i d).continuousOn),Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sample_sum O (H i) fun d _ => (hc i d).continuousOn,Complex.re_sum]
  exact sum_congr rfl fun d _ => relay ..

lemma real_diag (h : Many.Hall S b T l) (hj : j ∈ indices T) {R : Ruler b} (x : X K) :
    (localDiagAt S T R.L j x).re = ∑ i ∈ realTickets S j x, R.item j T i.1 i.1 := by
  let H (i : Occ) (v : ℝ) := Osc.diag j T (R.L*v) i.1
  have he : localDiagAt S T R.L j x = sample (fun v => ∑ i ∈ realTickets S j x, H i v) :=
    sample_same fun v hv => real_transit h hj (home hj) x
      ((Osc.weigh_diag j h.large (R.pulse.high hv)).support.trans Set.inter_subset_left)
  rw [he,sample_sum (realTickets S j x) H (fun i _ =>
    (diag_ct j T R.L i.1).continuousOn),Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [H,diag_split]
  rw [sample_const,Complex.re_ofReal_mul,Ruler.item,same_spot h.large,kernel]

lemma real_all (h : Many.Hall S b T l) (hj : j ∈ indices T) (R : Ruler b) (x : X K) :
    (∑ k ∈ neighbors T j, (localPairAt S T R.L j k x).re) =
      ∑ p ∈ realTickets S j x ×ˢ realTickets S j x, R.entryAt j T p := by
  rw [sum_congr rfl (fun k hk => real_pair h hj hk R.pulse x),sum_product,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [Ruler.entryAt,Ruler.item,mixed]
  simp [mul_sum,sum_mul]

lemma act_filter (R : Ruler b) (j : ℤ) (T : ℝ) (O : Finset Occ) :
    act R j T O = R.actual j T (O.filter fun i => i.1.im = 0) := by
  rw [act,← sum_filter,Ruler.actual]
  apply sum_congr _ fun _ _ => rfl
  ext p
  simp only [mem_filter,mem_offDiag]
  tauto

lemma act_eq (h : Many.Hall S b T l) (hj : j ∈ indices T) (R : Ruler b) (x : X K) :
    act R j T (tickets S j x) =
      (∑ k ∈ neighbors T j, (localPairAt S T R.L j k x).re) - (localDiagAt S T R.L j x).re := by
  rw [act_filter,real_all h hj R x,real_diag h hj x,← diag_union_offDiag,
    sum_union (disjoint_diag_offDiag _),sum_diag]
  exact (add_sub_cancel_left _ _).symm

lemma act_average (h : Many.Hall S b T l) (hj : j ∈ indices T) (R : Ruler b) :
    (∫ x, act R j T (tickets S j x) ∂law K) =
      (∑ k ∈ neighbors T j, (meanPairAt S T R.L j k).re) - (meanDiagAt S T R.L j).re := by
  have hi (k) (hk : k ∈ neighbors T j) :
      Integrable (fun x => (localPairAt S T R.L j k x).re) (law K) :=
    (pair_average h hj (way hk).1 R.pulse).2.re
  have hd : Integrable (fun x => (localDiagAt S T R.L j x).re) (law K) :=
    (diag_average h hj R.pulse).2.re
  simp_rw [act_eq h hj R]
  rw [integral_sub (integrable_finsetSum _ hi) hd,integral_finsetSum _ hi]
  congr 1
  · exact sum_congr rfl fun k hk => by
      rw [(pair_average h hj (way hk).1 R.pulse).1,ev]
      exact integral_re (pair_average h hj (way hk).1 R.pulse).2
  rw [(diag_average h hj R.pulse).1,ev]
  exact integral_re (diag_average h hj R.pulse).2

lemma act_le (hj : j ∈ indices T) (R : Ruler b) (O : Finset Occ) :
    |act R j T O| ≤ Ruler.funds j T O * 81 := by
  unfold act
  refine Ruler.sum_crude hj (R := R) ?_
  intro p _
  split <;> simp

lemma act_mom (h : Many.Hall S b T l) (hj : j ∈ indices T) (R : Ruler b) :
    Mom (law K) 2 (fun x => act R j T (tickets S j x)) (b.w 7) := by
  have hc := crowd_mom h hj
  have hh := (hc.mul_one hc).const_mul (81:ℝ)
  rw [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 81),b.prod] at hh
  apply (hh.weak (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) (by decide))).via
  · simp_rw [act_eq h hj R]
    exact (Finset.aestronglyMeasurable_fun_sum (neighbors T j) fun k hk =>
      Complex.continuous_re.comp_aestronglyMeasurable
        (pair_average h hj (way hk).1 R.pulse).2.aestronglyMeasurable).sub
      (Complex.continuous_re.comp_aestronglyMeasurable
        (diag_average h hj R.pulse).2.aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs]
  refine (act_le hj R _).trans ?_
  apply (mul_le_mul_of_nonneg_right (cash h hj x) (by norm_num : (0:ℝ) ≤ 81)).trans
  rw [sq,mul_comm _ (81:ℝ)]
  exact Real.le_norm_self _

end Twist.RL
end
