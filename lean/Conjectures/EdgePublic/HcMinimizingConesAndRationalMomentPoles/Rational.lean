import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Cells

noncomputable section
namespace ConeGF
open scoped Classical
variable {r p K q : ℕ}
abbrev Poly (r : ℕ) := AddMonoidAlgebra ℚ (N r)
def charM (z : E r) : Multiplicative (N r) →* ℝ where
  toFun n := mono z n.toAdd
  map_one' := by change mono z 0 = 1; simp [mono]
  map_mul' a b := by
    change mono z (a.toAdd + b.toAdd) = _
    simp [mono,pow_add,Finset.prod_mul_distrib]
def ev (z : E r) := AddMonoidAlgebra.lift ℚ ℝ (N r) (charM z)
theorem ev_single (z : E r) (v : N r) (x : ℚ) :
    ev z (AddMonoidAlgebra.single v x) = (x:ℝ)*mono z v := by
  unfold ev
  rw [AddMonoidAlgebra.lift_single, Rat.smul_def]
  rfl
theorem ev_poly (z : E r) (f : Poly r) :
    ev z f = ∑ n ∈ f.coeff.support, (f.coeff n:ℝ)*mono z n := by
  unfold ev
  rw [AddMonoidAlgebra.lift_apply', Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq_ratCast]
  rfl

def ok (q : ℕ) (H : E r → ℝ) (μ : N r → ℝ) (z : E r) :=
  Summable (fun n => μ n * mono z n) ∧
  ∀ v : N r, v ≠ 0 → (q:ℝ)^(-H (X v)) * mono z v < 1

private def ratOn (q : ℕ) (H : E r → ℝ) (μ : N r → ℝ) (S : Set (N r)) :=
  ∃ U W : Poly r, ∀ z, ok q H μ z →
    ev z W ≠ 0 ∧ ev z W * (∑' n : S, μ n * mono z n) = ev z U

private theorem union_tsum {f : N r → ℝ} (hf : Summable f) {S T : Set (N r)}
    (h : Disjoint S T) :
    (∑' n : ↥(S ∪ T), f n) = (∑' n : S, f n) + ∑' n : T, f n := by
  rw [tsum_subtype,tsum_subtype,tsum_subtype, Set.indicator_union_of_disjoint h,
    ← (hf.indicator S).tsum_add (hf.indicator T)]

private theorem finite_rat {H : E r → ℝ} {μ : N r → ℝ} (hμ : ∀ n, ∃ x : ℚ, μ n = x)
    (S : Set (N r)) (hs : S.Finite) : ratOn q H μ S := by
  choose b hb using hμ
  let := hs.fintype
  refine ⟨∑ n : S, AddMonoidAlgebra.single n.val (b n), 1, ?_⟩
  intro z _
  rw [map_one, one_mul, tsum_fintype, map_sum]
  refine ⟨one_ne_zero, Finset.sum_congr rfl ?_⟩
  intro n _
  rw [ev_single, hb]

private theorem union_rat {H : E r → ℝ} {μ : N r → ℝ} (S T : Set (N r))
    (h : Disjoint S T) (hs : ratOn q H μ S) (ht : ratOn q H μ T) :
    ratOn q H μ (S ∪ T) := by
  obtain ⟨a,b,hs⟩ := hs
  obtain ⟨c,d,ht⟩ := ht
  refine ⟨a*d+c*b,b*d,fun z hz => ?_⟩
  obtain ⟨hb,ha⟩ := hs z hz
  obtain ⟨hd,hc⟩ := ht z hz
  rw [map_mul, union_tsum hz.1 h, map_add, map_mul, map_mul, ← ha, ← hc]
  exact ⟨mul_ne_zero hb hd,by ring⟩


private theorem shift_rat {H : E r → ℝ} {μ : N r → ℝ} (hl : law p K q H μ)
    (S : Set (N r)) (v : N r) (hS : S.Nonempty) (hv : v ≠ 0)
    (hd : ∀ n ∈ S, dirOK p K n v) (ht : ∀ n ∈ S, n+v ∈ S)
    (h : ratOn q H μ (S \ ((fun n => n+v) '' S))) : ratOn q H μ S := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨u,hu⟩ := hS
  obtain ⟨x,hx⟩ := (hl.2 u v hv (hd u hu)).1
  let T := (fun n => n+v) '' S
  have hts : T ⊆ S := Set.image_subset_iff.mpr (fun n hn => ht n hn)
  refine ⟨a, b*(1-AddMonoidAlgebra.single v x), fun z hz => ?_⟩
  obtain ⟨hb,ha⟩ := h z hz
  rw [map_mul,map_sub,map_one,ev_single,← hx]
  refine ⟨mul_ne_zero hb (sub_ne_zero.mpr (hz.2 v hv).ne'), ?_⟩
  let f := fun n => μ n * mono z n
  let m := (q:ℝ)^(-H (X v)) * mono z v
  have he : (∑' n : T, f n) = (∑' n : S, f n) * m := by
    unfold T
    rw [tsum_image f (Set.injOn_of_injective (fun _ _ h => add_right_cancel h)), ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    have hm : mono z (n.val + v) = mono z n * mono z v := by
      simp [mono,pow_add,Finset.prod_mul_distrib]
    unfold f m
    rw [(hl.2 _ _ hv (hd _ n.property)).2, hm]
    ring
  have decomp := union_tsum (f:=f) hz.1 (Set.disjoint_sdiff_left (s := T) (t := S))
  rw [Set.sdiff_union_of_subset hts, he] at decomp
  change ev z b * (∑' n : ↥(S \ T), f n) = _ at ha
  change ev z b * (1-m) * (∑' n : S, f n) = _
  rw [← ha, show (∑' n : ↥(S \ T), f n) =
      (∑' n : S, f n) - (∑' n : S, f n) * m by linarith only [decomp]]
  ring

theorem rational_series {H : E r → ℝ} {μ : N r → ℝ} (hp : 2 ≤ p) (hK : 0 < K)
    (hl : law p K q H μ) :
    ∃ U W : Poly r, ∀ z, ok q H μ z →
      ev z W ≠ 0 ∧ ev z W * (∑' n, μ n * mono z n) = ev z U := by
  have h := cells r p K hp hK (ratOn q H μ) (finite_rat hl.1) union_rat (shift_rat hl)
  obtain ⟨a,b,h⟩ := h
  refine ⟨a,b,fun z hz => ?_⟩
  have t := h z hz
  rw [tsum_subtype Set.univ (fun n => μ n * mono z n), Set.indicator_univ] at t
  exact t

end ConeGF
