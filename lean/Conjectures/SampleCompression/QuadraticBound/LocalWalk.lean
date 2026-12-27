import Conjectures.SampleCompression.QuadraticBound.PublicReturn
import Conjectures.SampleCompression.QuadraticBound.ReturnSteps
import Conjectures.SampleCompression.QuadraticBound.FullTerminal

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree
open Finset Real Finish Potential Prefix Compactness Reduction Teaching Teaching.TraceEntropy
open Teaching.Prediction RootEdges Return
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {sample : Sample X}
  {q : Law ↥H} {Z : Type} [Fintype Z] [DecidableEq Z]
  {N : ℕ} {z : Rows q → Z} {Y : Rows q → Mask N} {d n m : ℕ} {C t R : ℝ}

structure Evaluated (sample : Sample X) (q : Law ↥H) (z : Rows q → Z) (Y : Rows q → Mask N)
    (d n m : ℕ) (C t : ℝ) where
  S : Type
  s : S
  K : PublicTree.Kernel S (Base d N) (Extra d N t)
  r : TreeProcess K s (↥sample × Bool) d C (logD d) t m N
  u : Stream r (Return.survivors N m n)
  Q : S → Law (Rows q)
  E : S → Finset ↥sample
  first : Q s = source q
  empty : E s = ∅
  full : ∀ x h, 0 < (Q x).prob h
  rates : ∀ x i, 0 < u.rate x i ∧ u.rate x i < 1
  score : ∀ x, r.test x = signed (Q x)
  price : ∀ x, r.potential x = GlobalPotential.value (Q x) (source q)
    (GibbsBudget.product (u.rate x) (rates x)) z (old q (E x)) Y
  same : ∀ x a, 0 < K.prob x a →
    push (Q (K.next x a)).prob z = push (Q x).prob z
  charge : ∀ x a, 0 < K.prob x a → (E (K.next x a)).card ≤ (E x).card + r.added x a
  credit : ∀ x, ((E x).card : ℝ) * (d*logD d) ≤ 2*C*m*(r.H x - r.H s)

namespace Evaluated
variable (e : Evaluated sample q z Y d n m C t)

theorem width_bound (sc : Scale C d (logD d) t R m N) (x : e.S) :
    ((e.E x).card:ℝ) ≤ 2*C^2*m := by
  have hd := sc.dp
  have hl := sc.lp
  have hc := sc.cp
  apply le_of_mul_le_mul_right _ (mul_pos hd hl)
  exact (e.credit x).trans ((mul_le_mul_of_nonneg_left (e.r.trace x)
    (by positivity : (0:ℝ) ≤ 2*C*m)).trans_eq (by ring))

theorem first_price (sc : Scale C d (logD d) t R m N) (hm : m ≤ n)
    (hc : 352000000 ≤ C) (sparse : ∀ i, width (Y i) ≤ 8800*d) :
    TraceEntropy.cond (source q) z Y - C*d*log (exp 1*((N:ℝ)/Return.survivors N m n)) ≤
      e.r.potential e.s := by
  have hn' : 0 < n := lt_of_lt_of_le (Nat.cast_pos.mp sc.mp) hm
  have pos := SurvivorSet.rounded_positive (Nat.cast_pos.mp sc.np) (Nat.cast_pos.mp sc.mp) hn'
  have fit := SurvivorSet.rounded_upper (N := N) hm hn'
  rw [e.price,e.first,e.empty]
  have hr := e.u.rates
  generalize e.rates e.s = hk
  revert hk
  rw [hr]
  exact fun h => start_price pos fit hc source_pos z (old q (∅ : Finset ↥sample))
    (vc_sparse Y sparse) h

theorem last_price (x : e.S) :
    e.r.potential x ≤ TraceEntropy.cond (e.Q x) z
      (fun h => (old q (e.E x) h, RootEdges.read Y (e.u.retained x) h)) + (N:ℝ)/(d:ℝ)^6 := by
  rw [e.price]
  exact read_end _ (e.full x) z Y (e.E x) (e.rates x) d

set_option maxHeartbeats 600000 in
def bridge (sc : Scale C d (logD d) t R m N)
    (hm : m ≤ n) (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R)
    (hc : 352000000 ≤ C) (hv : Menu.VCAtMost H d)
    (sparse : ∀ i, width (Y i) ≤ 8800*d)
    (info : TraceEntropy.cond (source q) z Y ≤ d*R) :
    Bridge sample q z Y e.r e.u where
  Q := e.Q
  columns := e.E
  empty := e.empty
  first := e.first
  score := e.score
  fixed := e.same
  charge := e.charge
  root := e.first_price sc hm hc sparse
  upper x := (e.last_price x).trans
    (end_entropy sc hm hn (by linarith only [hc]) hv _ z Y sparse _ (e.width_bound sc x) _)
  entropy := by
    constructor
    · rw [← info_sum]
      exact sum_nonneg fun i _ => mul_nonneg ((source q).nonneg i) (info_nonneg _ _ _ _)
    · linarith only [info,mul_le_mul_of_nonneg_left sc.high sc.dp.le]
  endpoint x _ _ := e.last_price x

end Evaluated

def LocalWalk : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ (C : ℝ) (d₀ : ℕ), 352000000 ≤ C ∧ K ≤ C ∧
    ∀ (X : Type) [Finite X] (H : Set (X → Bool)) [Fintype ↥H] (d : ℕ),
      d₀ ≤ d → 1 ≤ d → H.Nonempty → Menu.VCAtMost H d →
      ∀ S : Sample X, Realizable H S → S.Nonempty →
      ∀ R : ℝ, 1 ≤ R → R ≤ K * log (exp 1 * d) →
      ∀ n : ℕ, (n : ℝ) ≤ K * (d:ℝ)^2 * R →
      let m := ⌈(d:ℝ)^2 / R^((1:ℝ)/10)⌉₊
      let t := (d:ℝ)^((1:ℝ)/1000)
      let M := ⌈t^1003⌉₊
      m < n → 0 < m → 0 < M → 2*M ≤ n → n ≤ M*m →
      Finish.Scale C d (logD d) t R m ((1100*M : ℕ):ℝ) →
      ∀ (q : Law ↥H) (Z : Type) [Fintype Z] [DecidableEq Z] (z : Rows q → Z)
        (Y : Rows q → Mask (1100*M)), VC Y (8800*d) →
        (∀ i, width (Y i) ≤ 8800*d) →
        TraceEntropy.cond (source q) z Y ≤ d*R →
        Nonempty (Evaluated S q z Y d n m C t)

theorem recorded_of_kernel (run : LocalWalk) : RecordedWalk := by
  intro K hK
  obtain ⟨C,d₀,hC,hKC,step⟩ := run K hK
  refine ⟨C,d₀,by linarith only [hC],hKC,?_⟩
  intro X _ H _ d large hd ne hv S hr hn R hl hu n bound m t M long hm hM fit near scale
    q Z _ _ z Y vc sparse info
  obtain ⟨st⟩ := step X H d large hd ne hv S hr hn R hl hu n bound long hm hM fit near scale
    q Z z Y vc sparse info
  have cap : (n:ℝ) ≤ C*(d:ℝ)^2*R := bound.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC (sq_nonneg _)) scale.rp.le)
  have hN : t^1003 ≤ ((1100*M:ℕ):ℝ) := by
    have le : t^1003 ≤ (M:ℝ) := Nat.le_ceil _
    push_cast
    linarith only [le, Nat.cast_nonneg (α := ℝ) M]
  exact ⟨(st.bridge scale long.le cap hC hv sparse info).histories scale hN
    (lt_trans hm long) cap⟩

theorem with_kernel (run : LocalWalk) : Pinned.quadratic6541 :=
  Endgame.with_shortening (from_histories (recorded_of_kernel run))

example : True := by
  fail_if_success have : Pinned.quadratic6541 := @with_kernel
  trivial

end SampleCompression.PublicTree
end
