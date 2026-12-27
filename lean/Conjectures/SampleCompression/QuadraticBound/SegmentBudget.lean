import Conjectures.SampleCompression.QuadraticBound.InitialCost

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.SegmentBudget

open Finset Real SampleCompression.Potential SampleCompression.Prices
  SampleCompression.Prefix SampleCompression.RootEdges SampleCompression.GibbsBudget
  SampleCompression.Drift SampleCompression.InitialCost

variable {n k : ℕ} {H J : Type*}

structure Base (n : ℕ) where
  a : Fin n → ℝ
  P : Law (Mask n)
  rates : ∀ i, 0 < a i ∧ a i < 1
  cap : ∀ i, a i ≤ 51/100
  bounds : ∀ i d, 0 ≤ excess a P i d ∧ excess a P i d ≤ 1/2

namespace Base

variable (g : Base n)

lemma local_valid {r : Fin n → ℝ} (hc : ∀ i, |r i - g.a i| ≤ (6/100) * g.a i)
    (i : Fin n) (d : Mask n) :
    Local (initial g.P i d) (g.a i) (r i) (excess g.a g.P i d) := by
  refine ⟨(g.rates i).1,g.cap i,(g.bounds i d).1,(g.bounds i d).2,?_,hc i⟩
  rw [excess,mul_div_cancel₀ _ (mul_pos (g.rates i).1 (sub_pos.mpr (g.rates i).2)).ne']
  ring

variable [Fintype H]

def avg (s : State H (Mask n)) := ∑ d, ∑ h, s.P d h * biasMass g.a g.P d

lemma avg_nonneg (s : State H (Mask n)) : 0 ≤ g.avg s :=
  sum_nonneg fun d _ => sum_nonneg fun h _ => mul_nonneg (s.P_nonneg d h)
    (sum_nonneg fun i _ => mul_nonneg (g.rates i).1.le (g.bounds i d).1)

lemma avg_fair {s : State H (Mask n)} (m : Move s) :
    (g.avg m.next + g.avg m.flip.next)/2 = g.avg s := by
  simp only [avg,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun d _ => sum_congr rfl fun h _ => ?_
  linear_combination biasMass g.a g.P d * m.fair_atom d h

end Base

variable [Fintype H]

structure Frame (g : Base n) (J : Type*) (C : ℝ) (s : State H (Mask n)) where
  r : Fin n → ℝ
  w : Fin n → ℝ
  close : ∀ i, |r i - g.a i| ≤ (6/100) * g.a i
  small : ∀ i, |w i| ≤ g.a i / 100
  square : ∀ i, (w i)^2 ≤ C * g.a i
  mask : s.μ.prob = weight (productCoins r)
  f : Mask n × H → J
  active : J → Bool
  α : Law (Fin n)
  uniform : ∀ i, α.prob i = (n:ℝ)⁻¹

def rate (C : ℝ) (n : ℕ) := 2048 * C / n

variable {g : Base n} {C : ℝ} {s : State H (Mask n)} [Fintype J] [DecidableEq J]

namespace Frame

variable (F : Frame g J C s)

def step (i : Fin n) : LeafMove.Step s J where
  P := g.P
  a := g.a
  r := F.r
  i := i
  w := F.w i
  u := excess g.a g.P i
  f := F.f
  active := F.active
  localBounds := g.local_valid F.close i
  small := F.small i
  productMask := F.mask

def move (i : Fin n) : Move s := (F.step i).move

def loss := ∑ i, F.α.prob i * ∑ d, ∑ h, s.P d h * (F.step i).loss (d,h)

theorem charge :
    ∑ i, F.α.prob i * (F.move i).charge ≤ 4 * F.loss + rate C n * g.avg s := by
  calc
    _ ≤ ∑ i, F.α.prob i * (2 * ∑ d, ∑ h, s.P d h *
      (2 * (F.step i).loss (d,h) + 1024 * C * g.a i * excess g.a g.P i d)) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
        exact (F.step i).charge_le C (F.square i)
    _ = _ := by
      simp only [loss,Base.avg,biasMass,rate,F.uniform,mul_sum]
      rw [sum_comm]
      conv_rhs => lhs; rw [sum_comm]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      conv_rhs => lhs; rw [sum_comm]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun h _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring

end Frame

inductive Segment (g : Base n) (J H : Type*) [Fintype J] [DecidableEq J] [Fintype H] (C : ℝ) :
    ℕ → State H (Mask n) → Type _ where
  | stop {m : ℕ} {s : State H (Mask n)} : Segment g J H C m s
  | node {m : ℕ} {s : State H (Mask n)} (F : Frame g J C s)
      (plus : ∀ i, Segment g J H C m (F.move i).next)
      (minus : ∀ i, Segment g J H C m (F.move i).flip.next) :
        Segment g J H C (m+1) s

namespace Segment

variable {m : ℕ}

def tree : {m : ℕ} → {s : State H (Mask n)} → Segment g J H C m s → Tree (Fin n) H (Mask n) s
  | _, _, .stop => .leaf
  | _, _, .node F a b => .node F.α F.move (fun i => tree (a i)) (fun i => tree (b i))

def loss : {m : ℕ} → {s : State H (Mask n)} → Segment g J H C m s → ℝ
  | _, _, .stop => 0
  | _, _, .node F a b => F.loss + ∑ i, F.α.prob i * ((loss (a i) + loss (b i))/2)

theorem charge (hC : 0 ≤ C) (T : Segment g J H C m s) :
    Tree.spend Move.charge T.tree ≤ 4 * T.loss + rate C n * m * g.avg s := by
  induction T with
  | @stop m s =>
    simp only [tree,Tree.spend,loss,mul_zero,zero_add]
    have hn := g.avg_nonneg s
    unfold rate
    positivity
  | @node m s F a b ha hb =>
    rw [tree,Tree.spend,loss]
    have hsum : ∑ i, F.α.prob i *
        ((Tree.spend Move.charge (a i).tree + Tree.spend Move.charge (b i).tree)/2) ≤
        4 * (∑ i, F.α.prob i * ((loss (a i) + loss (b i))/2)) + rate C n * m * g.avg s := by
      have hc : rate C n * m * g.avg s = ∑ i, F.α.prob i * (rate C n * m * g.avg s) := by
        rw [← sum_mul,F.α.total,one_mul]
      conv_rhs => rhs; rw [hc]
      rw [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm (4:ℝ),← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (F.α.nonneg i)
      have hf := congrArg (fun z => rate C n * m * z) (g.avg_fair (F.move i))
      linarith only [ha i,hb i,hf]
    simp only [mul_add,sum_add_distrib,Nat.cast_add,Nat.cast_one]
    linarith only [F.charge,hsum]

theorem potential (hC : 0 ≤ C) (T : Segment g J H C m s)
    {r : Law H} (hr : ∀ h, 0 < r.prob h) (Y : H → Mask n) (p : H → ℝ)
    (hp : ∀ w, dual s.q r s.μ (read Y) p ≤ dual s.q r s.μ (read Y) w)
    (hstart : s.P = Gibbs r s.μ (read Y) p (partition r s.μ (read Y) p))
    (hb : g.avg s ≤ k) :
    Tree.value r (read Y) s - 8 * T.loss - 2 * rate C n * m * k ≤
      Tree.finish (Tree.value r (read Y)) T.tree := by
  have hn : 0 ≤ rate C n * m := by unfold rate; positivity
  linarith only [T.tree.potential_charge hr (read Y) p hp hstart,
    T.charge hC,mul_le_mul_of_nonneg_left hb hn]

end Segment

variable {a : Fin n → ℝ} {q r : Law H} {Y : H → Mask n}

def gibbsBase (ha : ∀ i, 0 < a i ∧ a i < 1) (hs : ∀ i, a i ≤ 51/100)
    (hr : ∀ h, 0 < r.prob h) (Y : H → Mask n) (p : H → ℝ) : Base n where
  a := a
  P := gMask r (product a ha) Y p
  rates := ha
  cap := hs
  bounds := (tilted ha hr Y p).excess_bounds

def start (q : Law H) (ha : ∀ i, 0 < a i ∧ a i < 1) (K : Kernel H (Mask n)) :
    State H (Mask n) := ⟨q,product a ha,product_pos ha,K⟩

theorem segment_start (J : Type*) [Fintype J] [DecidableEq J]
    (ha : ∀ i, 0 < a i ∧ a i < 1) (hs : ∀ i, a i ≤ 51/100)
    (hq : ∀ h, 0 < q.prob h) (hr : ∀ h, 0 < r.prob h) (hc : VC Y k) :
    ∃ (p : H → ℝ) (K : Kernel H (Mask n)),
      (∀ w, dual q r (product a ha) (read Y) p ≤ dual q r (product a ha) (read Y) w) ∧
      joint q.prob K =
        Gibbs r (product a ha) (read Y) p (partition r (product a ha) (read Y) p) ∧
      (gibbsBase ha hs hr Y p).avg (start q ha K) ≤ k ∧
      ∀ (C : ℝ) (_ : 0 ≤ C) (m : ℕ)
        (T : Segment (gibbsBase ha hs hr Y p) J H C m (start q ha K)),
        cellPotential q.prob r.prob (product a ha) (read Y) -
          8 * T.loss - 2 * rate C n * m * k ≤ Tree.finish (Tree.value r (read Y)) T.tree := by
  obtain ⟨p,K,hp,hK,_⟩ := strong_duality hq hr (product_pos ha) (read Y)
  have hb : (gibbsBase ha hs hr Y p).avg (start q ha K) ≤ k := joint_budget ha hr hc p hK
  refine ⟨p,K,hp,hK,hb,?_⟩
  exact fun _ hC _ T => T.potential hC hr Y p hp hK hb

theorem first_segment (J : Type*) [Fintype J] [DecidableEq J] (hr : ∀ h, 0 < r.prob h)
    (hc : VC Y k) {v : ℝ} (hv : 0 < v) (hv' : v < 1) (hs : v ≤ 51/100) :
    let ha : ∀ i, 0 < scalar n v i ∧ scalar n v i < 1 := fun _ => ⟨hv,hv'⟩
    ∃ (p : H → ℝ) (K : Kernel H (Mask n)), ∀ (C : ℝ) (_ : 0 ≤ C) (m : ℕ)
      (T : Segment (gibbsBase ha (fun _ => hs) hr Y p) J H C m (start r ha K)),
      entropy (push r.prob Y) - 2 * (k:ℝ) * log (1/v) -
        8 * T.loss - 2 * rate C n * m * k ≤ Tree.finish (Tree.value r (read Y)) T.tree := by
  intro ha
  obtain ⟨p,K,_,_,_,ht⟩ := segment_start J ha (fun _ => hs) hr hr hc
  refine ⟨p,K,?_⟩
  intro C hC m T
  exact le_trans (sub_le_sub (sub_le_sub (initial_cost hr hc hv hv') le_rfl) le_rfl) (ht C hC m T)

end SampleCompression.SegmentBudget
