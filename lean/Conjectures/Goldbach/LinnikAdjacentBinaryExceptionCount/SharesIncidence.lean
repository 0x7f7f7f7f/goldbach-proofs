import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesPacked
/- Integer certificates for simultaneous slack testing. -/

/-! Simultaneous incidence checks for face projections. The mask of a
descendant is a subset of all walls retained by its ancestors. -/
namespace AdjacentPair.Shares.Cone.Packed
open Finset Filter MeasureTheory
open scoped Classical Topology
open Five

variable {P : Type}

def bit (i : ℕ) : ℕ := 2^(key i)

def maskList (a : List ℕ) := collect bit a

theorem test_bit (i j : ℕ) : (bit i).testBit (key j) = true ↔ i = j := by
  simp only [bit,Nat.testBit_two_pow,decide_eq_true_eq,key]
  omega

theorem test_mask (a : List ℕ) (i : ℕ) : (maskList a).testBit (key i) = true ↔ i ∈ a := by
  simp [maskList,collect_bit,test_bit]

def Walls.fan (T : Walls) (pt : P → Five.Point) : ℕ → ℕ → ℕ → Fan P ℕ → Bool
  | 0, _, _, _ => true
  | n+1, h, a, .step p b =>
    let u := maskList (b.map Prod.fst)
    let h' := u ||| (h ^^^ (h &&& T.pos (pt p)))
    decide (u ≠ 0) && decide ((u &&& T.pos (pt p) &&& h) = u) &&
      decide ((a &&& T.zero (pt p)) = a) &&
      b.all (fun c => fan T pt n h' (bit c.1 ||| a) c.2)
  | _+1, _, _, .stop => false

theorem fan_checked {T : Walls} (hT : T.sound) {pt : P → Five.Point}
    (hpt : ∀ p, den (pt p) < 131072) {k h a : ℕ} {s : Fan P ℕ} {H A : List ℕ}
    (hh : ∀ i, h.testBit (key i) = true → i ∈ H ∧ i < T.n)
    (ha : ∀ i ∈ A, a.testBit (key i) = true) (hs : T.fan pt k h a s = true) :
    s.valid (fun i p => dot (T.form i) (pt p)) k H A = true := by
  induction k generalizing h a s H A with
  | zero => rfl
  | succ k ih =>
    cases s with
    | stop => simp [Walls.fan] at hs
    | step p b =>
      simp only [Walls.fan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
      obtain ⟨⟨⟨hb,hb'⟩,hb''⟩,hc⟩ := hs
      simp only [Fan.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      refine ⟨⟨?_,?_⟩,?_⟩
      · cases b with
        | nil => simp [maskList,collect] at hb
        | cons => rfl
      · intro i hi
        have he := (congrArg (fun m : ℕ => m.testBit (key i)) hb'').symm
        simp only [Nat.testBit_and,ha i hi,Bool.true_and] at he
        exact ((T.zero_bit hT _ (hpt p) _).mp he.symm).2
      · intro q hq
        have hi := (test_mask (b.map Prod.fst) q.1).mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
        have he := congrArg (fun m : ℕ => m.testBit (key q.1)) hb'
        simp only [Nat.testBit_and,hi,Bool.true_and,Bool.and_eq_true] at he
        refine ⟨⟨(hh _ he.2).1,((T.pos_bit hT _ (hpt p) _).mp he.1).2⟩,
          ih ?_ ?_ (hc q hq)⟩
        · intro i h₀
          rw [Nat.testBit_or,Bool.or_eq_true] at h₀
          rcases h₀ with h | h₁
          · have he := congrArg (fun m : ℕ => m.testBit (key i)) hb'
            simp only [Nat.testBit_and,h,Bool.true_and,Bool.and_eq_true] at he
            exact ⟨List.mem_append.mpr (.inl ((test_mask _ _).mp h)),(hh _ he.2).2⟩
          · rw [Nat.testBit_xor,Nat.testBit_and] at h₁
            cases h₂ : h.testBit (key i) with
            | false => simp [h₂] at h₁
            | true =>
              have hh' := hh i h₂
              have hn : dot (T.form i) (pt p) ≤ 0 := by
                by_contra! hpos
                simp [h₂,(T.pos_bit hT _ (hpt p) _).mpr ⟨hh'.2,hpos⟩] at h₁
              exact ⟨List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hh'.1,decide_eq_true hn⟩)),
                hh'.2⟩
        · intro i hi
          rw [Nat.testBit_or,Bool.or_eq_true]
          rcases List.mem_cons.mp hi with rfl | hi
          · exact .inl ((test_bit _ _).mpr rfl)
          · exact .inr (ha _ hi)

structure Chart where
  T : Walls
  pt : ℕ → Five.Point
  flip : ℕ → ℕ

namespace Chart

variable {A : Type}

def Sound (c : Chart) : Prop :=
  c.T.sound ∧ (∀ p, den (c.pt p) < 131072) ∧
    ∀ i, c.T.form (c.flip i) = -c.T.form i

def grid (c : Chart) : Grid 5 ℕ where
  coord p := coord (c.pt p)
  den p := den (c.pt p)
  prod p := prod (c.pt p)
  det ps := det (ps.map c.pt)
  hcoord p := Five.grid.hcoord (c.pt p)
  hden p := Five.grid.hden (c.pt p)
  hpos p := Five.grid.hpos (c.pt p)
  hprod p := Five.grid.hprod (c.pt p)
  hdet u := by rw [List.map_ofFn]; exact Five.det_eq _

def valid (c : Chart) (test : List ℕ → A → Bool) : ℕ → Sheet ℕ ℕ A → Bool
  | h, .cut i l r =>
    decide (i < c.T.n ∧ c.flip i < c.T.n) &&
      valid c test (bit i ||| h) l && valid c test (bit (c.flip i) ||| h) r
  | h, .cell v a f =>
    test v a && c.T.fan c.pt 5 h 0 f &&
      (f.leaves 5).all (fun t => t.all (fun p => decide (p ∈ v)) && c.grid.good t)

theorem checked {c : Chart} (hc : c.Sound) {test : List ℕ → A → Bool}
    {h : ℕ} {s : Sheet ℕ ℕ A} {H : List ℕ}
    (hh : ∀ i, h.testBit (key i) = true → i ∈ H ∧ i < c.T.n)
    (hv : c.valid test h s = true) :
    s.valid (fun i p => dot (c.T.form i) (c.pt p)) c.flip test (fun _ => c.grid.good)
      5 H = true := by
  induction s generalizing h H with
  | cell v a f =>
    simp only [valid,Sheet.valid,Bool.and_eq_true] at hv ⊢
    exact ⟨⟨hv.1.1,fan_checked hc.1 hc.2.1 hh (by simp) hv.1.2⟩,hv.2⟩
  | cut i l r ih ih' =>
    simp only [valid,Sheet.valid,Bool.and_eq_true,decide_eq_true_eq] at hv ⊢
    refine ⟨ih ?_ hv.1.2,ih' ?_ hv.2⟩
    · intro j hj
      rw [Nat.testBit_or,Bool.or_eq_true,test_bit] at hj
      rcases hj with rfl | hj
      · exact ⟨by simp,hv.1.1.1⟩
      · exact ⟨List.mem_cons_of_mem _ (hh j hj).1,(hh j hj).2⟩
    · intro j hj
      rw [Nat.testBit_or,Bool.or_eq_true,test_bit] at hj
      rcases hj with hj | hj
      · subst j
        exact ⟨by simp,hv.1.1.2⟩
      · exact ⟨List.mem_cons_of_mem _ (hh j hj).1,(hh j hj).2⟩

def Win (c : Chart) (test : List ℕ → A → Bool) (fee : A → List ℕ → ℕ) (h : List ℕ)
    (n : ℕ) : Prop :=
  ∃ b : Sheet ℕ ℕ A, c.valid test (maskList h) b = true ∧ b.price fee 5 = n

theorem join {c : Chart} {test : List ℕ → A → Bool} {fee : A → List ℕ → ℕ}
    (i : ℕ) {h l r : List ℕ} {a b : ℕ}
    (hl : c.Win test fee l a) (hr : c.Win test fee r b)
    (he : l = i :: h ∧ r = c.flip i :: h ∧ i < c.T.n ∧ c.flip i < c.T.n) :
    c.Win test fee h (a+b) := by
  obtain ⟨rfl,rfl,hn⟩ := he
  obtain ⟨u,hu,rfl⟩ := hl
  obtain ⟨v,hv,rfl⟩ := hr
  refine ⟨.cut i u v,?_,rfl⟩
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hn,hu⟩,hv⟩

theorem ratio {c : Chart} (hc : c.Sound) {test : List ℕ → A → Bool}
    {fee : A → List ℕ → ℕ} {h : List ℕ} {n M : ℕ}
    {F : (Fin 5 → ℝ) → ℝ} {U : (Fin 5 → ℝ) → Prop}
    (hh : ∀ i ∈ h, i < c.T.n) (hw : c.Win test fee h n)
    (hp : ∀ v a t, test v a = true → (∀ p ∈ t, p ∈ v) → c.grid.good t = true →
      RatioBound (fun x => U x ∧ Fan.span c.grid.vertex t x) F M (fee a t)) :
    RatioBound (fun x => U x ∧ ∀ i ∈ h, 0 ≤ Expr.linear (c.T.form i) x) F M n := by
  obtain ⟨s,hs,rfl⟩ := hw
  have h1 := checked hc (H := h) (fun i hi =>
    ⟨(test_mask h i).mp hi,hh i ((test_mask h i).mp hi)⟩) hs
  have he (i p : ℕ) : Expr.linear (c.T.form i) (c.grid.vertex p) =
      (dot (c.T.form i) (c.pt p):ℝ)/c.grid.den p := Five.dot_eq _ _
  refine Sheet.cover (f := fun i => Expr.linear (c.T.form i)) ?_ ?_ ?_ ?_ hp h1
  · intro i p hi
    rw [he]
    exact div_pos (by exact_mod_cast hi) (by exact_mod_cast c.grid.hpos p)
  · intro i p hi
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi) (by positivity)
  · intro i p hi
    rw [he,hi]
    simp
  · intro i x
    rw [hc.2.2 i,Expr.linear_neg,LinearMap.neg_apply]

def money (c : Chart) (a : Form 5) := Expr.cost c.grid (fun f p => dot f (c.pt p)) a

theorem accepted_value {c : Chart} (hc : c.Sound) {b : Program} {e : Expr 5}
    (hb : b.agrees c.T e = true) (hM : b.weight ≤ 4096)
    {v : List ℕ} {a : Form 5} (ha : c.T.accept c.pt b v a = true)
    {z : Fin 5 → ℝ} (hz : Expr.Fresh z) {u : Fin 5 → ℕ}
    (hu : ∀ i, u i ∈ v) {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (he : z = ∑ i, w i • c.grid.vertex (u i)) :
    |e.eval z / 800| ≤ ∑ i, w i *
      (((dot a (c.pt (u i))).natAbs:ℝ)/(800*c.grid.den (u i))) := by
  have hr := accepted hc.1 hc.2.1 hb hM ha hz hu hw he
  rw [hr,he,map_sum,Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i _
  have he' : Expr.linear a (c.grid.vertex (u i)) =
      (dot a (c.pt (u i)):ℝ)/c.grid.den (u i) := Five.dot_eq _ _
  rw [map_smul,smul_eq_mul,he',abs_div,abs_mul,abs_of_nonneg (hw i),abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ c.grid.den (u i)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 800)]
  simp only [Nat.cast_natAbs,Int.cast_abs]
  exact le_of_eq (by ring)

theorem simple {c : Chart} (hc : c.Sound) {b : Program} {e : Expr 5}
    (hb : b.agrees c.T e = true) (hM : b.weight ≤ 4096)
    {h : List ℕ} {n : ℕ} (hh : ∀ i ∈ h, i < c.T.n)
    (hw : c.Win (c.T.accept c.pt b) c.money h n) :
    RatioBound (fun x => (Expr.Fresh x ∧ ∑ i, x i = 1) ∧
      ∀ i ∈ h, 0 ≤ Expr.linear (c.T.form i) x)
      (fun x => |e.eval x / 800| / ∏ j, x j) (scale^2) n := by
  refine ratio hc hh hw ?_
  intro v a t ha hm ht
  refine c.grid.ratio_bound ht (fun _ hz => hz.2) ?_
  intro z hz u hu w hw' he
  exact accepted_value hc hb hM ha hz.1 (fun i => hm _ (by rw [← hu]; exact List.mem_ofFn.mpr ⟨i,rfl⟩)) hw' he

end Chart
end AdjacentPair.Shares.Cone.Packed
