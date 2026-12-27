import Conjectures.SampleCompression.QuadraticBound.LocalConstruct

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree
open Finset Real Finish Potential Prefix Compactness Reduction Teaching RecordCount
open Return (Rows source signed old)
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {sample : Sample X}
    {q : Law ↥H} {Z : Type} [Fintype Z] [DecidableEq Z] {N d n m : ℕ}
    {z : Rows q → Z} {Y : Rows q → Mask N} {C t R : ℝ}

private theorem blend_const {W A U : Type} [Fintype W] [Fintype A]
    (p : Law W) (s : W → U) (a : Law A) (u : U) :
    PublicReset.posterior p s (fun _ => a) u = a := by
  have he : (PublicReset.posterior p s (fun _ => a) u).prob = a.prob := by
    funext i
    change (∑ j, (Coupling.given p s u).prob j * a.prob i) = a.prob i
    rw [← sum_mul,Law.total,one_mul]
  exact (show ∀ a b : Law A, a.prob = b.prob → a = b from by
    rintro ⟨p,_,_⟩ ⟨q,_,_⟩ h; cases h; rfl) _ _ he

def Chart.padding {p : Chart sample q z d n m N C} (x : p.S)
    (hx : p.ok x → p.rem x = 0) : p.Draw Y t x where
  Ω := Unit
  law := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  send _ := none
  Q _ := p.Q x
  next _ := x
  add _ := 0
  positive _ := p.full x
  same _ := rfl
  mean a _ := (blend_const _ _ _ a).symm
  more _ _ := Subset.rfl
  charge _ _ := by simp
  moment := by
    constructor
    · exact fun _ => zero_le_one
    · simp
    · intro j; simp [Chart.test]
  drift := by simp [Chart.price,used]
  failure := by simp [Chart.fails]
  check a ha := by
    cases a with
    | none =>
      simp only [sub_self]
      exact Slot.idle
    | some a => simp [push,mass,cut] at ha
  stop _ := hx
  done _ _ hr _ := hr
  absorb _ _ h := h
  visits _ := Visits.leaf fun _ _ _ => ⟨rfl,rfl⟩

structure LiveState (sample : Sample X) (q : Law ↥H) (z : Rows q → Z)
    (d n m N : ℕ) (C : ℝ) where
  Q : Law (Rows q)
  E : Finset ↥sample
  rate : Fin N → ℝ
  rem : ℕ
  ok : Prop
  last : Bool
  last_done : last = true → ok → rem = 0
  remaining : rem ≤ 2*N*d^40
  grid : SurvivorSet.Grid d (Return.survivors N m n) rate
  full : ∀ i, 0 < Q.prob i
  preserved : push Q.prob z = push (source q).prob z
  trace : TraceEntropy.cond Q z (old q E) ≤ C*d*logD d
  credit : (E.card:ℝ)*(d*logD d) ≤ 2*C*m*TraceEntropy.cond Q z (old q E)

namespace LiveState
variable (sample q z)
variable (sc : Scale C d (logD d) t R m N) (hm : m ≤ n)
    (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R)

omit [Fintype Z] in
private theorem empty_reading : TraceEntropy.cond (source q) z (old q (∅ : Finset ↥sample)) = 0 := by
  apply sub_eq_zero.mpr
  apply TraceEntropy.obs_eq
  · intro i j h
    exact (Prod.mk.inj h).1
  · intro i j h
    exact Prod.ext h ((Return.old_iff (∅ : Finset ↥sample) i j).mpr (by simp))

def initial : LiveState sample q z d n m N C where
  Q := source q
  E := ∅
  rate := SurvivorSet.start N (Return.survivors N m n)
  rem := 2*N*d^40
  ok := True
  last := false
  last_done h := Bool.false_ne_true h |>.elim
  remaining := le_rfl
  grid := by
    have h := lt_of_lt_of_le (Nat.cast_pos.mp sc.mp) hm
    exact SurvivorSet.grid_start sc hn
      (SurvivorSet.rounded_positive (Nat.cast_pos.mp sc.np) (Nat.cast_pos.mp sc.mp) h)
      (SurvivorSet.rounded_upper hm h) (SurvivorSet.rounded_share h)
  full := Return.source_pos
  preserved := rfl
  trace := by
    rw [empty_reading]
    exact mul_nonneg (mul_nonneg sc.cp.le sc.dp.le) sc.lp.le
  credit := by rw [empty_reading]; simp

def chart : Chart sample q z d n m N C where
  S := LiveState sample q z d n m N C
  root := initial sample q z sc hm hn
  Q := Q
  E := E
  rate := rate
  ok := ok
  rem := rem
  last x := if x.last then 1 else 0
  start := trivial
  clock := rfl
  first := rfl
  empty := rfl
  initial := rfl
  full := full
  valid x := x.grid.positive (by linarith only [sc.t6,sc.td])
  final_slot x := by simp [initial]; split <;> norm_num
  trace := trace
  credit := credit

end LiveState

open RootEdges Teaching.Prediction
def SingleTrial : Prop :=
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
      ∀ sc : Finish.Scale C d (logD d) t R m ((1100*M : ℕ):ℝ),
      ∀ (q : Law ↥H) (Z : Type) [Fintype Z] [DecidableEq Z] (z : Rows q → Z)
        (Y : Rows q → Mask (1100*M)), VC Y (8800*d) →
        (∀ i, width (Y i) ≤ 8800*d) →
        TraceEntropy.cond (source q) z Y ≤ d*R →
        ∀ (hm : m ≤ n) (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R),
        let p := LiveState.chart S q z sc hm hn
        ∀ x : p.S, p.ok x → 0 < p.rem x → Nonempty (p.Draw Y t x)

theorem local_of_single (h : SingleTrial) : LocalWalk := by
  intro K hk
  obtain ⟨C,d₀,hC,hKC,step⟩ := h K hk
  refine ⟨C,d₀,hC,hKC,?_⟩
  intro X _ H _ d large hd ne hv S hr hs R hl hu n bound m t M long hm hM fit near sc
    q Z _ _ z Y vc sparse info
  have cap : (n:ℝ) ≤ C*(d:ℝ)^2*R := bound.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC (sq_nonneg _)) sc.rp.le)
  let p := LiveState.chart S q z sc long.le cap
  have run (x : p.S) : Nonempty (p.Draw Y t x) := by
    by_cases hx : p.ok x → p.rem x = 0
    · exact ⟨Chart.padding x hx⟩
    push Not at hx
    exact step X H d large hd ne hv S hr hs R hl hu n bound long hm hM fit near sc
      q Z z Y vc sparse info long.le cap x hx.1 (Nat.pos_of_ne_zero hx.2)
  exact ⟨Chart.evaluated (p := p) (fun x => Classical.choice (run x)) sc.dp sc.np⟩

theorem with_single_trial (h : SingleTrial) : Pinned.quadratic6541 :=
  with_kernel (local_of_single h)

example : True := by
  fail_if_success have : Pinned.quadratic6541 := @with_single_trial
  trivial

end SampleCompression.PublicTree
end
