import Conjectures.SampleCompression.QuadraticBound.ReturnBounds

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Return
open Finset Real Potential Prefix Reduction Teaching Teaching.TraceEntropy
open Teaching.Prediction RootEdges Compactness
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {Z : Type} [Fintype Z] [DecidableEq Z] {d N m n : ℕ}
    {C t R : ℝ} {z : Rows q → Z} {Y : Rows q → Mask N}

theorem start_rate {s : ℝ} (hs : 0 < s) (hs' : s ≤ N) (i : Fin N) :
    0 < SurvivorSet.start N s i ∧ SurvivorSet.start N s i < 1 := by
  have hn := hs.trans_le hs'
  have e : s / (10000 * N) < 1 :=
    (div_lt_one (by positivity : 0 < 10000 * (N:ℝ))).mpr (by linarith only [hs',hn])
  unfold SurvivorSet.start
  exact ⟨by positivity,pow_lt_one₀ (by positivity) e (by decide)⟩

abbrev Letters (d N : ℕ) (t : ℝ) :=
  Finish.Skeleton d N (Finish.windows t (Finish.tick d N))

structure Steps (S : Sample X) (q : Law ↥H) (z : Rows q → Z) (Y : Rows q → Mask N)
    (d n m : ℕ) (C t : ℝ) where
  I : Type
  [fi : Fintype I]
  s : Finish.Steps I (Finish.Common d N) (Letters d N t) (↥S × Bool) d C (logD d) t m N
  Q : I → Law (Rows q)
  out : I → Fin N → ℝ
  stream : SurvivorSet.Generated d (fun i => ∀ j, s.failed i j = false) out (2*N*d^40)
    (SurvivorSet.start N (survivors N m n)) ⟨s.p,s.nonneg,s.total⟩
  first : ∀ i ok, GlobalPotential.value (source q) (source q)
    (GibbsBudget.product (SurvivorSet.start N (survivors N m n)) ok) z
    (old q (∅ : Finset ↥S)) Y ≤ s.potential i 0
  last : ∀ i, ((∃ j, s.failed i j = true) ∧ s.potential i (d^3) ≤ 0) ∨
    (∃ (E : Finset ↥S) (ok : ∀ j, 0 < out i j ∧ out i j < 1),
      E.card ≤ ∑ j, (s.path i).added j ∧
      push (Q i).prob z = push (source q).prob z ∧
      (∀ h, 0 < (Q i).prob h) ∧
      s.potential i (d^3) ≤ GlobalPotential.value (Q i) (source q)
        (GibbsBudget.product (out i) ok) z (old q E) Y)
  signed_end : s.score (d^3) = fun i => signed (Q i)

private def with_scores {I A B J : Type} [Fintype I] [Fintype A] [Fintype B]
    {L m₀ N₀ n₀ b H₀ : ℝ} {D D' : I → J → ℝ}
    (e : Finish.Experiment I A B J d C L t R m₀ N₀ n₀ b H₀ D) (eq : D = D') :
    Finish.Experiment I A B J d C L t R m₀ N₀ n₀ b H₀ D' :=
  { e with mgf := by rw [← eq]; exact e.mgf }

def Steps.histories (w : Steps S q z Y d n m C t)
    (sc : Finish.Scale C d (logD d) t R m N)
    (hm : m ≤ n) (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R) (hN : t^1003 ≤ (N:ℝ))
    (hc : 352000000 ≤ C) (hv : Menu.VCAtMost H d)
    (sparse : ∀ i, width (Y i) ≤ 8800*d)
    (info : TraceEntropy.cond (source q) z Y ≤ d*R) :
    Histories S q z Y d n m C R t := by
  letI := w.fi
  have hd := sc.dp
  have hc' := sc.cp
  have hl := sc.lp
  have hn' : 0 < n := lt_of_lt_of_le (Nat.cast_pos.mp sc.mp) hm
  have pos := SurvivorSet.rounded_positive (Nat.cast_pos.mp sc.np) (Nat.cast_pos.mp sc.mp) hn'
  have share := SurvivorSet.rounded_share (m := m) (N := N) hn'
  have fit := SurvivorSet.rounded_upper (N := N) hm hn'
  have first (i : w.I) : TraceEntropy.cond (source q) z Y -
      C*d*log (exp 1 * (N / (survivors N m n : ℝ))) ≤ w.s.potential i 0 :=
    (start_price pos fit hc source_pos z (old q (∅ : Finset ↥S))
      (vc_sparse Y sparse) (start_rate pos fit)).trans (w.first i _)
  have upper (i : w.I) : w.s.potential i (d^3) ≤ C*d*logD d := by
    rcases w.last i with ⟨_,h⟩ | ⟨E, ok, cost, _, full, last⟩
    · exact h.trans (by positivity)
    have bound := (Nat.cast_le.mpr cost).trans (sc.permanent (w.s.path i))
    exact last.trans ((read_end _ full z Y E ok d).trans
      (end_entropy sc hm hn (by linarith only [hc]) hv _ z Y sparse E bound _))
  have ent : 0 ≤ TraceEntropy.cond (source q) z Y ∧
      TraceEntropy.cond (source q) z Y ≤ C*d*logD d := by
    constructor
    · rw [← info_sum]
      exact sum_nonneg fun i _ => mul_nonneg ((source q).nonneg i) (info_nonneg _ _ _ _)
    · linarith only [info,mul_le_mul_of_nonneg_left sc.high hd.le]
  have tail := w.stream.finish_bound w.s.failed sc hn hN pos share
  let e := Finish.assemble sc w.s (fun i => width (SurvivorSet.keep d (w.out i)))
    tail first upper ent hn pos share
  refine ⟨w.I, Finish.Common d N, Letters d N t, w.Q, with_scores e w.signed_end, ?_⟩
  intro i _ valid
  rcases w.last i with ⟨⟨j,bad⟩,_⟩ | ⟨E,ok,cost,same,full,last⟩
  · have he : w.s.failed i j = false := valid.1 j
    simp [he] at bad
  · exact ⟨E, SurvivorSet.keep d (w.out i), same, cost, le_rfl,
      last.trans (read_end _ full z Y E ok d)⟩

def SegmentedWalk : Prop :=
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
        Nonempty (Steps S q z Y d n m C t)

theorem recorded_of_steps (run : SegmentedWalk) : RecordedWalk := by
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
  exact ⟨st.histories scale long.le cap hN hC hv sparse info⟩

theorem from_steps (run : SegmentedWalk) : Conditional.ShorteningEstimate :=
  from_histories (recorded_of_steps run)

end SampleCompression.Return
end
