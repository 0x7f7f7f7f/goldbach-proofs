import Conjectures.SampleCompression.QuadraticBound.TransferLaw
import Conjectures.SampleCompression.QuadraticBound.Transcript

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.BinaryTrace

open Finset Real SampleCompression.Potential SampleCompression.Cross
open SampleCompression.Teaching.TraceEntropy SampleCompression.Permanent
open scoped Classical

variable {A T Z I W C U : Type} [Fintype A] [DecidableEq Z] [DecidableEq T] {z : A → Z}

section Methods

open SampleCompression.FirstWindow

variable {θ : ℝ}
variable [Fintype I] [LinearOrder I]

def lengthBound (B : Budget I) (θ : ℝ) := ⌊(B.a + log 2) / θ⌋₊

def answers (column : C → A → Bool) (l : ℕ) (L : List C) (a : A) : Fin l → Bool :=
  fun j => if h : j.val < L.length then column (L.get ⟨j.val,h⟩) a else false

omit [Fintype A] in
theorem answers_full (column : C → A → Bool) {l : ℕ} {L : List C} (hl : L.length ≤ l)
    {a a' : A} (e : answers column l L a = answers column l L a') :
    Transcript.table column L a = Transcript.table column L a' := by
  unfold Transcript.table
  refine List.ext_getElem (by simp) fun j h _ => ?_
  have hj : j < L.length := by simpa using h
  have eq := congrFun e ⟨j,lt_of_lt_of_le hj hl⟩
  simpa only [answers, dite_eq_left hj, List.get_eq_getElem, List.getElem_map] using eq

structure Early (B : Budget I) (p₀ : Law A) (ref : I → A → ℝ) (z : A → Z)
    (column : C → A → Bool) (θ : ℝ) (k : I) (x : Run I A T (List C)) : Prop where
  support : positive x.path.final
  parents : push x.path.final.prob z = push p₀.prob z
  reached : ∀ a, x.path.time a ≤ k
  live : ∀ a, x.path.why a = .live → x.path.time a = k
  fixed : ∀ a, x.path.final.prob a = (x.path.after (x.path.time a)).prob a
  initial : ∀ i a, i ≤ x.path.time a →
    (x.path.before i).prob a ≤ 2 * ref i a ∧ ref i a ≤ 2 * (x.path.before i).prob a
  saturation : ∀ a, x.path.why a = .saturated → B.b ≤ info x.path.final z x.leaf a
  exceptions : onSet x.path.final (exceptional x.path) ≤ B.e
  stop : B.a ≤ cond x.path.final z x.leaf
  cert : Transcript.Certificate x.path.final z column x.leaf x.table B.a B.b θ

variable {B : Budget I} {p₀ : Law A} {ref : I → A → ℝ} {column : C → A → Bool}
variable {k : I} {x : Run I A T (List C)}

theorem Early.length (h : Early B p₀ ref z column θ k x) (ht : 0 < θ) :
    x.table.length ≤ lengthBound B θ :=
  h.cert.length ht

theorem Early.stopped (h : Early B p₀ ref z column θ k x) (ht : 0 < θ)
    (hN : 2 * (lengthBound B θ : ℝ) ≤ B.N) :
    Stopped B p₀ ref z (answers column (lengthBound B θ)) k x :=
  ⟨h.support, h.parents, h.reached, h.live, h.fixed, h.initial, h.saturation,
    h.exceptions, by
      obtain ⟨D, hm, hc⟩ := h.cert.small
      have he : 2 * (x.table.length : ℝ) ≤ B.N :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.length ht)) (by norm_num)).trans hN
      exact ⟨D, hm, fun c => (hc c).trans (mul_le_mul_of_nonneg_right he (exp_pos _).le)⟩,
    h.stop, fun _ _ e => h.cert.decodes _ _ (Prod.ext (Prod.mk.inj e).1
      (answers_full column (h.length ht) (Prod.mk.inj e).2))⟩

end Methods

section Signal

open SampleCompression.Coupling SampleCompression.TransferTail SampleCompression.Signal

variable {E : Type} [Fintype W] [Fintype U] [Fintype I] [LinearOrder I]

def report (s : W → U) (mark : W → Option I) (x : W) := (s x, mark x)

def weight (p : Law W) (s : W → U) (mark : W → Option I) (u : U) (k : I) :=
  @push W (U × Option I) _ (fun a b => Classical.propDecidable (a = b))
    p.prob (report s mark) (u, some k)

def mean (p : Law W) (s : W → U) (mark : W → Option I) (run : W → Run I A T E)
    (u : U) (k : I) : Law A :=
  blend (given p (report s mark) (u, some k)) (fun x => (run x).path.final)

variable (p : Law W) (s : W → U) (mark : W → Option I) (run : W → Run I A T E)
variable (B : Budget I) (p₀ : Law A) (u : U) (k : I)

omit [DecidableEq T] in

theorem joint (x : W) :
    (observed p s).prob u * (fiber B p₀ (raw p s mark run u)).block k x =
      @cut W (U × Option I) (fun a b => Classical.propDecidable (a = b))
        p.prob (report s mark) (u,some k) x := by
  simp only [observed, Fiber.block, fiber, raw, mul_ite, given_weight, mul_zero]
  by_cases h : mark x = some k <;> simp [report, cut, h]
  exact given_weight p s u x

omit [DecidableEq T] in
theorem weight_eq :
    (observed p s).prob u * (fiber B p₀ (raw p s mark run u)).p k =
      weight p s mark u k := by
  rw [Fiber.p, mul_sum]
  exact sum_congr rfl fun x _ => joint p s mark run B p₀ u k x

private theorem law_ext {D G : Law W} (e : D.prob = G.prob) : D = G := by
  cases D
  cases G
  congr

omit [DecidableEq T] in
theorem posterior_eq (hu : 0 < (observed p s).prob u)
    (hk : 0 < (fiber B p₀ (raw p s mark run u)).p k) :
    meanLaw B p₀ (raw p s mark run u) k hk = mean p s mark run u k := by
  have hpos : 0 < weight p s mark u k :=
    (mul_pos hu hk).trans_eq (weight_eq p s mark run B p₀ u k)
  have e : (posteriorLaw B p₀ (raw p s mark run u) k hk).prob =
      (given p (report s mark) (u,some k)).prob := by
    funext x
    rw [given_positive p (report s mark) (u,some k) hpos]
    change (fiber B p₀ (raw p s mark run u)).block k x /
      (fiber B p₀ (raw p s mark run u)).p k = _ / weight p s mark u k
    rw [← joint p s mark run B p₀ u k x, ← weight_eq p s mark run B p₀ u k,
      mul_div_mul_left _ _ hu.ne']
  unfold meanLaw mean
  rw [law_ext e]
  rfl

def rejected (p : Law W) (s : W → U) (mark : W → Option I) (bad : U → I → Bool) :=
  avg p (fun x => if (mark x).any (bad (s x)) then 1 else 0)

omit [LinearOrder I] in
theorem rejected_eq (bad : U → I → Bool) :
    rejected p s mark bad =
      ∑ u, ∑ k, if bad u k then weight p s mark u k else 0 := by
  letI : DecidableEq (U × Option I) := fun a b => Classical.propDecidable (a = b)
  let f := fun e : U × Option I => if e.2.any (bad e.1) then (1:ℝ) else 0
  change (∑ x, p.prob x * f (report s mark x)) = _
  rw [← push_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_option]
  simp [f, weight, mul_ite]

omit [DecidableEq T] in
theorem rejected_mass (bad : U → I → Bool) :
    rejected p s mark bad =
      ∑ u, (observed p s).prob u * ∑ k, if bad u k then
        (fiber B p₀ (raw p s mark run u)).p k else 0 := by
  rw [rejected_eq]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_ite, weight_eq, mul_zero]

end Signal

section Columns

open SampleCompression.TransferTail SampleCompression.TransferLaw
open SampleCompression.Coupling

variable [Fintype W] [Fintype U] [Fintype I] [LinearOrder I] [Fintype T] [Fintype Z]
variable {p : Law W} {s : W → U} {mark : W → Option I} {run : W → Run I A T (List C)}
variable {B : Budget I} {p₀ : Law A} {column : C → A → Bool} {θ r R Vw Vs Vf : ℝ}

theorem permanent_columns (ref : U → I → A → ℝ) (hp : positive p₀)
    (ht : 0 < θ) (hN : 2 * (lengthBound B θ : ℝ) ≤ B.N)
    (hη : 0 < B.η) (hd : 0 < B.δ) (hr : 0 < r) (hr' : r ≤ 1/2) (hR : 0 < R)
    (hw : 0 ≤ Vw) (hm : 0 < log 2 - 2*Vw) (hs : 0 ≤ Vs) (hf : 0 ≤ Vf)
    (stops : ∀ x, 0 < p.prob x → ∀ k, mark x = some k →
      Early B p₀ (ref (s x)) z column θ k (run x))
    (window : ∀ j, Window p (fun x => (run x).path) j r Vw)
    (segment : Segment p (fun x => (run x).path) p₀ r Vs)
    (suffix : ∀ j, Suffix p s (fun x => (run x).path) j R Vf) :
    ∃ (reject : U → I → Bool) (choose : U → I → List C),
      rejected p s mark reject ≤ allowance B r R Vw Vs Vf ∧
      (∀ u k, (choose u k).length ≤ lengthBound B θ) ∧
      ∀ u k, 0 < weight p s mark u k → reject u k = false →
        (∃ x, 0 < p.prob x ∧ s x = u ∧ mark x = some k ∧ (run x).table = choose u k) ∧
        B.a / 68 ≤ cond (mean p s mark run u k) z
          (answers column (lengthBound B θ) (choose u k)) := by
  obtain ⟨bad, massBad, select⟩ := transfer ref hp hη hd hr hr' hR hw hm hs hf
    (fun x hx k hk => (stops x hx k hk).stopped ht hN) window segment suffix
  have exist (u : U) (k : I) : ∃ L : List C, L.length ≤ lengthBound B θ ∧
      (0 < weight p s mark u k → bad u k = false →
        (∃ x, 0 < p.prob x ∧ s x = u ∧ mark x = some k ∧ (run x).table = L) ∧
        B.a / 68 ≤ cond (mean p s mark run u k) z (answers column (lengthBound B θ) L)) := by
    by_cases h : 0 < weight p s mark u k ∧ bad u k = false
    · let D := fiber B p₀ (raw p s mark run u)
      have hpos : 0 < (observed p s).prob u * D.p k :=
        h.1.trans_eq (weight_eq p s mark run B p₀ u k).symm
      have hu := pos_of_mul_pos_left hpos (D.p_nonneg k)
      have hk := pos_of_mul_pos_right hpos hu.le
      obtain ⟨x, hx, hxk, gain⟩ := select u hu k h.2 hk
      obtain ⟨px, sx⟩ := raw_support hu hx
      refine ⟨(run x).table, (stops x px k hxk).length ht, fun _ _ =>
        ⟨⟨x, px, sx, hxk, rfl⟩, ?_⟩⟩
      rw [← posterior_eq p s mark run B p₀ u k hu hk]
      exact gain
    · exact ⟨[], Nat.zero_le _, fun hk hb => (h ⟨hk, hb⟩).elim⟩
  let choose := fun u k => Classical.choose (exist u k)
  refine ⟨bad, choose, ?_, fun u k => (Classical.choose_spec (exist u k)).1,
    fun u k => (Classical.choose_spec (exist u k)).2⟩
  rw [rejected_mass p s mark run B p₀]
  exact massBad

end Columns

end SampleCompression.BinaryTrace
end
