import Mathlib

import Conjectures.TriangleLogSaving.Bv01

/-!
# The exact dimension of the exceptional frequencies

For the upper bound we keep the simultaneous approximants produced by
itskashira's published BV01 window argument. Their numerators satisfy
a quadratic irrational spacing law. This indexes all relevant rational
centres by a single integer comparable with the denominator.

The converse will use a supply of resonant centres and a direct
construction of a surjective Hölder map onto an interval.
-/

noncomputable section
namespace ExceptionalPeaks

open Finset MeasureTheory Filter Metric
open scoped Topology NNReal ENNReal

def amplitude (M : ℕ) (w : ℝ) :=
  ‖∑ j ∈ range M, Complex.exp (Complex.I * (w*BvUpper.obs (j+1) : ℝ))‖

def Hits (w : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, ∃ M : ℕ, L ≤ M ∧
    δ ≤ (M:ℝ)^(1/4:ℝ)*(amplitude M w/M)

lemma fourth (M : ℕ) : ((M:ℝ)^(1/4:ℝ))^4 = M := by
  rw [one_div, show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num]
  exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)

/-- Data from a large rectangular window. The length N need not be
comparable to M. Retaining N in both errors is important. -/
structure Window (w M N D q : ℝ) (p m : ℤ) : Prop where
  n1 : 1 ≤ N
  nM : N ≤ M
  d1 : 10000 ≤ D
  q1 : 1 ≤ q
  qD : q*D ≤ 4*N
  phase : |2*(Real.sqrt 2*w)*q - p| * N * D ≤ 1
  sync : |Real.sqrt 2*w*q^2 + (w + 2*Real.sqrt 2*w)*q - m| * N * D ≤ 100000*M

lemma gain {M : ℕ} {w δ B : ℝ} (hm : 0 < M)
    (hd : 0 < δ) (hh : δ ≤ (M:ℝ)^(1/4:ℝ)*(amplitude M w/M))
    (h : amplitude M w ≤ B*Real.sqrt M) :
    δ^4 * M ≤ B^4 := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hw := hh.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h hm'.le) (by positivity))
  have hv := pow_le_pow_left₀ hd.le hw 4
  rw [mul_pow, fourth, div_pow, mul_pow, show Real.sqrt M ^ 4 = (M:ℝ)^2 by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt hm'.le]] at hv
  field_simp at hv
  exact hv

section Inverse
open BvUpper (quad rect)

lemma root_two : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  constructor <;> norm_num [Real.le_sqrt,Real.sqrt_le_iff]

lemma large_window {M : ℕ} {w δ : ℝ} (hm : 0 < M) (hw : 1/4 ≤ w) (hd : 0 < δ)
    (hbig : (10^15:ℝ)^4 < δ^4 * M)
    (hh : δ ≤ (M:ℝ)^(1/4:ℝ)*(amplitude M w/M)) :
    ∃ (N D : ℝ) (q : ℕ) (p m : ℤ), Window w M N D q p m ∧
      δ^4 * M ≤ 10^16 * D^2 := by
  let a := Real.sqrt 2 * w
  let b := w + 2*Real.sqrt 2*w
  have ha : 1/4 ≤ a := by unfold a; nlinarith [root_two.1]
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have hshort (i n : ℕ) (hn : a * (n:ℝ) ≤ 1/16) :
      ‖BvMax.seg (quad a b) i n‖ ≤ 10000000000 / Real.sqrt a := by
    have he : n = 0 := by
      by_contra! h
      have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      nlinarith
    subst n
    simp only [BvMax.seg,range_zero,sum_empty,norm_zero]
    positivity
  obtain ⟨B,hB,hbound,hsplit⟩ := BvMax.window (quad a b) M a 10000000000
    (by nlinarith) (by linarith) le_rfl (fun j => BvUpper.e_norm _) hshort
  have he : amplitude M w = ‖∑ j ∈ range M, quad a b j‖ := by
    simpa [a,b,amplitude] using BvUpper.shifted 1 1 M w
  have hg := gain hm hd hh (B:=B) (by rw [he]; simpa [BvMax.seg] using hbound)
  have hhB : 10^15 < B := by
    by_contra! h
    exact (hbig.trans_le hg).not_ge (pow_le_pow_left₀ hB h _)
  obtain ⟨i,N,H,A,hi,heq,hh',hn,_,hseg,hrect⟩ :=
    hsplit.resolve_left (by linarith)
  have hN : 0 < N := by omega
  obtain ⟨s,hsub,hsmall,hmass⟩ := BvMass.bound a N hN
  have hnorm : ‖rect a b i H A‖^2 ≤ 192 * (N:ℝ)^3 * (4 * (s.card:ℝ)) :=
    (BvUpper.rect_bound a b i H A N (by omega) hN).trans
      (mul_le_mul_of_nonneg_left hmass (by positivity))
  have hsq := BvUpper.compare_rectangle B H N hN hB hn _ _ (by positivity) hrect hnorm
  have hD : 10000 ≤ (s.card:ℝ) := by nlinarith only [hsq,hhB]
  have hq4 : 4 ≤ s.card := by exact_mod_cast (show (4:ℝ) ≤ s.card by linarith)
  obtain ⟨q,p,hq,hQ,hP⟩ := BvBucket.close a N hN s hsub hq4 hsmall
  have hnp : (0:ℝ) < N := by exact_mod_cast hN
  have hbp : 0 < B := by linarith
  obtain ⟨m,hT⟩ := BvSync.bound a b (B * Real.sqrt N) (s.card:ℝ) M i N H A q p
    (by positivity) hD hi heq hh' hn hq hQ hP hseg hrect
  refine ⟨N,s.card,q,p,m,⟨by exact_mod_cast hN, by exact_mod_cast (show N ≤ M by omega),
    hD, by exact_mod_cast hq, hQ, hP, hT⟩,hg.trans ?_⟩
  linarith only [pow_le_pow_left₀ (sq_nonneg _) hsq 2]

lemma approx_linear {w M N D q : ℝ} {p m : ℤ} (h : Window w M N D q p m) :
    |(p:ℝ) / Real.sqrt 2 - (2*m-(q+2)*p)| * N * D ≤ 300000 * M := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hn : 0 < N := by linarith [h.n1]
  have hd : 0 < D := by linarith [h.d1]
  have hq : q ≤ N := by nlinarith [h.q1,h.qD,h.d1]
  have hv : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have hv' : 1 / Real.sqrt 2 ≤ 1 := (div_le_one hr).mpr root_two.1
  let E := 2*(Real.sqrt 2*w)*q-p
  let F := Real.sqrt 2*w*q^2+(w+2*Real.sqrt 2*w)*q-m
  have he : (p:ℝ)/Real.sqrt 2 - (2*m-(q+2)*p) =
      2*F - (q+2+1/Real.sqrt 2)*E := by
    unfold F E
    field_simp
    ring
  rw [he]
  have hp : |E| * N * D ≤ 1 := h.phase
  have ht : |F| * N * D ≤ 100000*M := h.sync
  have hm : 0 ≤ q+2+1/Real.sqrt 2 := by linarith [h.q1]
  have hk : q+2+1/Real.sqrt 2 ≤ 4*M := by linarith [h.n1,h.nM]
  have h0 := abs_sub (2*F) ((q+2+1/Real.sqrt 2)*E)
  rw [abs_mul,abs_mul,abs_of_nonneg hm,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h0
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 hn.le) hd.le,
    mul_le_mul_of_nonneg_left hp hm, ht,hk,h.nM,h.n1]

/-- Isolate the denominator and the numerator information. -/
lemma window_sizes {w M N D q : ℝ} {p m : ℤ} (h : Window w M N D q p m)
    (hw : 1/4 ≤ w) (hu : w ≤ 1/2) :
    q ≤ 4*(p:ℝ) ∧ (p:ℝ) ≤ 3*q ∧
    |w-p/(2*Real.sqrt 2*q)| * q*N*D ≤ 1 := by
  have hq := h.q1
  have hn := h.n1
  have hd := h.d1
  have hq0 : 0 < q := by linarith
  have hn0 : 0 < N := by linarith
  have ha : 1/4 ≤ Real.sqrt 2*w := by nlinarith [root_two.1]
  have hb : Real.sqrt 2*w ≤ 1 := by nlinarith [root_two.2]
  let v := 2*(Real.sqrt 2*w)*q-(p:ℝ)
  have h0 : |v| * N*D ≤ 1 := h.phase
  have h1 : |v| ≤ 1/4 := by
    have h2 := le_mul_of_one_le_right (abs_nonneg v) hn
    nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg (abs_nonneg v) hn0.le)]
  obtain ⟨hl,hr⟩ := abs_le.mp h1
  unfold v at hl hr
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have eq : |w-p/(2*Real.sqrt 2*q)| * q * (2*Real.sqrt 2) = |v| := by
    have hmul : (w-p/(2*Real.sqrt 2*q))*q*(2*Real.sqrt 2) = v := by
      unfold v
      field_simp
    rw [← hmul, abs_mul, abs_mul, abs_of_pos hq0,
      abs_of_pos (by positivity : (0:ℝ) < 2*Real.sqrt 2)]
  have h2 := le_mul_of_one_le_right
    (show 0 ≤ |w-p/(2*Real.sqrt 2*q)| * q by positivity)
    (show (1:ℝ) ≤ 2*Real.sqrt 2 by linarith [root_two.1])
  rw [eq] at h2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hn0.le)
    (show 0 ≤ D by linarith)).trans h0

def Candidate (A p q : ℕ) : Prop :=
  0 < p ∧ 0 < q ∧ q ≤ 4*p ∧ p ≤ 3*q ∧
  ∃ u : ℤ, |(p:ℝ)/Real.sqrt 2-u| * p ≤ 3600000*A

def centre (p q : ℕ) : ℝ := p/(2*Real.sqrt 2*q)

lemma extract {w M N D : ℝ} {q A : ℕ} {p m : ℤ} (h : Window w M N D q p m)
    (hw : 1/4 ≤ w) (hu : w ≤ 1/2) (ha : M ≤ A * D^2) :
    Candidate A p.toNat q ∧ |w-centre p.toNat q| * D ≤ 1 ∧
    |w-centre p.toNat q| * q^4 ≤ 64 * (A:ℝ)^2 := by
  obtain ⟨hp,hp',herr⟩ := window_sizes h hw hu
  have hn := h.n1
  have hnm := h.nM
  have hq := h.q1
  have hd := h.d1
  have hqd := h.qD
  have hn0 : 0 < N := by linarith
  have hd0 : 0 < D := by linarith
  have hpp : 0 < (p:ℝ) := by linarith
  have hpz : 0 < p := by exact_mod_cast hpp
  have he : (↑p.toNat:ℝ) = p := by exact_mod_cast Int.toNat_of_nonneg hpz.le
  refine ⟨⟨by omega, by exact_mod_cast hq, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast (show (q:ℝ) ≤ 4*p.toNat by rwa [he])
  · exact_mod_cast (show (p.toNat:ℝ) ≤ 3*q by rwa [he])
  · refine ⟨2*m-((q:ℤ)+2)*p,?_⟩
    push_cast
    rw [he]
    have hg := approx_linear h
    have hu' : (p:ℝ)*D ≤ 12*N := by linarith [mul_le_mul_of_nonneg_right hp' hd0.le]
    apply le_of_mul_le_mul_right _ (show 0 < N*D^2 by positivity)
    calc
      _ = (|(p:ℝ)/Real.sqrt 2 - (2*m-(q+2)*p)| * N*D) * ((p:ℝ)*D) := by ring
      _ ≤ (300000*((A:ℝ)*D^2))*(12*N) := by
        exact mul_le_mul (hg.trans (by gcongr)) hu' (by positivity) (by positivity)
      _ = _ := by ring
  · unfold centre
    rw [he]
    have e1 := le_mul_of_one_le_right (abs_nonneg (w-p/(2*Real.sqrt 2*q))) hq
    have e2 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (w-p/(2*Real.sqrt 2*q)))
      (Nat.cast_nonneg (α:=ℝ) q)) hn
    exact (mul_le_mul_of_nonneg_right (e1.trans e2) hd0.le).trans herr
  · unfold centre
    rw [he]
    have e1 : (q:ℝ) ≤ 4*A*D := by
      apply le_of_mul_le_mul_right _ hd0
      linarith
    have e2 : (q:ℝ)^3 ≤ 64*(A:ℝ)^2*N*D := by
      apply le_of_mul_le_mul_right _ hd0
      calc
        _ = (q:ℝ)^2 * (q*D) := by ring
        _ ≤ (4*A*D)^2 * (4*N) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) e1 _) hqd (by positivity)
            (by positivity)
        _ = _ := by ring
    apply le_of_mul_le_mul_right _ (show 0 < N*D by positivity)
    calc
      _ = (|w-p/(2*Real.sqrt 2*q)| * q*N*D) * (q:ℝ)^3 := by ring
      _ ≤ 1 * (64*(A:ℝ)^2*N*D) := mul_le_mul herr e2 (by positivity) zero_le_one
      _ = _ := by ring

lemma spacing (n v : ℤ) (hn : 1 ≤ (n:ℝ)) :
    1 ≤ 6 * (n:ℝ) * |(n:ℝ)/Real.sqrt 2 - v| := by
  let x := (n:ℝ)/Real.sqrt 2
  have hx : 0 < x := div_pos (by linarith) (by positivity)
  have hu : x ≤ n := div_le_self (by linarith) root_two.1
  have hnz (m : ℤ) : x ≠ (m:ℝ) := by
    intro e
    have hm : 0 < (m:ℝ) := e ▸ hx
    have eq := (div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)).mp e
    exact irrational_sqrt_two.ne_rational n m
      ((eq_div_iff hm.ne').mpr (by linarith))
  have hv : n^2-2*v^2 ≠ 0 := by
    intro e
    have e' : (n:ℝ)^2 - 2*(v:ℝ)^2 = 0 := by exact_mod_cast e
    have e'' : x^2 = (v:ℝ)^2 := by
      unfold x
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e'' with h|h
    · exact hnz _ h
    · exact hnz (-v) (by rw [Int.cast_neg]; exact h)
  have hv' : 1 ≤ |(n:ℝ)^2 - 2*(v:ℝ)^2| := by exact_mod_cast Int.one_le_abs hv
  by_cases h : 1 ≤ |x-(v:ℝ)|
  · change 1 ≤ 6 * (n:ℝ) * |x-v|
    nlinarith
  have e : (n:ℝ)^2 - 2*(v:ℝ)^2 = 2*(x-(v:ℝ))*(x+v) := by
    have h1 : x^2 = (n:ℝ)^2 / 2 := by unfold x; rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hb : |x+(v:ℝ)| ≤ 3*(n:ℝ) := by
    obtain ⟨h1,h2⟩ := abs_le.mp (le_of_not_ge h)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [e, abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hv'
  change 1 ≤ 6*(n:ℝ)*|x-v|
  linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg (x-(v:ℝ)))]

def stride (A : ℕ) := 200000000*A + 1

lemma spaced {A p q r s : ℕ} (hp : Candidate A p q)
    (hr : Candidate A r s) (h : p < r) :
    stride A * p + q < stride A * r + s := by
  obtain ⟨hp0,_,hq,_,u,hu⟩ := hp
  obtain ⟨_,_,_,_,v,hv⟩ := hr
  have h1 : (1:ℝ) ≤ (r:ℝ)-p := by
    have : (p:ℝ)+1 ≤ r := by exact_mod_cast h
    linarith
  have hx := spacing ((r:ℤ)-p) (v-u) (by push_cast; exact h1)
  push_cast at hx
  have hv' := (mul_le_mul_of_nonneg_left (show (p:ℝ) ≤ r by exact_mod_cast h.le)
    (abs_nonneg ((r:ℝ)/Real.sqrt 2-v))).trans hv
  have h2 : |((r:ℝ)-p)/Real.sqrt 2 - (v-u)| * p ≤ 7200000*A := by
    rw [show ((r:ℝ)-p)/Real.sqrt 2 - (v-u) =
      ((r:ℝ)/Real.sqrt 2-v)-((p:ℝ)/Real.sqrt 2-u) by ring]
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (Nat.cast_nonneg _)).trans
    linarith
  have h3 : (p:ℝ) ≤ 43200000*A*((r:ℝ)-p) := by
    linarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) p),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ (r:ℝ)-p by linarith)]
  have h4 : (stride A:ℝ)*p + q < (stride A:ℝ)*r + s := by
    unfold stride
    push_cast
    linarith [show (q:ℝ) ≤ 4*p by exact_mod_cast hq,
      Nat.cast_nonneg (α:=ℝ) p, Nat.cast_nonneg (α:=ℝ) s]
  exact_mod_cast h4

lemma pack_injective {A p q r s : ℕ} (hp : Candidate A p q) (hr : Candidate A r s)
    (h : stride A * p + q = stride A * r + s) : p = r ∧ q = s := by
  rcases lt_trichotomy p r with hl|he|hg
  · exact (ne_of_lt (spaced hp hr hl) h).elim
  · subst r
    exact ⟨rfl,Nat.add_left_cancel h⟩
  · exact (ne_of_lt (spaced hr hp hg) h.symm).elim

lemma enumeration (A : ℕ) :
    ∃ z : ℕ → ℝ, ∀ p q, Candidate A p q → z (stride A*p+q) = centre p q := by
  have aux (i : ℕ) : ∃ y : ℝ, ∀ p q, Candidate A p q → stride A*p+q = i → y = centre p q := by
    by_cases h : ∃ p q, Candidate A p q ∧ stride A*p+q = i
    · obtain ⟨r,s,hr,hi⟩ := h
      refine ⟨centre r s, ?_⟩
      intro p q hp he
      obtain ⟨rfl,rfl⟩ := pack_injective hp hr (he.trans hi.symm)
      rfl
    · exact ⟨0, fun p q hp hi => (h ⟨p,q,hp,hi⟩).elim⟩
  choose z hz using aux
  exact ⟨z, fun p q hp => hz _ _ _ hp rfl⟩

def Cluster (z : ℕ → ℝ) (C : ℝ) :=
  {w : ℝ | ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, |w-z n| ≤ ε ∧ |w-z n| ≤ C/(n:ℝ)^4}

def budget (A : ℕ) := 64*(A:ℝ)^2 * (3*(stride A:ℝ)+1)^4

lemma recover {A : ℕ} {z : ℕ → ℝ}
    (hz : ∀ p q, Candidate A p q → z (stride A*p+q) = centre p q)
    {w M N D ε : ℝ} {q : ℕ} {p m : ℤ} (h : Window w M N D q p m)
    (hw : 1/4 ≤ w) (hu : w ≤ 1/2) (ha : M ≤ A * D^2) (he : 1 ≤ ε*D) :
    ∃ n : ℕ, |w-z n| ≤ ε ∧ |w-z n| ≤ budget A/(n:ℝ)^4 := by
  obtain ⟨hp,h1,h2⟩ := extract h hw hu ha
  have hq := hp.2.1
  let n := stride A * p.toNat + q
  have hn : 0 < n := Nat.add_pos_right _ hq
  have hn' : (n:ℝ) ≤ (3*(stride A:ℝ)+1)*q := by
    unfold n
    push_cast
    have hep : (p.toNat:ℝ) ≤ 3*q := by exact_mod_cast hp.2.2.2.1
    linarith [mul_le_mul_of_nonneg_left hep (Nat.cast_nonneg (α:=ℝ) (stride A))]
  refine ⟨n,?_⟩
  rw [show z n = _ from hz _ _ hp]
  refine ⟨le_of_mul_le_mul_right (h1.trans he) (by linarith [h.d1]), ?_⟩
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ |w-centre p.toNat q| * ((3*(stride A:ℝ)+1)*q)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' 4) (abs_nonneg _)
    _ = |w-centre p.toNat q| * (q:ℝ)^4 * (3*(stride A:ℝ)+1)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

lemma covered {w : ℝ} (hw : 1/4 ≤ w) (hu : w ≤ 1/2) (hh : Hits w) :
    ∃ A : ℕ, ∀ z : ℕ → ℝ,
      (∀ p q, Candidate A p q → z (stride A*p+q) = centre p q) → w ∈ Cluster z (budget A) := by
  obtain ⟨δ,hδ,h⟩ := hh
  obtain ⟨A,hA⟩ := exists_nat_gt ((10:ℝ)^16 / δ^4)
  have hA' := (div_lt_iff₀ (by positivity)).mp hA
  refine ⟨A,?_⟩
  intro z hz ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt (max ((10^15:ℝ)^4 / δ^4) ((A:ℝ)*(1/ε)^2))
  obtain ⟨M,hM,hhi⟩ := h L
  obtain ⟨h1,h2⟩ := max_lt_iff.mp
    (hL.trans_le (show (L:ℝ) ≤ M by exact_mod_cast hM))
  have hm : 0 < M := by
    exact_mod_cast (lt_of_le_of_lt (by positivity) h2 : (0:ℝ) < M)
  obtain ⟨N,D,q,p,m,hwnd,hd⟩ := large_window hm hw hδ
    (by linarith [(div_lt_iff₀ (by positivity)).mp h1]) hhi
  have ha : (M:ℝ) ≤ A*D^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < δ^4 by positivity)
    linarith [mul_le_mul_of_nonneg_right hA'.le (sq_nonneg D)]
  have hD : 1/ε ≤ D := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by linarith [hwnd.d1])
    exact le_of_mul_le_mul_left (h2.le.trans ha) (lt_of_le_of_lt (by positivity) hA)
  exact recover hz hwnd hw hu ha (by linarith [(div_le_iff₀ hε).mp hD])

end Inverse

section UpperDimension

lemma diam_bound {A : Set ℝ} {x r : ℝ} (h : ∀ y ∈ A, |y-x| ≤ r) :
    ediam A ≤ ENNReal.ofReal (2*r) := by
  refine ediam_le ?_
  intro y hy z hz
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [show y-z=y-x-(z-x) by ring]
  linarith [abs_sub (y-x) (z-x),h y hy,h z hz]

/-- A countable family of shrinking intervals. Their common truncation
radius goes to zero, so membership at exact centres is harmless. -/
lemma cluster_bound (z : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C) :
    dimH (Cluster z C) ≤ 1/4 := by
  apply dimH_le
  intro d h
  by_contra! he
  have hd : 1/4 < (d:ℝ) := by
    have : ((↑((1:ℝ≥0)/4)):ℝ≥0∞) < d := by
      rw [ENNReal.coe_div (by norm_num)]
      simpa using he
    exact_mod_cast ENNReal.coe_lt_coe.mp this
  let f (n : ℕ) := (2 * (C/(n:ℝ)^4))^(d:ℝ)
  have hf : Summable f := by
    have hv := (Real.summable_one_div_nat_rpow.mpr
      (show 1 < 4*(d:ℝ) by linarith)).mul_left ((2*C)^(d:ℝ))
    apply hv.congr
    intro i
    unfold f
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one, Real.div_rpow (by positivity)
      (by positivity), show (4:ℝ) = ↑(4:ℕ) by norm_num,
      Real.rpow_natCast_mul (Nat.cast_nonneg i)]
  have hle : μH[(d:ℝ)] (Cluster z C) ≤ ENNReal.ofReal (∑' i, f i) := by
    rw [Measure.hausdorffMeasure_apply, ENNReal.ofReal_tsum_of_nonneg
      (show ∀ i, 0 ≤ f i from fun i => by unfold f; positivity) hf]
    refine iSup_le fun r => iSup_le fun hr => ?_
    obtain ⟨ε,hε,heps⟩ := ENNReal.exists_nnreal_pos_mul_lt
      (a:=2) (by norm_num) hr.ne'
    have he' : ENNReal.ofReal (2*(ε:ℝ)) ≤ r := by
      rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_coe_nnreal,mul_comm]
      norm_num
      exact heps.le
    let t (n : ℕ) := {w : ℝ | |w-z n| ≤ ε ∧ |w-z n| ≤ C/(n:ℝ)^4}
    have cov : Cluster z C ⊆ ⋃ n, t n := by
      intro x hx
      obtain ⟨n,hx'⟩ := hx ε hε
      exact Set.mem_iUnion.mpr ⟨n,hx'⟩
    have small : ∀ i, ediam (t i) ≤ r :=
      fun i => (diam_bound (A:=t i) (x:=z i) (r:=ε) fun _ hy => hy.1).trans he'
    refine iInf_le_of_le t (iInf_le_of_le cov (iInf_le_of_le small ?_))
    apply tsum_le_tsum
    intro i
    refine iSup_le fun _ => ?_
    dsimp only [f]
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) d.coe_nonneg]
    exact ENNReal.rpow_le_rpow (diam_bound (x:=z i) fun _ hy => hy.2) d.coe_nonneg
  exact ENNReal.ofReal_ne_top (top_le_iff.mp (h ▸ hle))

theorem upper_dim {a b : ℝ} (ha : 1/4 ≤ a) (hb : b ≤ 1/2) :
    dimH {w : ℝ | w ∈ Set.Icc a b ∧ Hits w} ≤ 1/4 := by
  choose z hz using enumeration
  have hsub : {w : ℝ | w ∈ Set.Icc a b ∧ Hits w} ⊆ ⋃ A, Cluster (z A) (budget A) := by
    rintro w ⟨⟨h1,h2⟩,h⟩
    obtain ⟨A,hA⟩ := covered (ha.trans h1) (h2.trans hb) h
    exact Set.mem_iUnion.mpr ⟨A,hA _ (hz A)⟩
  apply (dimH_mono hsub).trans
  rw [dimH_iUnion]
  exact iSup_le fun A => cluster_bound _ (by unfold budget; positivity)

end UpperDimension

section Sieve

def survival (p : ℕ) := ∏ r ∈ p.primeFactors, (1 - 1/(r:ℝ))
def sift (p N : ℕ) : ℝ :=
  ∑ i ∈ range N, ∏ r ∈ p.primeFactors, (1 - if r ∣ i+1 then (1:ℝ) else 0)

lemma incidence (s : Finset ℕ) (hs : ∀ r ∈ s, Nat.Prime r) (N : ℕ) :
    (∑ i ∈ range N, ∏ r ∈ s, (if r ∣ i+1 then (1:ℝ) else 0)) =
      (↑(N / (∏ r ∈ s, r)):ℝ) := by
  let u := ∏ r ∈ s, r
  have step (i : ℕ) : (∏ r ∈ s, (if r ∣ i+1 then (1:ℝ) else 0)) =
      if u ∣ i+1 then 1 else 0 := by
    split_ifs with h
    · apply prod_eq_one
      intro r hr
      exact ite_eq_left (dvd_trans (dvd_prod_of_mem id hr) h)
    · obtain ⟨r,hr,hb⟩ : ∃ r ∈ s, ¬r ∣ i+1 := by
        by_contra! ha
        exact h (prod_primes_dvd _ (fun r h => Nat.prime_iff.mp (hs _ h)) ha)
      exact prod_eq_zero hr (ite_eq_right hb)
  simp_rw [step]
  rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul, mul_one]

lemma count_error (p N : ℕ) :
    |sift p N - N * survival p| ≤ (2:ℝ)^p.primeFactors.card := by
  let S := p.primeFactors
  let d (t : Finset ℕ) := ∏ r ∈ t, r
  have ht {t : Finset ℕ} (h : t ∈ S.powerset) (r) (hr : r ∈ t) : Nat.Prime r :=
    (Nat.mem_primeFactors.mp (mem_powerset.mp h hr)).1
  have h1 : sift p N = ∑ t ∈ S.powerset, (-1:ℝ)^t.card * ↑(N/d t) := by
    unfold sift
    simp_rw [prod_sub,prod_const_one,mul_one]
    rw [sum_comm]
    apply sum_congr rfl
    intro t h
    rw [← mul_sum, incidence t (ht h)]
  have h2 : survival p = ∑ t ∈ S.powerset, (-1:ℝ)^t.card * (1/(d t:ℝ)) := by
    unfold survival
    rw [prod_sub]
    apply sum_congr rfl
    intro t _
    simp [d]
  rw [h1,h2,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun t h => ?_).trans
    (by simp [S,card_powerset])
  have hd : 0 < d t := prod_pos (fun i hi => (ht h i hi).pos)
  have hd' : (0:ℝ) < d t := by exact_mod_cast hd
  rw [mul_left_comm (N:ℝ), ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← mul_div_assoc, mul_one]
  have hl : (↑(N/d t):ℝ) ≤ N/(d t:ℝ) := Nat.cast_div_le
  have hu : (N:ℝ)/(d t:ℝ) < ↑(N/d t) + 1 := by
    rw [div_lt_iff₀ hd', mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ N hd
  rw [abs_le]
  constructor <;> linarith

lemma survival_bound (p : ℕ) :
    1 ≤ (2:ℝ)^p.primeFactors.card * survival p := by
  unfold survival
  rw [← prod_const, ← prod_mul_distrib]
  apply one_le_prod₀
  intro r h
  have hr : 2 ≤ (r:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp h).1.two_le
  have h1 : 1/(r:ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) hr
  linarith

lemma coprime_gap (p : ℕ) (hp : 0 < p) (a : ℕ) :
    ∃ q : ℕ, a < q ∧ q ≤ a + 3*4^p.primeFactors.card ∧ p.Coprime q := by
  let r := p.primeFactors.card
  let L := 3*4^r
  have pos : 2*(2:ℝ)^r < L * survival p := by
    have h := survival_bound p
    have hL : (L:ℝ) = 3*(2:ℝ)^r*2^r := by
      unfold L
      push_cast
      rw [mul_assoc,← mul_pow]
      norm_num
    rw [hL]
    change 1 ≤ (2:ℝ)^r * survival p at h
    nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^r by positivity),
      show (0:ℝ) < 2^r by positivity]
  have inc : sift p a < sift p (a+L) := by
    have h1 := (abs_le.mp (count_error p a)).2
    have h2 := (abs_le.mp (count_error p (a+L))).1
    push_cast at h2
    unfold r at pos
    linarith
  by_contra! he
  have hzero (j : ℕ) (hj : j ∈ range L) :
      ∏ r ∈ p.primeFactors, (1 - if r ∣ a+j+1 then (1:ℝ) else 0) = 0 := by
    by_contra hn
    refine he (a+j+1) (by omega) (by change a+j+1 ≤ a+L; have := mem_range.mp hj; omega)
      (Nat.coprime_of_dvd ?_)
    intro k hk hkp hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hk,hkp,hp.ne'⟩
    exact hn (prod_eq_zero hmem (by simp [hd]))
  unfold sift at inc
  rw [sum_range_add, sum_eq_zero hzero, add_zero] at inc
  exact lt_irrefl _ inc

lemma sparse (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, 0 < p → (4:ℝ)^p.primeFactors.card ≤ C * (p:ℝ)^η := by
  have he : ∀ᶠ i : ℕ in atTop, (4:ℝ) ≤ (i:ℝ)^η :=
    ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨4^N,one_le_pow₀ (by norm_num),?_⟩
  intro p hp
  let f (r : ℕ) := if r < N then (4:ℝ) else 1
  have hf : ∏ r ∈ p.primeFactors, f r ≤ (4:ℝ)^N := by
    unfold f
    rw [prod_ite,prod_const_one,mul_one,prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    have hs : (p.primeFactors.filter fun r => r < N) ⊆ range N :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact (card_le_card hs).trans (le_of_eq (card_range N))
  have hg : (∏ r ∈ p.primeFactors, (r:ℝ)^η) ≤ (p:ℝ)^η := by
    rw [Real.finsetProd_rpow _ _ (fun r _ => Nat.cast_nonneg r)]
    apply Real.rpow_le_rpow (by positivity) _ hη.le
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd p)
  rw [← prod_const]
  apply le_trans _ (mul_le_mul hf hg (by positivity) (by positivity))
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by norm_num) ?_
  intro r h
  unfold f
  by_cases hr : r < N
  · rw [ite_eq_left hr]
    have h1 : (1:ℝ) ≤ r := by exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow h1 hη.le)
  rw [ite_eq_right hr, one_mul]
  exact hN _ (le_of_not_gt hr)

end Sieve

section Grid

def typical (p q : ℕ) : Prop := p ≤ q ∧ q ≤ 8*p ∧ p.Coprime q
def resonance (p q : ℕ) := (p:ℝ)/(Real.sqrt 2*q)

lemma nearest (p : ℕ) (hp : 0 < p) :
    ∃ g : ℝ → ℕ, Monotone g ∧ ∀ u : ℝ, 0 ≤ u →
      u < g u ∧ p.Coprime (g u) ∧ (g u:ℝ) ≤ u+3*(4:ℝ)^p.primeFactors.card := by
  classical
  have ex (u : ℝ) : ∃ q : ℕ, u < q ∧ p.Coprime q ∧
      q ≤ ⌊u⌋₊ + 3*4^p.primeFactors.card := by
    obtain ⟨q,hq,h1,h2⟩ := coprime_gap p hp ⌊u⌋₊
    exact ⟨q,(Nat.lt_floor_add_one u).trans_le (by exact_mod_cast hq),h2,h1⟩
  have aux (u : ℝ) : ∃ q : ℕ, u < q ∧ p.Coprime q := by
    obtain ⟨q,h,h',_⟩ := ex u
    exact ⟨q,h,h'⟩
  refine ⟨fun u => Nat.find (aux u),?_,?_⟩
  · intro u v h
    exact Nat.find_min' (aux u) ⟨h.trans_lt (Nat.find_spec (aux v)).1,
      (Nat.find_spec (aux v)).2⟩
  intro u hu
  obtain ⟨q,hq,h1,h2⟩ := ex u
  have hl := (Nat.find_min' (aux u) ⟨hq,h1⟩).trans h2
  refine ⟨(Nat.find_spec (aux u)).1,(Nat.find_spec (aux u)).2,?_⟩
  have : (↑(Nat.find (aux u)):ℝ) ≤ ↑⌊u⌋₊+3*(4:ℝ)^p.primeFactors.card := by exact_mod_cast hl
  exact this.trans (by gcongr; exact Nat.floor_le hu)

lemma grid_point {p q : ℕ} (hp : 0 < p) {x h : ℝ} (hx : x ∈ Set.Icc (1/4:ℝ) (1/2))
    (hu : h ≤ 1) (hl : (p:ℝ)/(Real.sqrt 2*x) ≤ q)
    (hg : (q:ℝ) ≤ p/(Real.sqrt 2*x) + p*h) :
    p ≤ q ∧ q ≤ 8*p ∧ resonance p q ≤ x ∧ x - resonance p q ≤ h := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have ht : 0 < Real.sqrt 2*x := by positivity
  have hb : 1/4 ≤ Real.sqrt 2*x := by nlinarith [hx.1,root_two.1]
  have ha : Real.sqrt 2*x ≤ 1 := by nlinarith [hx.2,root_two.2]
  have hl' := (div_le_iff₀ ht).mp hl
  have hpp : (p:ℝ) ≤ q := hl.trans' (le_div_self hp'.le ht ha)
  have hq : (0:ℝ) < q := hp'.trans_le hpp
  have he : (p:ℝ)/(Real.sqrt 2*x) ≤ 4*p := by
    rw [div_le_iff₀ ht]
    nlinarith
  have hn : 0 ≤ h := by nlinarith only [hl,hg,hp']
  refine ⟨by exact_mod_cast hpp,?_,?_,?_⟩
  · exact_mod_cast (show (q:ℝ) ≤ 8*p by nlinarith)
  · unfold resonance
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have eq := mul_le_mul_of_nonneg_right hg ht.le
    rw [add_mul,div_mul_cancel₀ _ ht.ne'] at eq
    unfold resonance
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    have ht' : (p:ℝ)*x ≤ q := (mul_le_of_le_one_right hp'.le
      (by linarith [hx.2])).trans hpp
    linarith [mul_le_mul_of_nonneg_right ht' (show 0 ≤ Real.sqrt 2*h by positivity)]

lemma rounded {p : ℕ} (hp : 0 < p) {h : ℝ} (hu : h ≤ 1)
    (hg : 3*(4:ℝ)^p.primeFactors.card ≤ p*h) :
    ∃ r : ℝ → ℝ, MonotoneOn r (Set.Icc (1/4) (1/2)) ∧
      ∀ x ∈ Set.Icc (1/4:ℝ) (1/2), r x ≤ x ∧ x-r x ≤ h ∧
        ∃ q : ℕ, typical p q ∧ r x = resonance p q := by
  obtain ⟨g,mon,hs⟩ := nearest p hp
  let t (x : ℝ) := (p:ℝ)/(Real.sqrt 2*x)
  have hpos {x : ℝ} (hx : x ∈ Set.Icc (1/4:ℝ) (1/2)) : 0 < t x := by
    have hx' : 0 < x := by linarith [hx.1]
    unfold t
    positivity
  refine ⟨fun x => resonance p (g (t x)),?_,?_⟩
  · intro x hx y hy he
    have hx' : 0 < x := by linarith [hx.1]
    have h1 : t y ≤ t x :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left he (by positivity))
    have h2 : (0:ℝ) < g (t y) := (hpos hy).trans (hs _ (hpos hy).le).1
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mon h1)) (by positivity))
  intro x hx
  obtain ⟨hl,hc,he⟩ := hs _ (hpos hx).le
  obtain ⟨h1,h2,h3,h4⟩ := grid_point hp hx hu hl.le (he.trans (add_le_add_right hg _))
  exact ⟨h3,h4,g (t x),⟨h1,h2,hc⟩,rfl⟩

lemma eventually_power {s : ℝ} (hs : 0 < s) (B : ℝ) :
    ∀ᶠ p : ℕ in atTop, B ≤ (p:ℝ)^s :=
  ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

/-- Balance the width of a resonant interval against the mesh size.
The strict inequality R > 4 pays for the gaps of the reduced numerators. -/
lemma scales {R c B s : ℝ} (hR : 4 < R) (hc : 0 < c) (hc1 : c ≤ 1)
    (hB : 0 < B) (hs : 0 < s) :
    ∀ᶠ p : ℕ in atTop, ∃ h l : ℝ,
      0 < h ∧ h ≤ 1 ∧ h ≤ B/2 ∧ 3*(4:ℝ)^p.primeFactors.card ≤ p*h ∧
      0 < l ∧ l ≤ 1 ∧ l*h ≤ c/(2*(p:ℝ)^4) ∧ (2*h/s)^(R-1) ≤ l*s/2 := by
  have hr : 0 < R := by linarith
  obtain ⟨t,ht,ht1⟩ := exists_between (show 4/R < 1 by rw [div_lt_one hr]; linarith)
  have ht0 : 0 < t := (by positivity : (0:ℝ) < 4/R).trans ht
  have ht4 : 4 < t*R := (div_lt_iff₀ hr).mp ht
  let η := (1-t)/2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨C,hC,hg⟩ := sparse η hη
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_power ht0 (2/B),
    eventually_power hη (3*C), eventually_power (sub_pos.mpr ht4)
    (4*(2/s)^(R-1)/(c*s))] with p hp hsmall hgap hlarge
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  let h := 1/(p:ℝ)^t
  let l := c/(2*(p:ℝ)^4*h)
  have h0 : 0 < h := by unfold h; positivity
  have hex : h ≤ 1 := (div_le_one (by positivity)).mpr (Real.one_le_rpow hp' ht0.le)
  refine ⟨h,l,h0,hex,?_,?_,by unfold l; positivity,?_,?_,?_⟩
  · unfold h
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hB).mp hsmall]
  · have hv : (p:ℝ)*h = (p:ℝ)^η*(p:ℝ)^η := by
      rw [← Real.rpow_add hp0, show η+η = 1-t by unfold η; ring, Real.rpow_sub hp0,
        Real.rpow_one]
      unfold h
      ring
    rw [hv]
    linarith [hg _ hp, mul_le_mul_of_nonneg_right hgap
      (show 0 ≤ (p:ℝ)^η by positivity)]
  · have ht' : (p:ℝ)^t ≤ (p:ℝ)^4 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp' (show t ≤ ((4:ℕ):ℝ) by
        norm_num; linarith)
    unfold l
    rw [div_le_one (by positivity)]
    unfold h
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (p:ℝ)^t by positivity]
  · unfold l
    rw [div_mul_eq_mul_div]
    apply le_of_eq
    field_simp
  · have hpow : h^R = 1/(p:ℝ)^(t*R) := by
      unfold h
      rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,Real.rpow_mul hp0.le]
    have hcut : 4*(2/s)^(R-1)*(p:ℝ)^4 ≤ c*s*(p:ℝ)^(t*R) := by
      rw [Real.rpow_sub hp0, show (p:ℝ)^(4:ℝ) = (p:ℝ)^4 by
        simp] at hlarge
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hlarge
      linarith
    rw [show 2*h/s = (2/s)*h by ring, Real.mul_rpow (by positivity) h0.le,
      Real.rpow_sub_one h0.ne', hpow]
    unfold l
    field_simp
    rw [mul_comm t R] at hcut
    linarith

end Grid

section Nested
/-!
Instead of estimating a Cantor measure, construct a map into the
exceptional set whose inverse maps onto an interval. One step contracts
towards a nondecreasing rounding map. Its linear part preserves
separation at small distances. A reserve in the old separation
inequality handles pairs farther apart.
-/

def Rich (P : ℕ → ℝ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ L N : ℕ, ∃ p : ℕ, N ≤ p ∧
    ∀ q : ℕ, typical p q → ∀ z : ℝ, |z-resonance p q| ≤ c/(p:ℝ)^4 → P L z

structure Cell (J : Set ℝ) (a b R : ℝ) where
  f : ℝ → ℝ
  B : ℝ
  s : ℝ
  pos : 0 < B
  slope : 0 < s
  bounds : ∀ x ∈ J, a+B ≤ f x ∧ f x ≤ b
  sep : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → (y-x)^R + s*(y-x) ≤ f y-f x

variable {J : Set ℝ} {a b R : ℝ} {P : ℕ → ℝ → Prop}

lemma separation_step {s h l d x y u v : ℝ}
    (hR : 4 < R) (hs : 0 < s) (hd : 0 ≤ d) (hl : 0 < l) (hl1 : l ≤ 1)
    (hsmall : (2*h/s)^(R-1) ≤ l*s/2)
    (hsep : d^R + s*d ≤ y-x) (hu : u ≤ x) (hv : v ≤ y) (hh : y-v ≤ h)
    (hmon : u ≤ v) :
    d^R + l*s/2*d ≤ ((1-l)*v+l*y)-((1-l)*u+l*x) := by
  have ha : 0 ≤ d^R := Real.rpow_nonneg hd _
  by_cases hp : 2*h ≤ d*s
  · have hup : (1-l)*u+l*x ≤ x := by nlinarith
    have hlo : y-h ≤ (1-l)*v+l*y := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hl1 (mul_nonneg hs.le hd)]
  have ha' := (Real.rpow_le_rpow hd
    ((le_div_iff₀ hs).mpr (le_of_not_ge hp)) (show 0 ≤ R-1 by linarith)).trans hsmall
  have hb : d^R ≤ l*s/2*d := by
    rcases hd.eq_or_lt with he|he
    · subst d
      simp [Real.zero_rpow (show R ≠ 0 by linarith)]
    rw [Real.rpow_sub_one he.ne',div_le_iff₀ he] at ha'
    exact ha'
  have hx : s*d ≤ y-x := by linarith
  linarith [mul_le_mul_of_nonneg_left hx hl.le,
    mul_le_mul_of_nonneg_left hmon (sub_nonneg.mpr hl1)]

lemma refine_cell (ha : 1/4 ≤ a) (hb : b ≤ 1/2) (hR : 4 < R)
    (hp : Rich P) (L : ℕ) (u : Cell J a b R) :
    ∃ v : Cell J a b R, ∀ x ∈ J, u.f x-u.B ≤ v.f x-v.B ∧ v.f x ≤ u.f x ∧
      ∀ y ∈ Set.Icc (v.f x-v.B) (v.f x), P L y := by
  obtain ⟨c,hc,hc1,hp'⟩ := hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (scales hR hc hc1 u.pos u.slope)
  obtain ⟨p,hpn,hpq⟩ := hp' L (N+1)
  have hp0 : 0 < p := by omega
  obtain ⟨h,l,_,hu,hB,hg,hl,hl1,hc',ht⟩ := hN p (by omega)
  obtain ⟨r,hmon,hround⟩ := rounded hp0 hu hg
  let f (x : ℝ) := (1-l)*r (u.f x)+l*u.f x
  let B' := min (u.B/2) (c/(2*(p:ℝ)^4))
  have hi (x) (hx : x ∈ J) : u.f x ∈ Set.Icc (1/4:ℝ) (1/2) :=
    ⟨by linarith [(u.bounds _ hx).1,u.pos], (u.bounds _ hx).2.trans hb⟩
  have hr (x) (hx : x ∈ J) : f x ≤ u.f x ∧ u.f x-h ≤ f x ∧
      r (u.f x) ≤ f x ∧ f x - r (u.f x) ≤ l*h := by
    obtain ⟨h1,h2,_⟩ := hround _ (hi x hx)
    unfold f
    refine ⟨by nlinarith, by nlinarith, by nlinarith,?_⟩
    linarith [mul_le_mul_of_nonneg_left h2 hl.le]
  have hprev (x) (hx : x ∈ J) : u.f x-u.B ≤ f x-B' := by
    linarith [(hr x hx).2.1, show B' ≤ u.B/2 from min_le_left _ _]
  have hpB : 0 < B' := lt_min (half_pos u.pos) (by positivity)
  have hbds (x) (hx : x ∈ J) : a+B' ≤ f x ∧ f x ≤ b :=
    ⟨by linarith [hprev x hx,(u.bounds _ hx).1],(hr x hx).1.trans (u.bounds _ hx).2⟩
  have hsep (x) (hx : x ∈ J) (y) (hy : y ∈ J) (he : x ≤ y) :
      (y-x)^R + l*u.s/2*(y-x) ≤ f y-f x := by
    obtain ⟨hx0,_,_⟩ := hround _ (hi x hx)
    obtain ⟨hy0,hy1,_⟩ := hround _ (hi y hy)
    have hxy := u.sep x hx y hy he
    have h1 : u.f x ≤ u.f y := by
      linarith [Real.rpow_nonneg (sub_nonneg.mpr he) R,
        mul_nonneg u.slope.le (sub_nonneg.mpr he)]
    exact separation_step hR u.slope (sub_nonneg.mpr he) hl hl1 ht hxy hx0 hy0 hy1
      (hmon (hi x hx) (hi y hy) h1)
  refine ⟨⟨f,B',l*u.s/2,hpB,div_pos (mul_pos hl u.slope) (by norm_num),hbds,hsep⟩,?_⟩
  intro x hx
  refine ⟨hprev x hx,(hr x hx).1,?_⟩
  intro y hy
  change f x-B' ≤ y ∧ y ≤ f x at hy
  obtain ⟨_,_,q,hq,eq⟩ := hround _ (hi x hx)
  apply hpq q hq
  rw [← eq,abs_le]
  have h1 : B' ≤ c/(2*(p:ℝ)^4) := min_le_right _ _
  have h2 : c/(p:ℝ)^4 = 2*(c/(2*(p:ℝ)^4)) := by ring
  have h3 : 0 < c/(2*(p:ℝ)^4) := by positivity
  obtain ⟨_,_,h4,h5⟩ := hr x hx
  constructor <;> linarith

lemma limiting_map (ha : 1/4 ≤ a) (hb : b ≤ 1/2) (hR : 4 < R)
    (hp : Rich P) (base : Cell J a b R) :
    ∃ g : ℝ → ℝ, (∀ x ∈ J, g x ∈ Set.Icc a b ∧ ∀ L, P L (g x)) ∧
      ∀ x ∈ J, ∀ y ∈ J, x ≤ y → (y-x)^R ≤ g y-g x := by
  choose next hnext using (fun L (u : Cell J a b R) => refine_cell ha hb hR hp L u)
  let seq (n : ℕ) : Cell J a b R := Nat.rec base next n
  let lo (x : ℝ) (n : ℕ) := (seq n).f x - (seq n).B
  let hi (x : ℝ) (n : ℕ) := (seq n).f x
  let g (x : ℝ) := ⨅ n : ℕ, hi x n
  have sector (x : ℝ) (hx : x ∈ J) (n : ℕ) : g x ∈ Set.Icc (lo x n) (hi x n) := by
    have h1 : Monotone (lo x) := monotone_nat_of_le_succ
      fun i => (hnext i (seq i) x hx).1
    have h2 : Antitone (hi x) := antitone_nat_of_succ_le
      fun i => (hnext i (seq i) x hx).2.1
    have h3 (i : ℕ) : lo x i ≤ hi x i := sub_le_self _ (seq i).pos.le
    have h4 (i : ℕ) : lo x n ≤ hi x i := by
      rcases le_total n i with h|h
      · exact (h1 h).trans (h3 i)
      · exact (h3 n).trans (h2 h)
    exact ⟨le_ciInf h4, ciInf_le ⟨lo x n,Set.forall_mem_range.mpr h4⟩ _⟩
  refine ⟨g,?_,?_⟩
  · intro x hx
    refine ⟨⟨le_trans ?_ (sector x hx 0).1,
      (sector x hx 0).2.trans ((seq 0).bounds x hx).2⟩,?_⟩
    · unfold lo
      linarith [((seq 0).bounds x hx).1]
    intro L
    exact (hnext L (seq L) x hx).2.2 _ (sector x hx (L+1))
  intro x hx y hy h
  rw [le_sub_iff_add_le]
  apply le_ciInf
  intro i
  have h0 : g x ≤ (seq i).f x := (sector x hx i).2
  change _ ≤ (seq i).f y
  linarith [(seq i).sep x hx y hy h, mul_nonneg (seq i).slope.le (sub_nonneg.mpr h)]

lemma base_cell (ha : 1/4 ≤ a) (hab : a < b) (hb : b ≤ 1/2) (hR : 4 < R) :
    Nonempty (Cell (Set.Icc ((a+b)/2) b) a b R) := by
  refine ⟨⟨id,(b-a)/2,1/2,by linarith,by norm_num,?_,?_⟩⟩
  · intro x hx
    exact ⟨by change _ ≤ x; linarith [hx.1], hx.2⟩
  intro x hx y hy hxy
  have h0 := sub_nonneg.mpr hxy
  have h1 : y-x ≤ 1/2 := by linarith [hy.2,hx.1]
  have h2 : (y-x)^R ≤ (y-x)^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge_of_imp h0 (by linarith)
      (by norm_num; linarith) (by intro _ h; linarith)
  change _ ≤ y-x
  nlinarith

lemma holder_lower {d : ℝ≥0} (hd : 0 < d) {g : ℝ → ℝ}
    (hJ : (interior J).Nonempty)
    (hg : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → (y-x)^((d:ℝ)⁻¹) ≤ g y-g x) :
    (d:ℝ≥0∞) ≤ dimH (g '' J) := by
  have hd' : 0 < (d:ℝ) := hd
  have hinc : StrictMonoOn g J := by
    intro x hx y hy hl
    exact sub_pos.mp ((Real.rpow_pos_of_pos (sub_pos.mpr hl) _).trans_le (hg x hx y hy hl.le))
  have hdist (x) (hx : x ∈ J) (y) (hy : y ∈ J) (hxy : x ≤ y) :
      dist x y ≤ dist (g x) (g y) ^ (d:ℝ) := by
    have hl := hinc.monotoneOn hx hy hxy
    rw [dist_comm, Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy),
      dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (sub_nonneg.mpr hxy) _)
      (hg x hx y hy hxy) hd'.le
    rwa [Real.rpow_inv_rpow (sub_nonneg.mpr hxy) hd'.ne'] at h
  have hi := hinc.injOn.leftInvOn_invFunOn
  have hh : HolderOnWith 1 d (Function.invFunOn g J) (g '' J) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hi hx,hi hy,ENNReal.coe_one,one_mul,edist_dist,edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hd'.le]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total x y with h|h
    · exact hdist x hx y hy h
    rw [dist_comm,dist_comm (g x)]
    exact hdist y hy x hx h
  have he := hh.dimH_image_le hd
  rw [hi.image_image, Real.dimH_of_nonempty_interior hJ,Module.finrank_self,Nat.cast_one,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_pos.mpr hd).ne')
      (Or.inl ENNReal.coe_ne_top),one_mul] at he
  exact he

theorem rich_dimension (ha : 1/4 ≤ a) (hab : a < b) (hb : b ≤ 1/2) (hp : Rich P) :
    1/4 ≤ dimH {w : ℝ | w ∈ Set.Icc a b ∧ ∀ n, P n w} := by
  by_contra! h
  obtain ⟨d,hd,h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hd0 := ENNReal.coe_pos.mp (bot_le.trans_lt hd)
  have hd' : (d:ℝ) < 1/4 := by
    have : (d:ℝ≥0∞) < (↑((1:ℝ≥0)/4):ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num)]
      simpa using h4
    exact_mod_cast ENNReal.coe_lt_coe.mp this
  have hR : 4 < (d:ℝ)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (show 0 < (d:ℝ) from hd0)]
    linarith
  obtain ⟨base⟩ := base_cell ha hab hb hR
  obtain ⟨g,hg,hdist⟩ := limiting_map ha hb hR hp base
  have hJ : (interior (Set.Icc ((a+b)/2) b)).Nonempty := by
    rw [interior_Icc,Set.nonempty_Ioo]
    linarith
  exact hd.not_ge ((holder_lower hd0 hJ hdist).trans
    (dimH_mono (by rintro _ ⟨x,hx,rfl⟩; exact hg _ hx)))

end Nested

end ExceptionalPeaks

/- The following arithmetic lemmas are adapted from my adopted proof
of UV01 (QuadraticPeaks), to avoid a module dependency. -/
namespace QuadraticPeaks
open Finset

def freq (n : ℕ) : ℝ := 2 * Real.pi * ((n:ℝ) + Real.sqrt 2 * (n:ℝ)^2)
def term (w : ℝ) (n : ℕ) : ℂ := Complex.exp (Complex.I * (w * freq n : ℝ))
def S (M : ℕ) (w : ℝ) := ∑ j ∈ range M, term w (j+1)
def scale (M : ℕ) (W : ℝ) : ℝ := min (M:ℝ) (1/Real.sqrt W)

lemma mass (M : ℕ) (w : ℝ) : ‖S M w‖ ≤ M := by
  apply (norm_sum_le _ _).trans
  simp [term, Complex.norm_exp]

lemma basic :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ w : ℝ, 0 < w →
      ‖S M w‖ / M ≤ C * ((w/M)^((1:ℝ)/4)+1/((M:ℝ)*Real.sqrt w)) := by
  obtain ⟨C, hC, h⟩ := BvUpper.upper
  exact ⟨C,hC, fun M hM w hw => by
    simpa [S, term, freq, BvUpper.obs, abs_of_pos hw] using
      h 1 1 M le_rfl le_rfl le_rfl hM w hw.ne'⟩

section Arithmetic
open BvUpper (e e_add e_norm e_int e_low e_sub e_tel e_up)
open scoped ComplexConjugate

lemma e_nat (m : ℕ) : e (m:ℝ) = 1 := by exact_mod_cast e_int (m:ℤ)

/-- Plain quadratic Gauss sum indexed from 1. -/
def gauss (p b q j : ℕ) :=
  e (((p:ℝ)*(↑(j+1:ℕ):ℝ)^2 + b*↑(j+1:ℕ))/q)

lemma period (p b q : ℕ) (hq : 0 < q) (j : ℕ) :
    gauss p b q (j+q) = gauss p b q j := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  let u := 2*p*(j+1)+p*q+b
  unfold gauss
  rw [← mul_one (e (((p:ℝ)*(↑(j+1:ℕ):ℝ)^2+b*↑(j+1:ℕ))/q)),
    ← e_nat u, ← e_add]
  congr 1
  unfold u
  push_cast
  field_simp
  ring

lemma cyclic_sum {f : ℕ → ℂ} {q : ℕ} (h : ∀ j, f (j+q) = f j) (l : ℕ) :
    ∑ j ∈ range q, f (l+j) = ∑ j ∈ range q, f j := by
  have e1 := sum_range_add f l q
  rw [Nat.add_comm l q, sum_range_add] at e1
  have e2 : ∑ j ∈ range l, f (q+j) = ∑ j ∈ range l, f j :=
    sum_congr rfl fun j _ => by rw [add_comm q j, h]
  rw [e2, add_comm] at e1
  exact add_left_cancel e1.symm

lemma orthogonal (q a : ℕ) (hq : 0 < q) (ha : ¬q ∣ a) :
    ∑ j ∈ range q, e (((a:ℝ)/q) * ↑(1+j:ℕ)) = 0 := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hn : e ((a:ℝ)/q) - 1 ≠ 0 := by
    intro h
    have he := e_low ((a:ℝ)/q)
    rw [h, norm_zero] at he
    have hf : BvUpper.rho ((a:ℝ)/q) = 0 :=
      abs_nonpos_iff.mp (by linarith)
    unfold BvUpper.rho at hf
    have hg := (div_eq_iff hq').mp (sub_eq_zero.mp hf)
    have hd : (q:ℤ) ∣ (a:ℤ) := by
      refine ⟨⌊(a:ℝ)/q+1/2⌋, ?_⟩
      rw [mul_comm]
      exact_mod_cast hg
    exact ha (by exact_mod_cast hd)
  apply (mul_eq_zero.mp _).resolve_right hn
  rw [e_tel]
  push_cast
  rw [show (a:ℝ)/q * (1+q) = (a:ℝ)/q*1+a by field_simp,
    e_add, e_nat, mul_one, sub_self]

lemma autocorrelation (p b q : ℕ) (hq : 0 < q) (hp : q.Coprime (2*p))
    (h : ℕ) (hh : h ∈ range q) :
    (∑ j ∈ range q, gauss p b q (j+h) * conj (gauss p b q j)) =
      if h = 0 then (q:ℂ) else 0 := by
  by_cases h0 : h = 0
  · subst h
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, gauss, e_norm]
  simp only [h0, ite_false]
  let a := 2*p*h
  have ha : ¬ q ∣ a := fun d =>
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (mem_range.mp hh))
      (hp.dvd_of_dvd_mul_left d)
  let u := ((p:ℝ)*(h:ℝ)^2+b*h)/q
  calc
    _ = e u * ∑ j ∈ range q, e (((a:ℝ)/q)*↑(1+j:ℕ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      unfold gauss
      rw [← e_sub, ← e_add]
      congr 1
      unfold u a
      push_cast
      ring
    _ = 0 := by rw [orthogonal q a hq ha, mul_zero]

lemma gauss_norm (p b q : ℕ) (hq : 0 < q) (hp : q.Coprime (2*p)) :
    ‖∑ j ∈ range q, gauss p b q j‖ = Real.sqrt q := by
  let G := ∑ j ∈ range q, gauss p b q j
  have e0 : (0:ℕ) ∈ range q := mem_range.mpr hq
  have eq : (↑(Complex.normSq G):ℂ) = q := by
    rw [← Complex.mul_conj]
    calc
      _ = ∑ j ∈ range q, ∑ h ∈ range q, gauss p b q (j+h) * conj (gauss p b q j) := by
        unfold G
        rw [map_sum, mul_sum]
        exact sum_congr rfl fun j _ => by
          rw [← sum_mul, cyclic_sum (period p b q hq)]
      _ = _ := by
        rw [sum_comm]
        exact (sum_congr rfl (autocorrelation p b q hq hp)).trans (by simp [e0])
  have eq' : ‖G‖^2 = q := by rw [Complex.sq_norm]; exact_mod_cast eq
  rw [← eq', Real.sqrt_sq (norm_nonneg _)]

/-- Untwist a linear phase. The loss is controlled by its total
variation times the maximum of the *original* initial sums. -/
lemma remove_tilt (q : ℕ) (w t B : ℝ) (hB : 0 ≤ B)
    (h : ∀ n ≤ q, ‖S n w‖ ≤ B) :
    ‖∑ j ∈ range q, term w (j+1) * e (t*↑(j+1:ℕ))‖ ≤
      ‖S q w‖ + q * (B * (8*|t|)) := by
  let g (j : ℕ) := e (t * j)
  let f (j : ℕ) := S j w * g j
  have hvar (j : ℕ) : ‖g j - g (j+1)‖ ≤ 8 * |t| := by
    have hd : g (j+1) - g j = g j * (e t - 1) := by
      simp [g, mul_add, e_add, mul_sub]
    rw [norm_sub_rev, hd, norm_mul, show ‖g j‖ = 1 from e_norm _, one_mul]
    exact e_up t
  have eq (j : ℕ) :
      term w (j+1) * e (t * ↑(j+1:ℕ)) =
        (f (j+1) - f j) + S j w * (g j - g (j+1)) := by
    unfold f S g
    rw [sum_range_succ]
    ring
  simp_rw [eq]
  rw [sum_add_distrib, sum_range_sub, show f 0 = 0 by simp [f,S], sub_zero]
  apply (norm_add_le _ _).trans
  have he : ‖f q‖ = ‖S q w‖ := by rw [show f q = S q w * g q from rfl,
    norm_mul, show ‖g q‖ = 1 from e_norm _, mul_one]
  rw [he]
  refine add_le_add (le_refl _) ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum (g := fun _ => B*(8*|t|)) fun j hj => ?_).trans (by simp)
  rw [norm_mul]
  exact mul_le_mul (h j (mem_range.mp hj).le) (hvar j) (norm_nonneg _) hB

structure Resonance (p b q : ℕ) (w δ : ℝ) : Prop where
  qpos : 0 < q
  copr : q.Coprime (2*p)
  quad : w * Real.sqrt 2 * q = p
  lin : w * q = b + δ

variable {p b q : ℕ} {w δ : ℝ}

lemma Resonance.phase (r : Resonance p b q w δ) (j : ℕ) :
    gauss p b q j = term w (j+1) * e ((-δ/q) * ↑(j+1:ℕ)) := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast r.qpos.ne'
  have he (n : ℕ) : term w n = e (w * (n + Real.sqrt 2*(n:ℝ)^2)) := by
    unfold term e freq
    congr 1
    push_cast
    ring
  rw [gauss,he,← e_add]
  have e1 : (b:ℝ) = w*q-δ := by linarith [r.lin]
  congr 1
  rw [← r.quad, e1]
  field_simp
  ring

lemma Resonance.complete (r : Resonance p b q w δ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ n ≤ q, ‖S n w‖ ≤ B) :
    Real.sqrt q ≤ ‖S q w‖ + 8 * |δ| * B := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast r.qpos.ne'
  rw [← gauss_norm p b q r.qpos r.copr]
  simp_rw [r.phase]
  apply (remove_tilt q w _ B hB h).trans_eq
  rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
  field_simp

lemma Resonance.shift (r : Resonance p b q w δ) (j : ℕ) :
    term w (j+q+1) = e δ * term w (j+1) := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast r.qpos.ne'
  have he := period p b q r.qpos j
  rw [r.phase, r.phase] at he
  have hn : e (-δ/q * ↑(j+1:ℕ)) ≠ 0 :=
    norm_pos_iff.mp (by rw [e_norm]; norm_num)
  apply mul_right_cancel₀ hn
  rw [mul_assoc, ← he, mul_left_comm (e δ), ← e_add]
  congr 2
  push_cast
  field_simp
  ring

lemma Resonance.iterate (r : Resonance p b q w δ) (m j : ℕ) :
    term w (m*q+j+1) = e (δ*m) * term w (j+1) := by
  induction m with
  | zero => simp [e]
  | succ m ih =>
    rw [Nat.succ_mul, add_right_comm _ q j, r.shift, ih]
    push_cast
    rw [mul_add, mul_one, e_add]
    ring

lemma Resonance.partition (r : Resonance p b q w δ) (m l : ℕ) :
    S (m*q+l) w = (∑ i ∈ range m, e (δ*i)) * S q w + e (δ*m) * S l w := by
  have hs (k n : ℕ) : S (k*q+n) w = S (k*q) w + e (δ*k) * S n w := by
    unfold S
    rw [sum_range_add, mul_sum]
    simp_rw [r.iterate]
  rw [hs]
  congr 1
  induction m with
  | zero => simp [S]
  | succ k ih => rw [Nat.succ_mul, hs, ih, sum_range_succ, add_mul]

lemma slow (m : ℕ) (h : 16 * |δ| * m ≤ 1) :
    (m:ℝ)/2 ≤ ‖∑ i ∈ range m, e (δ*i)‖ := by
  have he : ‖∑ i ∈ range m, (e (δ*i)-1)‖ ≤ (m:ℝ)/2 := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g := fun _ => (1:ℝ)/2) ?_).trans (by simp; linarith)
    intro i hi
    apply (e_up _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)]
    have hi' : (i:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hi).le
    nlinarith [mul_le_mul_of_nonneg_left hi' (abs_nonneg δ)]
  rw [sum_sub_distrib] at he
  have hh := norm_sub_norm_le (∑ _ ∈ range m, (1:ℂ)) (∑ i ∈ range m, e (δ*i))
  rw [norm_sub_rev] at hh
  have eq : ‖∑ _ ∈ range m, (1:ℂ)‖ = m := by simp
  rw [eq] at hh
  linarith

def size (M : ℕ) (W : ℝ) := (M:ℝ)*(W/M)^((1:ℝ)/4)

lemma power_size (M : ℕ) {W : ℝ} (hw : 0 < W) :
    size M W ^ 4 = (M:ℝ)^3 * W := by
  rcases M.eq_zero_or_pos with rfl|hm
  · simp [size]
  have e1 : ((W/M)^((1:ℝ)/4))^4 = W/M := by
    rw [one_div, show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  rw [size, mul_pow, e1]
  field_simp

lemma sq_size (M : ℕ) {W : ℝ} (hw : 0 < W) :
    size M W ^ 2 = M * Real.sqrt (M*W) := by
  have h : (size M W ^ 2)^2 = ((M:ℝ)* Real.sqrt (M*W))^2 := by
    rw [← pow_mul,show 2*2 = 4 by rfl,power_size M hw,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h

def Upper (C : ℝ) : Prop :=
  ∀ (M : ℕ), 1 ≤ M → ∀ w : ℝ, 0 < w →
      ‖S M w‖ / M ≤ C * ((w/M)^((1:ℝ)/4)+1/((M:ℝ)*Real.sqrt w))

lemma Upper.initial {C : ℝ} (uc : Upper C) (hc : 0 < C)
    (r : Resonance p b q w δ) (hw : 0 < w) (hp : 4 ≤ (p:ℝ)) :
    ∀ n ≤ q, ‖S n w‖ ≤ (2 * C * Real.sqrt p) * Real.sqrt q := by
  have hs : 1 ≤ Real.sqrt 2 := by norm_num [Real.le_sqrt]
  have hs' : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have hq : (0:ℝ) < q := by exact_mod_cast r.qpos
  have h1 : (q:ℝ)*w ≤ p := by
    nlinarith [r.quad, mul_le_mul_of_nonneg_right hs (show 0 ≤ w*q by positivity)]
  have h2 : 1 ≤ (q:ℝ)*w := by
    nlinarith [r.quad, mul_le_mul_of_nonneg_right hs' (show 0 ≤ w*q by positivity)]
  intro n hn
  rcases n.eq_zero_or_pos with rfl|hn'
  · exact (mass 0 w).trans (by simp; positivity)
  have hnq : (n:ℝ) ≤ q := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have a : size n w ≤ Real.sqrt p * Real.sqrt q := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [sq_size n hw, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hq.le]
    have hsq : Real.sqrt (n*w) ≤ p := Real.sqrt_le_iff.mpr
      ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_right hnq hw.le]⟩
    rw [mul_comm (p:ℝ)]
    exact mul_le_mul hnq hsq (Real.sqrt_nonneg _) hq.le
  have a' : 1/Real.sqrt w ≤ Real.sqrt p * Real.sqrt q := by
    apply le_trans _ (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (Real.one_le_sqrt.mpr (show (1:ℝ) ≤ p by linarith)))
    rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul hq.le, Real.one_le_sqrt]
    exact h2
  have h := (div_le_iff₀ hn0).mp (uc n hn' w hw)
  apply h.trans
  calc
    _ = C * (size n w + 1/Real.sqrt w) := by unfold size; field_simp
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add a a') hc.le]

/-- A Pell numerator exists at every scale up to a factor of seven. -/
lemma pell (r : ℝ) (hr : 1 ≤ r) :
    ∃ x y : ℕ, x^2 = 2*y^2+1 ∧ r ≤ x ∧ (x:ℝ) ≤ 7*r := by
  suffices h : ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → t ≤ n →
      ∃ x y : ℕ, x^2 = 2*y^2+1 ∧ t ≤ x ∧ (x:ℝ) ≤ 7*t from
    h ⌈r⌉₊ r hr (Nat.le_ceil _)
  intro n
  induction n with
  | zero => intro t h h'; norm_num at h'; linarith
  | succ n ih =>
    intro t ht hn
    push_cast at hn
    by_cases hl : t ≤ 3
    · refine ⟨3,2,by norm_num,?_,?_⟩ <;> push_cast <;> linarith
    obtain ⟨x,y,hp,hq,hs⟩ := ih (t/3) (by linarith) (by linarith)
    by_cases ht' : t ≤ x
    · exact ⟨x,y,hp,ht',by linarith⟩
    have hy : y ≤ x := by nlinarith
    refine ⟨3*x+4*y,2*x+3*y,?_,?_,?_⟩
    · nlinarith
    · push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) y]
    · push_cast
      linarith [show (y:ℝ) ≤ x by exact_mod_cast hy]

lemma pell_scale (R : ℝ) (hR : 1 ≤ R) :
    ∃ p b : ℕ, Even p ∧ 32*R ≤ p ∧ (p:ℝ) ≤ 224*R ∧
      |(p:ℝ)/Real.sqrt 2-b| * p ≤ 4 := by
  obtain ⟨x,y,hp,hq,hs⟩ := pell (16*R) (by linarith)
  refine ⟨2*x,2*y,even_two.mul_right _,?_,?_,?_⟩
  · push_cast; linarith
  · push_cast; linarith
  push_cast
  let u := 2*(x:ℝ) / Real.sqrt 2
  have he : u^2 = (2*(y:ℝ))^2 + 2 := by
    have h : (x:ℝ)^2 = 2*(y:ℝ)^2+1 := by exact_mod_cast hp
    unfold u
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hy : 2*(y:ℝ) ≤ u := by nlinarith
  have hx : (x:ℝ) ≤ u := by
    unfold u
    rw [le_div_iff₀ (by positivity)]
    have h : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) x)]
  change |u-2*(y:ℝ)| * (2*(x:ℝ)) ≤ 4
  rw [abs_of_nonneg (sub_nonneg.mpr hy)]
  have hxy : (x:ℝ) ≤ u+2*(y:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) y]
  nlinarith [mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hy)]

end Arithmetic
end QuadraticPeaks

namespace ExceptionalPeaks
open Finset MeasureTheory Filter Metric
open scoped Topology NNReal ENNReal

section Arcs
open QuadraticPeaks
open BvUpper (e e_add e_norm e_up)

/-- Stopping at a block endpoint yields a strong peak relative to
*every* shorter sum. This relative estimate is what allows perturbations. -/
lemma stable_multiple {p b q m : ℕ} {w δ D : ℝ} (r : Resonance p b q w δ)
    (hd : 0 ≤ D) (h : ∀ n ≤ q, ‖S n w‖ ≤ D * Real.sqrt q)
    (hm : 8 * D ≤ m) (hs : 16 * |δ| * m ≤ 1) :
    (↑(m*q):ℝ) ≤ 4 * ‖S (m*q) w‖ * Real.sqrt q ∧
    ∀ n ≤ m*q, ‖S n w‖ ≤ 3 * ‖S (m*q) w‖ := by
  have h1 := r.complete (mul_nonneg hd (Real.sqrt_nonneg _)) h
  have he : 16 * |δ| * D ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hm (abs_nonneg δ)]
  have h2 : Real.sqrt q / 2 ≤ ‖S q w‖ := by
    linarith [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg q)]
  have h3 := mul_le_mul_of_nonneg_right (slow m hs) (norm_nonneg (S q w))
  have eq := r.partition m 0
  rw [Nat.add_zero,show S 0 w = 0 by simp [S],mul_zero,add_zero] at eq
  rw [← norm_mul,← eq] at h3
  have h4 : (m:ℝ)*Real.sqrt q ≤ 4 * ‖S (m*q) w‖ := by
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) m)]
  constructor
  · rw [Nat.cast_mul]
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg q)
    rwa [mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at h5
  intro n hn
  have ha : (↑(n/q):ℝ) ≤ m := by
    exact_mod_cast (Nat.div_le_div_right hn (c:=q)).trans (Nat.mul_div_cancel _ r.qpos).le
  have hb : ‖∑ i ∈ range (n/q), e (δ*i)‖ ≤ m :=
    (norm_sum_le _ _).trans (by simpa [e_norm] using ha)
  have hc := r.partition (n/q) (n % q)
  rw [Nat.div_add_mod'] at hc
  rw [hc]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,e_norm,one_mul]
  linarith [norm_nonneg (S (m*q) w), mul_le_mul_of_nonneg_right hb (norm_nonneg (S q w)),
    h _ (Nat.mod_lt n r.qpos).le, mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg q)]

/-- A monotone phase perturbation costs at most eight times its
span times the maximal amplitude of the original initial sums. -/
lemma perturb {M : ℕ} {w B : ℝ} (hB : 0 ≤ B) (h : ∀ n ≤ M, ‖S n w‖ ≤ B)
    (u : ℕ → ℝ) (hu : Monotone u) (t : ℝ) :
    ‖S M w‖ ≤ ‖∑ j ∈ range M, term w (j+1) * e (t*u (j+1))‖ +
      B * (8*|t|) * (u M - u 0) := by
  let g (j : ℕ) := e (t * u j)
  let f (j : ℕ) := S j w * g j
  have hvar (j : ℕ) : ‖g (j+1) - g j‖ ≤ 8*|t| * (u (j+1)-u j) := by
    have hd : g (j+1) - g j = g j * (e (t*(u (j+1)-u j)) - 1) := by
      unfold g
      rw [mul_sub (e _),mul_one,← e_add, mul_sub, add_sub_cancel]
    rw [hd,norm_mul,show ‖g j‖ = 1 from e_norm _,one_mul]
    apply (e_up _).trans_eq
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ j))),mul_assoc]
  have eq (j : ℕ) : f (j+1)-f j = term w (j+1) * e (t*u (j+1)) +
      S j w * (g (j+1)-g j) := by
    unfold f S g
    rw [sum_range_succ]
    ring
  have hf : ‖S M w‖ = ‖∑ j ∈ range M, (f (j+1)-f j)‖ := by
    rw [sum_range_sub, show f 0 = 0 by simp [f,S], sub_zero,
      show f M = S M w * g M from rfl,norm_mul,show ‖g M‖ = 1 from e_norm _,mul_one]
  rw [hf]
  simp_rw [eq]
  rw [sum_add_distrib]
  refine (norm_add_le _ _).trans (add_le_add (le_refl _) ((norm_sum_le _ _).trans ?_))
  rw [← sum_range_sub u, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul,mul_assoc B]
  exact mul_le_mul (h j (mem_range.mp hj).le) (hvar j) (norm_nonneg _) hB

lemma peak_transfer {M : ℕ} {w z : ℝ} (hm : 1 ≤ M)
    (h : ∀ n ≤ M, ‖S n w‖ ≤ 3 * ‖S M w‖)
    (hz : |z-w| * (M:ℝ)^2 ≤ 1/256) :
    ‖S M w‖ ≤ 2 * ‖S M z‖ := by
  let u (j : ℕ) := (j:ℝ) + Real.sqrt 2 * (j:ℝ)^2
  have hu : Monotone u := by
    intro a b hab
    unfold u
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  have eq (n : ℕ) : term w n * e ((z-w)*u n) = term z n := by
    unfold term freq e u
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hp := perturb (by positivity) h u hu (z-w)
  simp_rw [eq] at hp
  change ‖S M w‖ ≤ ‖S M z‖ + _ at hp
  have hu' : u M - u 0 ≤ 3*(M:ℝ)^2 := by
    simp only [u, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero,add_zero, sub_zero]
    have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
    nlinarith [show (1:ℝ) ≤ M by exact_mod_cast hm,
      mul_le_mul_of_nonneg_right hs (sq_nonneg (M:ℝ))]
  have hb := mul_le_mul_of_nonneg_left hu' (abs_nonneg (z-w))
  linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (S M w)),
    mul_le_mul_of_nonneg_left hz (norm_nonneg (S M w)), norm_nonneg (S M w)]

def event (L : ℕ) (z : ℝ) : Prop :=
  ∃ M : ℕ, L ≤ M ∧ 1/64 ≤ (M:ℝ)^(1/4:ℝ)*(amplitude M z/M)

/-- Transfer a peak to a whole arc. The dimension will come from
balancing radius p⁻⁴ against the spacing of the centres. -/
lemma neighborhood {p b q m L : ℕ} {w δ z D : ℝ} (r : Resonance p b q w δ)
    (hd : 1 ≤ D) (h : ∀ n ≤ q, ‖S n w‖ ≤ D * Real.sqrt q)
    (hm : 8 * D ≤ m) (hs : 16 * |δ| * m ≤ 1)
    (hL : L ≤ p) (hq : typical p q) (h1 : p ≤ 256*m) (h2 : 128*m ≤ p)
    (hz : |z-w| ≤ (1/256)/(p:ℝ)^4) : event L z := by
  have hm' : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  let M := m*q
  have hM : q ≤ M := Nat.le_mul_of_pos_left _ hm'
  have hM' := r.qpos.trans_le hM
  have hp : 0 < p := by omega
  have hu : M ≤ p^2 := by
    calc
      _ ≤ m*(8*p) := Nat.mul_le_mul_left _ hq.2.1
      _ = (8*m)*p := by ring
      _ ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have hl : (q:ℝ)^2 ≤ 2048*M := by
    have hq' : q ≤ 2048*m := by have := hq.2.1; omega
    exact_mod_cast (show q^2 ≤ 2048*M by
      rw [sq,show 2048*M = 2048*m*q by unfold M; ring]
      exact Nat.mul_le_mul_right _ hq')
  have hrt : Real.sqrt q ≤ 8 * (M:ℝ)^(1/4:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [mul_pow,fourth,show (4:ℕ) = 2*2 by rfl,pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
    linarith [Nat.cast_nonneg (α:=ℝ) M]
  obtain ⟨a,c⟩ := stable_multiple r (zero_le_one.trans hd) h hm hs
  have hh : |z-w| * (M:ℝ)^2 ≤ 1/256 := by
    apply le_trans _ ((le_div_iff₀ (by positivity)).mp hz)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hu) _
  have ht := peak_transfer hM' c hh
  refine ⟨M,hL.trans (hq.1.trans hM),?_⟩
  change 1/64 ≤ (M:ℝ)^(1/4:ℝ)*(‖S M z‖/M)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  change (M:ℝ) ≤ 4 * ‖S M w‖ * Real.sqrt q at a
  linarith [mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg q),
    mul_le_mul_of_nonneg_left hrt (norm_nonneg (S M z))]

theorem rich_events : Rich event := by
  obtain ⟨C,hC,huc⟩ := QuadraticPeaks.basic
  have uc : Upper C := huc
  refine ⟨1/256,by norm_num,by norm_num,?_⟩
  intro L N
  let R := (2000000*(C+1))^2+(N:ℝ)+L+256
  have hR : 1 ≤ R := by
    unfold R
    linarith [sq_nonneg (2000000*(C+1)),
      Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) L]
  obtain ⟨p,b,he,hl,_,hδ⟩ := pell_scale R hR
  unfold R at hl
  have hlarge : (2000000*(C+1))^2+(N:ℝ)+L+256 ≤ p := by
    unfold R at hR
    linarith
  have hp : N+L+256 ≤ p := by
    exact_mod_cast (show (N:ℝ)+L+256 ≤ p by linarith [sq_nonneg (2000000*(C+1))])
  have hp' : 0 < p := by omega
  have hrt : 2000000 * (C+1) ≤ Real.sqrt p := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) L]
  let D := 1 + 2*C*Real.sqrt p
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hd' : 500000 * D ≤ p := by
    unfold D
    have hh := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg (p:ℝ))
    rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    linarith
  let m := p/128
  have h1 : p ≤ 256*m := by unfold m; omega
  have h2 : 128*m ≤ p := by unfold m; omega
  have hm : 8 * D ≤ m := by
    linarith [show (p:ℝ) ≤ 256*m by exact_mod_cast h1,Nat.cast_nonneg (α:=ℝ) m]
  have hs : 16 * |(p:ℝ)/Real.sqrt 2-b| * m ≤ 1 := by
    have hlo : 128*(m:ℝ) ≤ p := by exact_mod_cast h2
    linarith [mul_le_mul_of_nonneg_left hlo (abs_nonneg ((p:ℝ)/Real.sqrt 2-b))]
  refine ⟨p,by omega,?_⟩
  intro q hq z hz
  have hq' := hp'.trans_le hq.1
  have hc := hq.2.2.symm
  have r : Resonance p b q (resonance p q) ((p:ℝ)/Real.sqrt 2-b) := by
    refine ⟨hq', Nat.Coprime.mul_right (hc.of_dvd_right he.two_dvd) hc,?_,?_⟩
    · unfold resonance
      field_simp
    · unfold resonance
      field_simp
      ring
  apply neighborhood r hd _ hm hs (by omega) hq h1 h2 hz
  intro n hn
  apply (uc.initial hC r (by unfold resonance; positivity)
    (by exact_mod_cast (show 4 ≤ p by omega)) n hn).trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)

end Arcs

theorem lower_dim {a b : ℝ} (ha : 1/4 ≤ a) (hab : a < b) (hb : b ≤ 1/2) :
    1/4 ≤ dimH {w : ℝ | w ∈ Set.Icc a b ∧ Hits w} := by
  apply (rich_dimension ha hab hb rich_events).trans
  exact dimH_mono (by rintro w ⟨hw,h⟩; exact ⟨hw,1/64,by norm_num,h⟩)

end ExceptionalPeaks

open ExceptionalPeaks Finset in
theorem Conjectures.TriangleLogSaving.Uv03 : (open scoped Classical in
let e := fun x : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * x)
let K := fun (M : ℕ) (w : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 M, e (w*((n:ℝ)+Real.sqrt 2*(n:ℝ)^2))‖ / (M:ℝ)
∀ a b : ℝ, 1/4 ≤ a → a < b → b ≤ 1/2 →
dimH {w : ℝ | w ∈ Set.Icc a b ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ M₀ : ℕ,
 ∃ M : ℕ, M₀ ≤ M ∧ δ ≤ (M:ℝ)^(1/4:ℝ)*K M w} = 1/4) := by
  intro e K a b ha hab hb
  have bridge (M : ℕ) (w : ℝ) : K M w = amplitude M w / M := by
    unfold K amplitude
    have eq : Icc 1 M = Ico 1 (M+1) := by ext i; simp
    rw [eq, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    congr 2
    apply sum_congr rfl
    intro j _
    unfold e BvUpper.obs
    rw [Nat.add_comm 1 j]
    congr 1
    push_cast
    ring
  simp_rw [bridge]
  exact le_antisymm (upper_dim ha hb) (lower_dim ha hab hb)
