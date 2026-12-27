import Conjectures.SampleCompression.QuadraticBound.Shortening
import Conjectures.SampleCompression.QuadraticBound.SurvivorSet
import Conjectures.SampleCompression.QuadraticBound.GlobalPotential

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Return
open Finset Real Potential Prefix Reduction Teaching Teaching.TraceEntropy
open Teaching.Prediction RootEdges Compactness
open scoped Classical

variable {X H₀ Z W : Type} [Fintype H₀] [Fintype Z] [DecidableEq Z]
    [Fintype W] [DecidableEq W] {d N m n k : ℕ} {C t R L : ℝ}

theorem cond_le_obs (p : Law H₀) (z : H₀ → Z) (w : H₀ → W) :
    TraceEntropy.cond p z w ≤ obs p w :=
  conditional_bound p z w (fun _ => push p.prob w) (fun _ => Prices.push_nonneg p.nonneg _)
    (fun _ => ((mass_push p.prob w).trans p.total).le)
    (fun _ h => push_pos p.nonneg _ h)

theorem sparse_entropy (p : Law H₀) (Y : H₀ → Mask N) (hk : 1 ≤ k)
    (sparse : ∀ i, width (Y i) ≤ k) :
    obs p Y ≤ (k:ℝ) * (1 + log (1 + (N:ℝ)/k)) := by
  have hv : Menu.VCAtMost (↑(univ.image Y) : Set (Fin N → Bool)) k := by
    intro U hu
    obtain ⟨y,hy,eq⟩ := hu (fun _ => true)
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    apply le_trans _ (sparse i)
    exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,eq j hj⟩
  have pad : Sauer.Padded (univ.image Y) univ :=
    fun _ _ i hi => (hi (mem_univ i)).elim
  have ct : (univ.image Y).card ≤ Sauer.binCount N (k+1) := by
    simpa only [card_univ,Fintype.card_fin,Sauer.binCount] using Sauer.trace_count pad hv
  rw [obs_entropy]
  exact (Sauer.entropy_observation p Y).trans (Sauer.log_count hk (Sauer.image_pos p Y) ct)

theorem log_of_size {j : ℕ} (sc : Finish.Scale C d L t R m N) (hk : 1 ≤ k)
    (bound : (j:ℝ) ≤ 2*(d:ℝ)^7) :
    1 + log (1 + (j:ℝ)/k) ≤ 10*L := by
  have hd := sc.dp
  have high : 1 + (j:ℝ)/k ≤ 3 * (d:ℝ)^7 := by
    have le : (j:ℝ)/k ≤ j := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hk)
    linarith only [le,bound,one_le_pow₀ (n:=7) sc.d1]
  have h := Real.log_le_log (by positivity) high
  rw [log_mul (by norm_num) (by positivity),log_pow] at h
  norm_num at h
  linarith only [h,sc.l1,sc.log_le, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem log_of_price (hs : 0 < L) (hs' : L ≤ N) (hc : 352000000 ≤ C) :
    2 * ((8800*d : ℕ):ℝ) * log (1 / (L / (10000 * N))^2) ≤
      C*d*log (exp 1 * (N/L)) := by
  have hn := hs.trans_le hs'
  have hp : 1 ≤ (N:ℝ) / L := (one_le_div hs).mpr hs'
  have he : 1 / (L / (10000 * N))^2 = (10000 * (N/L))^2 := by
    rw [one_div, ← inv_pow, inv_div, mul_div_assoc]
  rw [he, log_pow, log_mul (by norm_num) (by positivity),
    log_mul (exp_ne_zero _) (by positivity), log_exp]
  push_cast
  have low := log_nonneg hp
  have hi := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10000)
  have h : 35200 * (log 10000 + log (N/L)) ≤ C * (1 + log (N/L)) :=
    le_trans (by linarith only [hi,low])
      (mul_le_mul_of_nonneg_right hc (by positivity))
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)]

theorem start_price {s : ℝ} (hs : 0 < s) (hs' : s ≤ N) (hc : 352000000 ≤ C)
    {r : Law H₀} (hr : ∀ h, 0 < r.prob h) (z : H₀ → Z) (x : H₀ → W) {Y : H₀ → Mask N}
    (hv : VC Y (8800*d))
    (ok : ∀ i, 0 < SurvivorSet.start N s i ∧ SurvivorSet.start N s i < 1) :
    TraceEntropy.cond r z Y - C*d*log (exp 1 * (N/s)) ≤
      GlobalPotential.value r r (GibbsBudget.product _ ok) z x Y := by
  have hp := hs.trans_le hs'
  have hz : 0 < (s / (10000 * N))^2 := by positivity
  have ht : (s / (10000 * N))^2 < 1 :=
    (ok ⟨0,Nat.cast_pos.mp hp⟩).2
  exact (sub_le_sub_left (log_of_price hs hs' hc) _).trans
    (GlobalPotential.entrance hr z x hv hz ht)

variable {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X} {q : Law ↥H}

theorem end_entropy (sc : Finish.Scale C d L t R m N)
    (hm : m ≤ n) (hn : (n : ℝ) ≤ C*(d:ℝ)^2*R)
    (hc : 88011 ≤ C) (hv : Menu.VCAtMost H d)
    (p : Law (Rows q)) (z : Rows q → Z) (Y : Rows q → Mask N)
    (sparse : ∀ i, width (Y i) ≤ 8800*d)
    (E : Finset ↥S) (bound : (E.card:ℝ) ≤ 2*C^2*m) (U : Mask N) :
    TraceEntropy.cond p z (fun i => (old q E i, read Y U i)) + N/(d:ℝ)^6 ≤ C*d*L := by
  have hd : 1 ≤ d := Nat.cast_le.mp (by simpa using sc.d1 : ((1:ℕ):ℝ) ≤ d)
  have hk : 1 ≤ 8800*d := by omega
  have hdp := sc.dp
  have hc' := sc.cp
  have hcp : C ≤ d := by linarith only [sc.cm,sc.td,hc']
  have hlp : L ≤ d := by linarith only [sc.lm,sc.td,sc.lp]
  have hr : R ≤ (d:ℝ)^2 :=
    sc.high.trans (by rw [sq]; exact mul_le_mul hcp hlp sc.lp.le hdp.le)
  have bn : (n:ℝ) ≤ (d:ℝ)^5 := by
    calc
      _ ≤ _ := hn
      _ ≤ (d:ℝ) * (d:ℝ)^2 * (d:ℝ)^2 := mul_le_mul
        (mul_le_mul_of_nonneg_right hcp (sq_nonneg _)) hr sc.rp.le (by positivity)
      _ = _ := by ring
  have be : (E.card:ℝ) ≤ 2*(d:ℝ)^7 := by
    calc
      _ ≤ _ := bound
      _ ≤ 2*(d:ℝ)^2*(d:ℝ)^5 := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc'.le hcp 2) (by norm_num))
        ((Nat.cast_le.mpr hm).trans bn) (by positivity) (by positivity)
      _ = _ := by ring
  have bt : (N:ℝ) ≤ 2*(d:ℝ)^7 := by
    have b := (div_le_iff₀ (pow_pos hdp 6)).mp sc.outside
    linarith only [b,Nat.cast_nonneg (α:=ℝ) N]
  have e : obs p (old q E) ≤ d * (10*L) := by
    rw [obs_entropy,← extend_marginal]
    exact (Sauer.record_entropy E (extendLaw p) hd hv).trans
      (mul_le_mul_of_nonneg_left (log_of_size sc hd be) hdp.le)
  have a : obs p Y ≤ ((8800*d : ℕ):ℝ) * (10*L) :=
    (sparse_entropy p Y hk sparse).trans (mul_le_mul_of_nonneg_left
      (log_of_size sc hk bt) (by positivity))
  have y := (cond_le_obs p (old q E) (read Y U)).trans
    ((obs_mono p (x := Y) (y := read Y U) (fun _ _ h =>
      congrArg (fun a : Mask N => fun i => U i && a i) h)).trans a)
  have cap := cond_le_obs p z (fun i => (old q E i, read Y U i))
  push_cast at y
  unfold TraceEntropy.cond at y
  linarith only [cap,e,y,sc.outside,mul_le_mul_of_nonneg_right hc
      (mul_nonneg hdp.le sc.lp.le),mul_le_mul_of_nonneg_left sc.l1 hdp.le]

theorem read_end (p : Law (Rows q)) (hp : ∀ i, 0 < p.prob i)
    (z : Rows q → Z) (Y : Rows q → Mask N) (E : Finset ↥S)
    {a : Fin N → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1) (d : ℕ) :
    GlobalPotential.value p (source q) (GibbsBudget.product a ha) z (old q E) Y ≤
      TraceEntropy.cond p z (fun i => (old q E i,read Y (SurvivorSet.keep d a) i))
        + N/(d:ℝ)^6 := by
  rw [div_eq_mul_one_div]
  apply GlobalPotential.recover source_pos hp z (old q E) ha Y _ _ (by positivity)
  intro i hi
  simpa [SurvivorSet.keep,SurvivorSet.lower] using hi

end SampleCompression.Return
end
