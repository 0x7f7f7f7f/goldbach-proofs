import Mathlib
import Conjectures.TriangleLogSaving.Mbr15
import Conjectures.TriangleLogSaving.Am127
import Conjectures.TriangleLogSaving.Pf10.PrimeBounds

namespace GM03Window
open Conjectures.TriangleLogSaving.Mbr15Proof
noncomputable section

def packet (W ω : ℝ) (j : ℕ) : ℝ := ψ ((j : ℝ)/W) * Real.cos (ω*j)

lemma packet_bound (W ω : ℝ) (j : ℕ) : |packet W ω j| ≤ 1 := by
  rw [packet, abs_mul, abs_of_nonneg (ψ_nonneg _)]
  exact (mul_le_of_le_one_right (ψ_nonneg _) (Real.abs_cos_le_one _)).trans (ψ_le_one _)

lemma packet_zero (T L : ℕ) (W ω : ℝ) (hw : 0 < W) (hl : 4*(L : ℝ) ≤ W)
    (ht : 2*W ≤ (T : ℝ)) (j : ℕ) (hj : j < L ∨ T ≤ j+L) : packet W ω j = 0 := by
  unfold packet
  apply mul_eq_zero_of_left
  rcases hj with hj | hj
  · have h : (j : ℝ) < L := by exact_mod_cast hj
    apply ψ_eq_zero_of_le
    rw [div_le_iff₀ hw]
    linarith
  · have h : (T : ℝ) ≤ (j : ℝ)+L := by exact_mod_cast hj
    apply ψ_eq_zero_of_ge
    rw [le_div_iff₀ hw]
    linarith

def phase (T r h : ℕ) (x : ℝ) :=
  E (Real.pi*r*((x+h)^2-x^2)/(2*T))

lemma phase_left (T r h l : ℕ) :
    phase T r h l = phase T r h 0 * E ((Real.pi*r*h/T)*l) := by
  unfold phase
  rw [← E_add]
  congr 1
  ring

lemma phase_right (T r h l : ℕ) (ht : 0 < T) (he : Even l) (x : ℝ) :
    phase T r h (x-l) = phase T r h x * E ((Real.pi*r*((T : ℝ)-h)/T)*l) := by
  obtain ⟨n, rfl⟩ := he
  have ht' : (T : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz := E_two_pi_mul_int ((r : ℤ)*n)
  unfold phase
  rw [← E_add]
  conv_lhs => rw [← mul_one (E _), ← hz, ← E_add]
  congr 1
  push_cast
  field_simp
  ring

lemma packet_split (W ω : ℝ) (j : ℕ) :
    (packet W ω j : ℂ) = (ψ ((j : ℝ)/W) : ℂ) * (E (ω*j) + E (-(ω*j))) / 2 := by
  rw [packet, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  unfold E
  rw [Complex.ofReal_neg, mul_comm Complex.I, mul_comm Complex.I]
  ring

end
end GM03Window

namespace GM03Moments
open Finset

private theorem raise_order {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (x : ι → ℕ) (y : κ → ℕ) (m : ℕ)
    (ha : ∀ q < m, ∑ i ∈ s, a i * (x i : ℂ)^q = 0)
    (hb : ∑ j ∈ t, b j = 0) (q : ℕ) (hq : q < m+1) :
    ∑ i ∈ s, ∑ j ∈ t, (a i * b j) * ((x i + y j : ℕ) : ℂ)^q = 0 := by
  have step (k : ℕ) (hk : k ∈ range (q+1)) :
      ∑ i ∈ s, ∑ j ∈ t, a i * b j *
        ((x i : ℂ)^k * (y j : ℂ)^(q-k) * (q.choose k : ℂ)) = 0 := by
    calc
      _ = (∑ i ∈ s, a i * (x i : ℂ)^k) *
          (∑ j ∈ t, b j * (y j : ℂ)^(q-k)) * (q.choose k : ℂ) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = 0 := by
        by_cases h : k < m
        · rw [ha k h, zero_mul, zero_mul]
        · have hk' := mem_range.mp hk
          have he : q-k = 0 := by omega
          simp only [he, pow_zero, mul_one, hb, mul_zero, zero_mul]
  simp only [Nat.cast_add, add_pow, Finset.mul_sum]
  calc
    _ = ∑ i ∈ s, ∑ k ∈ range (q+1), ∑ j ∈ t, a i * b j *
          ((x i : ℂ)^k * (y j : ℂ)^(q-k) * (q.choose k : ℂ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero step

private theorem root_factor (z : ℂ) (a σ : ℝ) (h : z^2 - 2*(a : ℂ)*z + 1 = 0) :
    1 + ((σ - 2*a : ℝ) : ℂ)*z + ((1 - 2*σ*a : ℝ) : ℂ)*z^2 + (σ : ℂ)*z^3 = 0 := by
  push_cast
  calc
    _ = (z^2 - 2*(a : ℂ)*z + 1) * (1 + (σ : ℂ)*z) := by ring
    _ = 0 := by rw [h, zero_mul]

private theorem factor_bounds (a : ℝ) (ha : |a| ≤ 1) :
    ∃ σ : ℝ, |σ| = 1 ∧ |σ-2*a| ≤ 1 ∧ |1-2*σ*a| ≤ 1 := by
  rw [abs_le] at ha
  by_cases h : 0 ≤ a
  · refine ⟨1,abs_one,?_,?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  · refine ⟨-1,by norm_num,?_,?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith

private theorem real_factor (θ : ℝ) :
    ∃ σ : ℝ, |σ| = 1 ∧ |σ-2*Real.cos θ| ≤ 1 ∧ |1-2*σ*Real.cos θ| ≤ 1 ∧
      ∀ z : ℂ, z = Complex.exp ((θ : ℂ)*Complex.I) ∨
        z = Complex.exp (-((θ : ℂ)*Complex.I)) →
        1 + ((σ-2*Real.cos θ : ℝ) : ℂ)*z +
          ((1-2*σ*Real.cos θ : ℝ) : ℂ)*z^2 + (σ : ℂ)*z^3 = 0 := by
  obtain ⟨σ,hs,ha,hb⟩ := factor_bounds _ (Real.abs_cos_le_one θ)
  refine ⟨σ,hs,ha,hb,?_⟩
  intro z hz
  apply root_factor
  let t := (θ : ℂ)*Complex.I
  have h : 2*(Real.cos θ : ℂ) = Complex.exp t + Complex.exp (-t) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    unfold t
    ring
  have hi : Complex.exp t * Complex.exp (-t) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h]
  change z = Complex.exp t ∨ z = Complex.exp (-t) at hz
  rcases hz with rfl | rfl
  · linear_combination -hi
  · linear_combination -hi

private theorem factor_step {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (a : ι → ℂ) (m d : ℕ) (θ : ℝ)
    (ha : ∀ q < m, ∑ i ∈ s, a i * (x i : ℂ)^q = 0) :
    ∃ b : ℕ → ℝ, b 0 = 1 ∧ (∀ j < 4, |b j| ≤ 1) ∧
      ∀ z : ℂ, z = Complex.exp ((θ : ℂ)*Complex.I) ∨
        z = Complex.exp (-((θ : ℂ)*Complex.I)) →
      ∀ q < m+1, ∑ i ∈ s, ∑ j ∈ range 4,
        (a i * ((b j : ℂ) * z^j)) * ((x i + j*d : ℕ) : ℂ)^q = 0 := by
  obtain ⟨σ,hs,h₁,h₂,hz⟩ := real_factor θ
  let b : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then σ-2*Real.cos θ
    else if j = 2 then 1-2*σ*Real.cos θ else σ
  refine ⟨b,by simp [b],?_,?_⟩
  · intro j hj
    interval_cases j
    · simp [b]
    · simpa [b] using h₁
    · simpa [b] using h₂
    · simpa [b] using hs.le
  · intro z h q hq
    have hb : ∑ j ∈ range 4, (b j : ℂ) * z^j = 0 := by
      simpa [Finset.sum_range_succ,b] using hz z h
    exact raise_order s (range 4) a (fun j => (b j : ℂ) * z^j) x
      (fun j => j*d) m ha hb q hq

private theorem block_sum (d : ℕ) (hd : 0 < d) (f : ℕ → ℂ) :
    ∑ l ∈ range (4*d), f l = ∑ i ∈ range d, ∑ j ∈ range 4, f (i+j*d) := by
  have aux (n : ℕ) : ∑ l ∈ range (n*d), f l =
      ∑ j ∈ range n, ∑ i ∈ range d, f (i+j*d) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
      apply congrArg (fun z : ℂ => (∑ j ∈ range n, ∑ i ∈ range d, f (i+j*d)) + z)
      exact sum_congr rfl fun i _ => congrArg f (Nat.add_comm _ _)
  rw [aux 4, sum_comm]

private theorem build (m : ℕ) (ω : ℝ) (w : ℂ) (ε : ℝ) (hε : 0 < ε)
    (D : ℕ → ℕ) (hD : ∀ i, 0 < D i ∧ Even (D i) ∧ 4*D i ≤ D (i+1))
    (hpass : ∀ i < m, let d := D i
      ∀ σ : ℝ, |σ| = 1 → ε ≤ ‖((w^d)^2 - 2*(Real.cos ((d : ℝ)*ω) : ℂ)*w^d + 1) *
        (1 + (σ : ℂ)*w^d)‖) :
    ∃ p : ℕ → ℝ, p 0 = 1 ∧ (∀ j, D m ≤ j → p j = 0) ∧
      (∀ j, |p j| ≤ 1) ∧ (∀ j, p j ≠ 0 → Even j) ∧
      ε^m ≤ ‖∑ l ∈ range (D m), (p l : ℂ)*w^l‖ ∧
      ∀ z : ℂ, z = Complex.exp ((ω : ℂ)*Complex.I) ∨
        z = Complex.exp (-((ω : ℂ)*Complex.I)) →
        ∀ q < m, ∑ l ∈ range (D m), ((p l : ℂ)*z^l)*(l : ℂ)^q = 0 := by
  induction m with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hj' := (hD 0).1.trans_le hj
      simp [hj'.ne']
    · intro j
      by_cases hj : j = 0 <;> simp [hj]
    · intro j hj
      by_cases h : j = 0
      · subst j; exact ⟨0, rfl⟩
      · simp [h] at hj
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [hj]
      · exact fun h => (h (mem_range.mpr (hD 0).1)).elim
    · intro _ _ q hq
      omega
  | succ m ih =>
    obtain ⟨p,h0,hcut,hp,he,hpass0,hm⟩ := ih (fun i hi => hpass i (by omega))
    let d := D m
    have hd : 0 < d := (hD m).1
    have hsize : 4*d ≤ D (m+1) := (hD m).2.2
    have hed : Even d := (hD m).2.1
    let θ := (d : ℝ)*ω
    obtain ⟨σ,hs,h₁,h₂,hz⟩ := real_factor θ
    let b : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then σ-2*Real.cos θ
      else if j = 2 then 1-2*σ*Real.cos θ else σ
    have hb (j : ℕ) : |b j| ≤ 1 := by
      unfold b
      split
      · norm_num
      split
      · exact h₁
      split
      · exact h₂
      · exact hs.le
    let P := fun l : ℕ => if l < 4*d then p (l % d)*b (l/d) else 0
    have hP (i j : ℕ) (hi : i < d) (hj : j < 4) : P (i+j*d) = p i*b j := by
      have hlt : i+j*d < 4*d := by
        have ha := Nat.mul_le_mul_right d (show j+1 ≤ 4 by omega)
        rw [Nat.succ_mul] at ha
        omega
      unfold P
      rw [if_pos hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi,
        Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hi, zero_add]
    have pad (f : ℕ → ℂ) : (∑ l ∈ range (D (m+1)), (P l : ℂ)*f l) =
        ∑ l ∈ range (4*d), (P l : ℂ)*f l := by
      symm
      apply sum_subset (range_mono hsize)
      intro j _ hj
      simp [P,show ¬j < 4*d from fun h => hj (mem_range.mpr h)]
    refine ⟨P,?_,?_,?_,?_,?_,?_⟩
    · simpa [b,h0] using hP 0 0 hd (by norm_num)
    · intro j hj
      exact if_neg (not_lt.mpr (hsize.trans hj))
    · intro j
      unfold P
      split
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hp _)
      · norm_num
    · intro j hj
      have hn : p (j % d) ≠ 0 := by
        intro h
        simp [P,h] at hj
      have h := (he _ hn).add (hed.mul_right (j/d))
      rwa [Nat.mod_add_div] at h
    · have heval : (∑ l ∈ range (4*d), (P l : ℂ)*w^l) =
          (∑ i ∈ range d, (p i : ℂ)*w^i) * (∑ j ∈ range 4, (b j : ℂ)*(w^d)^j) := by
        rw [block_sum d hd, Finset.sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [hP i j (mem_range.mp hi) (mem_range.mp hj), Complex.ofReal_mul,
          pow_add, ← pow_mul, Nat.mul_comm d j]
        ring
      have hbval : (∑ j ∈ range 4, (b j : ℂ)*(w^d)^j) =
          ((w^d)^2 - 2*(Real.cos θ : ℂ)*w^d + 1)*(1 + (σ : ℂ)*w^d) := by
        simp [Finset.sum_range_succ,b]
        ring
      rw [pad (fun l => w^l), heval, hbval, norm_mul, pow_succ]
      exact mul_le_mul hpass0 (hpass m (by omega) σ hs) hε.le (norm_nonneg _)
    · intro z hroot q hq
      have hz' : z^d = Complex.exp ((θ : ℂ)*Complex.I) ∨
          z^d = Complex.exp (-((θ : ℂ)*Complex.I)) := by
        rcases hroot with h | h
        · left
          rw [h, ← Complex.exp_nat_mul]
          unfold θ
          push_cast
          congr 1
          ring
        · right
          rw [h, ← Complex.exp_nat_mul]
          unfold θ
          push_cast
          congr 1
          ring
      have hbz : ∑ j ∈ range 4, (b j : ℂ)*(z^d)^j = 0 := by
        simpa [Finset.sum_range_succ,b] using hz (z^d) hz'
      have hpad : (∑ l ∈ range (D (m+1)), ((P l : ℂ)*z^l)*(l : ℂ)^q) =
          ∑ l ∈ range (4*d), ((P l : ℂ)*z^l)*(l : ℂ)^q := by
        simpa only [mul_assoc] using pad (fun l => z^l*(l : ℂ)^q)
      rw [hpad, block_sum d hd]
      refine Eq.trans ?_ (raise_order (range d) (range 4)
        (fun i => (p i : ℂ)*z^i) (fun j => (b j : ℂ)*(z^d)^j)
        (fun i => i) (fun j => j*d) m (hm z hroot) hbz q hq)
      refine sum_congr rfl fun i hi => ?_
      refine sum_congr rfl fun j hj => ?_
      rw [hP i j (mem_range.mp hi) (mem_range.mp hj), Complex.ofReal_mul,
        pow_add, ← pow_mul, Nat.mul_comm d j]
      ring

open Filter Topology

private theorem even_returns (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (U : Set (ℂ × ℂ)) (hu : IsOpen U) (hmem : (a^2,b^2) ∈ U) (N : ℕ) :
    ∃ d : ℕ, N < d ∧ Even d ∧ (a^d,b^d) ∈ U := by
  let S := Metric.sphere (0 : ℂ) 1
  have hc : IsCompact S := isCompact_sphere _ _
  let f : ℕ → ℂ × ℂ := fun n => (a^(2*n),b^(2*n))
  have hf (n : ℕ) : f n ∈ S ×ˢ S := by simp [S,f,norm_pow,ha,hb]
  obtain ⟨p,hp,g,hg,hlim⟩ := (hc.prod hc).tendsto_subseq hf
  have hp1 : ‖p.1‖ = 1 := by simpa [S] using hp.1
  have hp2 : ‖p.2‖ = 1 := by simpa [S] using hp.2
  have h1 : p.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hp1]; norm_num)
  have h2 : p.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hp2]; norm_num)
  let k := fun n : ℕ => n + (N+1)
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n (N+1)) tendsto_id
  have hlim' := hlim.comp hk
  have hx := ((continuous_fst.continuousAt.tendsto.comp hlim').div
    (continuous_fst.continuousAt.tendsto.comp hlim) h1).mul_const (a^2)
  have hy := ((continuous_snd.continuousAt.tendsto.comp hlim').div
    (continuous_snd.continuousAt.tendsto.comp hlim) h2).mul_const (b^2)
  have hxy := hx.prodMk_nhds hy
  rw [div_self h1, div_self h2, one_mul, one_mul] at hxy
  obtain ⟨n,hn⟩ := (hxy.eventually (hu.mem_nhds hmem)).exists
  have step (j : ℕ) : g n + j ≤ g (n+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := hg (Nat.lt_succ_self (n+j))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hh)
  have hgap : g n + (N+1) ≤ g (k n) := step (N+1)
  let d := 2*g (k n) - 2*g n + 2
  refine ⟨d,by unfold d; omega,⟨g (k n)-g n+1,by unfold d; omega⟩,?_⟩
  have he (z : ℂ) (hz : ‖z‖ = 1) : z^d = z^(2*g (k n))/z^(2*g n)*z^2 := by
    have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    unfold d
    rw [pow_add]
    apply congrArg (fun x : ℂ => x*z^2)
    apply (eq_div_iff (pow_ne_zero _ hz')).mpr
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2*g n ≤ 2*g (k n))]
  rw [he a ha, he b hb]
  exact hn

private theorem choose_steps (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (U : Set (ℂ × ℂ)) (hu : IsOpen U) (hmem : (a^2,b^2) ∈ U) :
    ∃ D : ℕ → ℕ, (∀ i, 0 < D i ∧ Even (D i) ∧ 4*D i ≤ D (i+1)) ∧
      ∀ i, (a^(D i),b^(D i)) ∈ U := by
  choose next hnext using even_returns a b ha hb U hu hmem
  let D : ℕ → ℕ := Nat.rec (next 0) (fun _ d => next (4*d))
  have hs (i : ℕ) : D (i+1) = next (4*D i) := rfl
  have hstep (i : ℕ) : 4*D i < D (i+1) := by
    rw [hs]
    exact (hnext _).1
  have hall (i : ℕ) : 0 < D i ∧ Even (D i) ∧ (a^(D i),b^(D i)) ∈ U := by
    cases i with
    | zero => exact hnext 0
    | succ i =>
      rw [hs]
      exact ⟨lt_of_le_of_lt (Nat.zero_le _) (hnext _).1, (hnext _).2⟩
  exact ⟨D,fun i => ⟨(hall i).1,(hall i).2.1,(hstep i).le⟩,fun i => (hall i).2.2⟩

noncomputable def response (s : ℝ) (z : ℂ × ℂ) :=
  ‖(z.2^2 - 2*(z.1.re : ℂ)*z.2 + 1) * (1 + (s : ℂ)*z.2)‖

private theorem response_open (ε : ℝ) :
    IsOpen {z : ℂ × ℂ | ε < response 1 z ∧ ε < response (-1) z} := by
  have hc (s : ℝ) : Continuous (response s) := by unfold response; fun_prop
  exact (isOpen_lt continuous_const (hc 1)).inter (isOpen_lt continuous_const (hc (-1)))

private theorem pass_near (m : ℕ) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hp : 0 < response 1 (a^2,b^2)) (hn : 0 < response (-1) (a^2,b^2)) :
    ∃ (D : ℕ → ℕ) (ε : ℝ) (V : Set (ℂ × ℂ)), 0 < ε ∧ IsOpen V ∧ (a,b) ∈ V ∧
      (∀ i, 0 < D i ∧ Even (D i) ∧ 4*D i ≤ D (i+1)) ∧
      ∀ z ∈ V, ∀ i < m, ∀ s : ℝ, |s| = 1 → ε ≤ response s (z.1^(D i),z.2^(D i)) := by
  let ε := min (response 1 (a^2,b^2)) (response (-1) (a^2,b^2)) / 2
  have hε : 0 < ε := half_pos (lt_min hp hn)
  let U := {z : ℂ × ℂ | ε < response 1 z ∧ ε < response (-1) z}
  have hu : IsOpen U := response_open ε
  have hmem : (a^2,b^2) ∈ U := by
    have h := half_lt_self (lt_min hp hn)
    exact ⟨h.trans_le (min_le_left _ _),h.trans_le (min_le_right _ _)⟩
  obtain ⟨D,hD,hall⟩ := choose_steps a b ha hb U hu hmem
  let box := fun i : ℕ => (fun z : ℂ × ℂ => (z.1^(D i),z.2^(D i))) ⁻¹' U
  have ho (i : ℕ) : IsOpen (box i) := hu.preimage (by fun_prop)
  refine ⟨D,ε,⋂ i ∈ range m, box i,hε,?_,?_,hD,?_⟩
  · exact isOpen_biInter_finset fun i _ => ho i
  · exact Set.mem_iInter₂.mpr fun i _ => hall i
  · intro z hz i hi s hs
    have hv : (z.1^(D i),z.2^(D i)) ∈ U := Set.mem_iInter₂.mp hz i (mem_range.mpr hi)
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h] at hs
      subst s
      exact hv.1.le
    · rw [abs_of_nonpos h] at hs
      rw [show s = -1 by linarith]
      exact hv.2.le

private theorem local_filter (m : ℕ) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hp : 0 < response 1 (a^2,b^2)) (hn : 0 < response (-1) (a^2,b^2)) :
    ∃ (L : ℕ) (c : ℝ) (V : Set (ℂ × ℂ)), 0 < L ∧ 0 < c ∧ IsOpen V ∧ (a,b) ∈ V ∧
      ∀ (ω : ℝ) (w : ℂ), (Complex.exp ((ω : ℂ)*Complex.I),w) ∈ V →
      ∃ p : ℕ → ℝ, p 0 = 1 ∧ (∀ j, L ≤ j → p j = 0) ∧ (∀ j, |p j| ≤ 1) ∧
        (∀ j, p j ≠ 0 → Even j) ∧ c ≤ ‖∑ l ∈ range L, (p l : ℂ)*w^l‖ ∧
        ∀ z : ℂ, z = Complex.exp ((ω : ℂ)*Complex.I) ∨
          z = Complex.exp (-((ω : ℂ)*Complex.I)) →
          ∀ q < m, ∑ l ∈ range L, ((p l : ℂ)*z^l)*(l : ℂ)^q = 0 := by
  obtain ⟨D,ε,V,hε,ho,hV,hD,hu⟩ := pass_near m a b ha hb hp hn
  refine ⟨D m,ε^m,V,(hD m).1,pow_pos hε _,ho,hV,?_⟩
  intro ω w hw
  apply build m ω w ε hε D hD
  intro i hi d s hs
  have h := hu _ hw i hi s hs
  have he : (Complex.exp ((ω : ℂ)*Complex.I)^d).re = Real.cos ((d : ℝ)*ω) := by
    rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  change ε ≤ ‖((w^d)^2 - 2*((Complex.exp ((ω : ℂ)*Complex.I)^d).re : ℂ)*w^d + 1) *
    (1 + (s : ℂ)*w^d)‖ at h
  rw [he] at h
  exact h

end GM03Moments

private theorem gm03_truncate (N L : ℕ) (f : ℕ → ℂ)
    (hf : ∀ j, L ≤ j → f j = 0) (hg : ∀ j, N ≤ j → f j = 0) :
    ∑ j ∈ Finset.range N, f j = ∑ j ∈ Finset.range L, f j := by
  rcases le_total N L with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro j _ hj
    exact hg j (le_of_not_gt (fun h' => hj (Finset.mem_range.mpr h')))
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro j _ hj
    exact hf j (le_of_not_gt (fun h' => hj (Finset.mem_range.mpr h')))

private theorem gm03_edges (T h L : ℕ) (p v : ℕ → ℝ) (w : ℕ → ℂ)
    (hp : ∀ j, L ≤ j → p j = 0)
    (hv : ∀ j, j < L ∨ T ≤ j + L → v j = 0) (hl : 0 < L) :
    (∑ j ∈ Finset.range (T-h),
      (((p j + p (T-1-j) : ℝ) : ℂ)*v (j+h) +
       (v j : ℂ)*((p (j+h) + p (T-1-(j+h)) : ℝ) : ℂ)) * w j) =
    (∑ l ∈ Finset.range L, (p l : ℂ)*v (l+h)*w l) +
    (∑ l ∈ Finset.range L, (p l : ℂ)*v (T-h-1-l)*w (T-h-1-l)) := by
  have hmain : ∀ j < T-h,
      (((p j + p (T-1-j) : ℝ) : ℂ)*v (j+h) +
       (v j : ℂ)*((p (j+h) + p (T-1-(j+h)) : ℝ) : ℂ)) * w j =
      (p j : ℂ)*v (j+h)*w j + (p (T-h-1-j) : ℂ)*v j*w j := by
    intro j hj
    have h₁ : p (T-1-j) * v (j+h) = 0 := by
      by_cases a : L ≤ T-1-j
      · rw [hp _ a, zero_mul]
      · rw [hv _ (Or.inr (by omega)), mul_zero]
    have h₂ : v j * p (j+h) = 0 := by
      by_cases a : L ≤ j+h
      · rw [hp _ a, mul_zero]
      · rw [hv _ (Or.inl (by omega)), zero_mul]
    rw [show T-1-(j+h) = T-h-1-j by omega]
    have h₃ := congrArg Complex.ofReal h₁
    have h₄ := congrArg Complex.ofReal h₂
    push_cast at h₃ h₄ ⊢
    rw [add_mul _ _ (v (j+h) : ℂ), mul_add (v j : ℂ), h₃, h₄]
    ring
  refine (Finset.sum_congr rfl (fun j hj => hmain j (Finset.mem_range.mp hj))).trans ?_
  rw [Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply gm03_truncate
    · intro j hj
      simp [hp j hj]
    · intro j hj
      simp [hv (j+h) (Or.inr (by omega))]
  · calc
      _ = ∑ l ∈ Finset.range (T-h), (p l : ℂ)*v (T-h-1-l)*w (T-h-1-l) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [show T-h-1-(T-h-1-j) = j by omega]
      _ = _ := by
        apply gm03_truncate
        · intro j hj
          simp [hp j hj]
        · intro j hj
          simp [hv (T-h-1-j) (Or.inl (by omega))]

private theorem gm03_kernel_edges (T L : ℕ) (p v : ℕ → ℝ) (K : ℕ → ℕ → ℂ)
    (hLT : L ≤ T) (hp : ∀ j, L ≤ j → p j = 0) :
    (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
      ((p j + p (T-1-j) : ℝ) : ℂ)*v k*K j k) =
    ∑ l ∈ Finset.range L, (p l : ℂ) * ∑ k ∈ Finset.range T,
      (v k : ℂ) * (K l k + K (T-1-l) k) := by
  let f (j : ℕ) := ∑ k ∈ Finset.range T, (v k : ℂ)*K j k
  have hr : (∑ j ∈ Finset.range T, (p (T-1-j) : ℂ)*f j) =
      ∑ j ∈ Finset.range T, (p j : ℂ)*f (T-1-j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [show T-1-(T-1-j) = j by omega]
  calc
    _ = (∑ j ∈ Finset.range T, (p j : ℂ)*f j) +
        ∑ j ∈ Finset.range T, (p (T-1-j) : ℂ)*f j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, Complex.ofReal_add]
      unfold f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ j ∈ Finset.range T, (p j : ℂ)*(f j + f (T-1-j)) := by
      rw [hr, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => (mul_add _ _ _).symm
    _ = ∑ j ∈ Finset.range L, (p j : ℂ)*(f j + f (T-1-j)) := by
      symm
      apply Finset.sum_subset (Finset.range_mono hLT)
      intro j _ hj
      have h : L ≤ j := le_of_not_gt (fun h' => hj (Finset.mem_range.mpr h'))
      simp [hp j h]
    _ = _ := by
      simp only [f, mul_add, Finset.sum_add_distrib]

private theorem gm03_cross (T : ℕ) (u v : ℕ → ℝ) (K : ℕ → ℕ → ℂ)
    (hs : ∀ j k, K j k = K k j) :
    (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
      ((u j + v j : ℝ) : ℂ) * ((u k + v k : ℝ) : ℂ) * K j k) -
    (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
      ((u j - v j : ℝ) : ℂ) * ((u k - v k : ℝ) : ℂ) * K j k) =
    4 * ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, (u j : ℂ) * v k * K j k := by
  let f := fun j k => (u j : ℂ) * v k * K j k
  have h : (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, f k j) =
      ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, f j k := Finset.sum_comm
  calc
    _ = 2 * ((∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, f j k) +
        (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, f k j)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold f
      rw [hs k j]
      push_cast
      ring
    _ = _ := by rw [h]; unfold f; ring

private theorem gm03_lag (T h : ℕ) (u v : ℕ → ℝ) (w : ℕ → ℂ) :
    (∑ j ∈ Finset.range (T-h), ((u j + v j : ℝ) : ℂ) *
      ((u (j+h) + v (j+h) : ℝ) : ℂ) * w j) / (T : ℂ) -
    (∑ j ∈ Finset.range (T-h), ((u j - v j : ℝ) : ℂ) *
      ((u (j+h) - v (j+h) : ℝ) : ℂ) * w j) / (T : ℂ) =
    2 * (∑ j ∈ Finset.range (T-h),
      ((u j : ℂ)*v (j+h) + (v j : ℂ)*u (j+h)) * w j) / (T : ℂ) := by
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private theorem gm03_cancel (L m : ℕ) (p f : ℕ → ℂ) (c : ℕ → ℂ)
    (mom : ∀ q < m, ∑ l ∈ Finset.range L, p l * (l : ℂ)^q = 0)
    (B : ℝ) (hp : ∀ l < L, ‖p l‖ ≤ 1)
    (herr : ∀ l < L, ‖f l - ∑ q ∈ Finset.range m, c q * (l : ℂ)^q‖ ≤ B) :
    ‖∑ l ∈ Finset.range L, p l * f l‖ ≤ (L : ℝ) * B := by
  have hz : ∑ l ∈ Finset.range L, p l * (∑ q ∈ Finset.range m, c q * (l : ℂ)^q) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro q hq
    calc
      _ = c q * ∑ l ∈ Finset.range L, p l * (l : ℂ)^q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = 0 := by rw [mom q (Finset.mem_range.mp hq), mul_zero]
  rw [← sub_zero (∑ l ∈ Finset.range L, p l * f l), ← hz, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _l ∈ Finset.range L, B := by
      apply Finset.sum_le_sum
      intro l hl
      have h := Finset.mem_range.mp hl
      rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hp l h)).trans (herr l h)
    _ = _ := by simp

namespace GM03Decay
open Finset

private theorem moment_bound (L m : ℕ) (a : ℕ → ℂ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ n x, HasDerivAt (f n) (f (n+1) x) x)
    (x t M : ℝ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hb : ∀ y, ‖f m y‖ ≤ M)
    (ha : ∀ l < L, ‖a l‖ ≤ 1)
    (hm : ∀ q < m, ∑ l ∈ range L, a l * (l : ℂ)^q = 0) :
    ‖∑ l ∈ range L, a l * f 0 (x + l*t)‖ ≤ (L : ℝ) * ((L : ℝ)^m*M) * t^m := by
  let F := fun (q : ℕ) (s : ℝ) => ∑ l ∈ range L, (a l * (l : ℂ)^q) * f q (x + l*s)
  have hder (q : ℕ) (s : ℝ) : HasDerivAt (F q) (F (q+1) s) s := by
    unfold F
    apply HasDerivAt.fun_sum
    intro l _
    have hlin : HasDerivAt (fun y : ℝ => x + l*y) (l : ℝ) s := by
      simpa using (((hasDerivAt_id' s).const_mul (l : ℝ)).const_add x)
    have hh := ((hf q _).scomp s hlin).const_mul (a l * (l : ℂ)^q)
    simpa only [Function.comp_def, Complex.real_smul, Complex.ofReal_natCast, pow_succ, mul_assoc] using hh
  let B := (L : ℝ)*((L : ℝ)^m*M)
  have hB : 0 ≤ B := by unfold B; positivity
  have aux (n q : ℕ) (hn : q+n = m) (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      ‖F q s‖ ≤ B*t^n := by
    induction n generalizing q s with
    | zero =>
      have hq : q = m := by omega
      subst q
      rw [pow_zero, mul_one]
      unfold F
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _l ∈ range L, (L : ℝ)^m*M := by
          refine sum_le_sum fun l hl => ?_
          have hl' := mem_range.mp hl
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
          have hpow := pow_le_pow_left₀ (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
            (show (l : ℝ) ≤ L by exact_mod_cast hl'.le) m
          have hcoef := (mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) m)
            (ha l hl')).trans hpow
          exact mul_le_mul hcoef (hb _) (norm_nonneg _) (by positivity)
        _ = B := by simp [B]
    | succ n ih =>
      have hz : F q 0 = 0 := by
        simp only [F,mul_zero,add_zero,← Finset.sum_mul,hm q (by omega),zero_mul]
      have hbound (y : ℝ) (hy : y ∈ Set.Icc 0 t) : ‖F (q+1) y‖ ≤ B*t^n :=
        ih (q+1) (by omega) y hy
      have hmv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ => (hder q y).hasDerivWithinAt) hbound (Set.left_mem_Icc.mpr ht) hs
      rw [hz,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at hmv
      rw [pow_succ,← mul_assoc]
      exact hmv.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  simpa only [F,pow_zero,mul_one] using aux m 0 (by omega) t (Set.right_mem_Icc.mpr ht)

open Conjectures.TriangleLogSaving.Mbr15Proof

noncomputable def jet (g : ℕ → ℝ → ℂ) (u β : ℝ) : ℕ → ℕ → ℝ → ℂ
  | 0, k, x => g k (u*x) * E (β*x)
  | n+1, k, x => (u : ℂ)*jet g u β n (k+1) x +
      (Complex.I*(β : ℂ))*jet g u β n k x

private theorem jet_deriv (g : ℕ → ℝ → ℂ)
    (hg : ∀ k x, HasDerivAt (g k) (g (k+1) x) x) (u β : ℝ) (n k : ℕ) (x : ℝ) :
    HasDerivAt (jet g u β n k) (jet g u β (n+1) k x) x := by
  induction n generalizing k with
  | zero =>
    have hu : HasDerivAt (fun y : ℝ => u*y) u x := by
      simpa using (hasDerivAt_id' x).const_mul u
    have he : HasDerivAt (fun y : ℝ => E (β*y)) (E (β*x)*(Complex.I*(β : ℂ))) x := by
      have hβ : HasDerivAt (fun y : ℝ => β*y) β x := by
        simpa using (hasDerivAt_id' x).const_mul β
      simpa only [E] using (hβ.ofReal_comp.const_mul Complex.I).cexp
    have hd := ((hg k _).scomp x hu).mul he
    simp only [Function.comp_def,Complex.real_smul] at hd
    change HasDerivAt (fun y => g k (u*y)*E (β*y)) _ x
    convert hd using 1
    simp only [jet]
    ring
  | succ n ih =>
    have h := ((ih (k+1)).const_mul (u : ℂ)).add ((ih k).const_mul (Complex.I*(β : ℂ)))
    exact h

private theorem jet_bound (g : ℕ → ℝ → ℂ) (hg : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g k x‖ ≤ M)
    (n k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ b u β : ℝ, |u| ≤ 1 → |β| ≤ 1 →
      ∀ x, ‖jet (fun i y => g i (b+y)) u β n k x‖ ≤ B := by
  induction n generalizing k with
  | zero =>
    obtain ⟨M,hM,h⟩ := hg k
    refine ⟨M,hM,?_⟩
    intro b u β _ _ x
    rw [jet,norm_mul,norm_E,mul_one]
    exact h _
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih (k+1)
    obtain ⟨B,hB,hb⟩ := ih k
    refine ⟨A+B,add_nonneg hA hB,?_⟩
    intro b u β hu hβ x
    rw [jet]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (ha b u β hu hβ x))
      ((mul_le_of_le_one_left (norm_nonneg _) hβ).trans (hb b u β hu hβ x))

private theorem uniform_short (L m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (a : ℕ → ℂ) (b u β t : ℝ),
      0 ≤ t → |u| ≤ 1 → |β| ≤ 1 → (∀ l < L, ‖a l‖ ≤ 1) →
      (∀ q < m, ∑ l ∈ range L, a l*(l : ℂ)^q = 0) →
      ‖∑ l ∈ range L, a l*((ψ (b + u*(l*t)) : ℂ)*E (β*(l*t)))‖ ≤ B*t^m := by
  let g := fun k : ℕ => fun x : ℝ => ((iteratedDeriv k ψ x : ℝ) : ℂ)
  have hg (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g k x‖ ≤ M := by
    obtain ⟨M,hM,h⟩ := ψ_iteratedDeriv_bound k
    exact ⟨M,hM,fun x => by simpa [g,Real.norm_eq_abs] using h x⟩
  have hd (k : ℕ) (x : ℝ) : HasDerivAt (g k) (g (k+1) x) x := by
    have hc : ContDiff ℝ (k+1) ψ := ψ_contDiff.of_le (by simp)
    have hf : Differentiable ℝ (iteratedDeriv k ψ) := hc.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
    simpa only [g,iteratedDeriv_succ] using (hf x).hasDerivAt.ofReal_comp
  obtain ⟨M,hM,hmax⟩ := jet_bound g hg m 0
  refine ⟨(L : ℝ)*((L : ℝ)^m*M)+1,by positivity,?_⟩
  intro a b u β t ht hu hβ ha hm
  let shifted := fun k : ℕ => fun y : ℝ => g k (b+y)
  have hs (k : ℕ) (y : ℝ) : HasDerivAt (shifted k) (shifted (k+1) y) y := by
    have hlin : HasDerivAt (fun r : ℝ => b+r) 1 y := (hasDerivAt_id' y).const_add b
    simpa only [shifted,Function.comp_def,one_smul] using (hd k _).scomp y hlin
  have hjet := moment_bound L m a (fun n => jet shifted u β n 0)
    (fun n x => jet_deriv shifted hs u β n 0 x) 0 t M ht hM
  have htop : ∀ y, ‖jet shifted u β m 0 y‖ ≤ M := by
    intro y
    exact hmax b u β hu hβ y
  have hfinal := hjet htop ha hm
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg ht m))
  simpa only [jet,shifted,g,iteratedDeriv_zero,zero_add] using hfinal

open GM03Window

private theorem packet_decay (L m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (p : ℕ → ℝ) (ω W : ℝ), 0 < W →
      (∀ l, |p l| ≤ 1) →
      (∀ z : ℂ, z = Complex.exp ((ω : ℂ)*Complex.I) ∨
        z = Complex.exp (-((ω : ℂ)*Complex.I)) →
        ∀ q < m, ∑ l ∈ range L, ((p l : ℂ)*z^l)*(l : ℂ)^q = 0) →
      ∀ (x u β : ℝ) (j : ℕ → ℕ) (w : ℕ → ℂ) (c : ℂ),
      (u = 1 ∨ u = -1) → |β*W| ≤ 1 → ‖c‖ = 1 →
      (∀ l < L, (j l : ℝ) = x + u*l) →
      (∀ l < L, p l ≠ 0 → w l = c * E (β*l)) →
      ‖∑ l ∈ range L, (p l : ℂ)*packet W ω (j l)*w l‖ ≤ B*(W⁻¹)^m := by
  obtain ⟨B,hB,short⟩ := uniform_short L m
  refine ⟨B,hB,?_⟩
  intro p ω W hW hp hm x u β j w c hu hβ hc hj hw
  let f := fun l : ℕ => (ψ (x/W + u*(l*W⁻¹)) : ℂ)*E (β*W*(l*W⁻¹))
  let S := fun z : ℂ => ∑ l ∈ range L, ((p l : ℂ)*z^l)*f l
  have hS (v : ℝ) (hv : v = 1 ∨ v = -1) : ‖S (E (ω*v))‖ ≤ B*(W⁻¹)^m := by
    have hroot : E (ω*v) = Complex.exp ((ω : ℂ)*Complex.I) ∨
        E (ω*v) = Complex.exp (-((ω : ℂ)*Complex.I)) := by
      rcases hv with rfl | rfl
      · left; simp [E,mul_comm]
      · right; simp [E,mul_comm]
    have hu' : |u| ≤ 1 := by rcases hu with rfl | rfl <;> norm_num
    refine short (fun l => (p l : ℂ)*E (ω*v)^l) (x/W) u (β*W) W⁻¹
      (by positivity) hu' hβ ?_ (hm _ hroot)
    intro l _
    simpa only [norm_mul,norm_pow,norm_E,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs] using hp l
  have he (v : ℝ) (l : ℕ) : E (ω*v)^l = E (ω*v*l) := by
    unfold E
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have eq : (∑ l ∈ range L, (p l : ℂ)*packet W ω (j l)*w l) =
      c * (E (ω*x)*S (E (ω*u)) + E (-(ω*x))*S (E (ω*(-u)))) / 2 := by
    unfold S
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
    refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.mp hl
    by_cases h : p l = 0
    · simp [h]
    rw [hw l hl' h,packet_split,hj l hl',he,he]
    have hx : (x+u*l)/W = x/W+u*(l*W⁻¹) := by ring
    have hy : β*W*(l*W⁻¹) = β*l := by field_simp
    unfold f
    rw [hx,hy,show ω*(x+u*l) = ω*x+ω*u*l by ring,
      show -(ω*x+ω*u*l) = -(ω*x)+ω*(-u)*l by ring,E_add,E_add]
    ring
  have hun : -u = 1 ∨ -u = -1 := by rcases hu with rfl | rfl <;> simp
  rw [eq,norm_div,norm_mul,hc,one_mul,show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_E,norm_E,one_mul,one_mul]
  linarith only [hS u hu,hS (-u) hun]

private theorem readings (L m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (T : ℕ) (p : ℕ → ℝ) (ω W : ℝ),
      0 < W → 4*(L : ℝ) ≤ W → 8*W^2 ≤ (T : ℝ) → 1 ≤ W →
      (∀ l, |p l| ≤ 1) → (∀ l, p l ≠ 0 → Even l) →
      (∀ z : ℂ, z = Complex.exp ((ω : ℂ)*Complex.I) ∨
        z = Complex.exp (-((ω : ℂ)*Complex.I)) →
        ∀ q < m, ∑ l ∈ range L, ((p l : ℂ)*z^l)*(l : ℂ)^q = 0) →
      ∀ r : ℕ, r ≤ 1 → ∀ h < T,
        ‖∑ l ∈ range L, (p l : ℂ)*packet W ω (l+h)*phase T r h l‖ ≤ B*(W⁻¹)^m ∧
        ‖∑ l ∈ range L, (p l : ℂ)*packet W ω (T-h-1-l)*phase T r h (T-h-1-l : ℕ)‖ ≤ B*(W⁻¹)^m := by
  obtain ⟨B,hB,hdec⟩ := packet_decay L m
  refine ⟨B,hB,?_⟩
  intro T p ω W hW hL hscale hW1 hp he hm r hr h hh
  have ht : 0 < T := by omega
  have ht' : 0 < (T : ℝ) := by exact_mod_cast ht
  have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have bound (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 2*W) :
      |Real.pi*r*y/T*W| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_mul_eq_mul_div,div_le_iff₀ ht',one_mul]
    have hpi : Real.pi * r ≤ 4 := (mul_le_of_le_one_right Real.pi_pos.le hr').trans Real.pi_lt_four.le
    calc
      _ ≤ 4*(2*W)*W := mul_le_mul_of_nonneg_right (mul_le_mul hpi hy' hy (by norm_num)) hW.le
      _ = 8*W^2 := by ring
      _ ≤ _ := hscale
  have zero_hi (i : ℕ) (hi : 51/100*W ≤ (i : ℝ)) : packet W ω i = 0 := by
    unfold packet
    rw [ψ_eq_zero_of_ge ((le_div_iff₀ hW).mpr hi),zero_mul]
  have zero_lo (i : ℕ) (hi : (i : ℝ) ≤ 49/100*W) : packet W ω i = 0 := by
    unfold packet
    rw [ψ_eq_zero_of_le ((div_le_iff₀ hW).mpr hi),zero_mul]
  have hnn : 0 ≤ B*(W⁻¹)^m := by positivity
  specialize hdec p ω W hW hp hm
  constructor
  · by_cases hsmall : (h : ℝ) ≤ 2*W
    · apply hdec h 1 (Real.pi*r*h/T) (fun l => l+h) (fun l => phase T r h l)
        (phase T r h 0) (Or.inl rfl) (bound _ (by positivity) hsmall) (norm_E _)
      · intro l _
        push_cast
        ring
      · intro l _ _
        exact phase_left T r h l
    · rw [sum_eq_zero]
      · simpa only [norm_zero] using hnn
      intro l _
      have hl : 51/100*W ≤ ((l+h : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) l]
      rw [zero_hi _ hl,Complex.ofReal_zero,mul_zero,zero_mul]
  · let n := T-h-1
    have hn : (n : ℝ)+1 = (T : ℝ)-h := by
      have hnat : n+1+h = T := by unfold n; omega
      have hc : (n : ℝ)+1+h = T := by exact_mod_cast hnat
      linarith
    by_cases hlow : n < L
    · rw [sum_eq_zero]
      · simpa only [norm_zero] using hnn
      intro l _
      have hlt : ((n-l : ℕ) : ℝ) ≤ L := by exact_mod_cast (show n-l ≤ L by omega)
      rw [zero_lo (n-l) (by linarith),Complex.ofReal_zero,mul_zero,zero_mul]
    by_cases hsmall : (T : ℝ)-h ≤ 2*W
    · apply hdec n (-1) (Real.pi*r*((T : ℝ)-h)/T) (fun l => n-l)
        (fun l => phase T r h (n-l : ℕ)) (phase T r h n) (Or.inr rfl)
        (bound _ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hsmall) (norm_E _)
      · intro l hl
        rw [Nat.cast_sub (show l ≤ n by omega)]
        ring
      · intro l hl hpl
        rw [Nat.cast_sub (show l ≤ n by omega)]
        exact phase_right T r h l ht (he l hpl) n
    · rw [sum_eq_zero]
      · simpa only [norm_zero] using hnn
      intro l hl
      have hl' := mem_range.mp hl
      have hlr : (l : ℝ) < L := by exact_mod_cast hl'
      have hlt : 51/100*W ≤ ((n-l : ℕ) : ℝ) := by
        rw [Nat.cast_sub (show l ≤ n by omega)]
        linarith
      rw [zero_hi (n-l) hlt,Complex.ofReal_zero,mul_zero,zero_mul]

end GM03Decay

namespace GM03Resonance
open Finset Conjectures.TriangleLogSaving.Mbr15Proof GM03Window

private theorem mass_lower (T : ℕ) (W : ℝ) (hw : 100000 ≤ W) (ht : W ≤ T) :
    W/50000 ≤ ∑ k ∈ range T, ψ ((k : ℝ)/W) := by
  have hw' : 0 < W := by linarith
  let a := ⌈W/2⌉₊
  let b := ⌊W/2 + W/20000⌋₊
  have ha : W/2 ≤ (a : ℝ) := Nat.le_ceil _
  have ha' : (a : ℝ) < W/2+1 := Nat.ceil_lt_add_one (by positivity)
  have hb : (b : ℝ) ≤ W/2+W/20000 := Nat.floor_le (by positivity)
  have hb' : W/2+W/20000 < (b : ℝ)+1 := Nat.lt_floor_add_one _
  have hab : a ≤ b := by exact_mod_cast (show (a : ℝ) ≤ b by linarith)
  have hbt : b ≤ T := by exact_mod_cast (show (b : ℝ) ≤ T by linarith)
  have hsub : Ico a b ⊆ range T := by
    intro i hi
    exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le hbt)
  calc
    _ ≤ ((b-a : ℕ) : ℝ) := by rw [Nat.cast_sub hab]; linarith
    _ = ∑ _k ∈ Ico a b, (1 : ℝ) := by simp
    _ = ∑ k ∈ Ico a b, ψ ((k : ℝ)/W) := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hl,hr⟩ := mem_Ico.mp hk
      have hl' : (a : ℝ) ≤ k := by exact_mod_cast hl
      have hr' : (k : ℝ) < b := by exact_mod_cast hr
      symm
      apply ψ_eq_one
      · rw [le_div_iff₀ hw']; linarith
      · rw [div_le_iff₀ hw']; linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ψ_nonneg _)

noncomputable def osc (T : ℕ) (W θ : ℝ) :=
  ∑ k ∈ range T, (ψ ((k : ℝ)/W) : ℂ)*E (θ*k)

private theorem split (T : ℕ) (W ω θ : ℝ) :
    (∑ k ∈ range T, (packet W ω k : ℂ)*E (θ*k)) =
      (osc T W (θ+ω) + osc T W (θ-ω))/2 := by
  unfold osc
  rw [← sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [packet_split,add_mul θ ω,sub_mul θ ω,sub_eq_add_neg,E_add,E_add]
  ring

private theorem resonant (T : ℕ) (W ω : ℝ) (hw : 100000 ≤ W) (ht : W ≤ T)
    (h : ‖osc T W (2*ω)‖ ≤ W/100000) :
    W/200000 ≤ ‖∑ k ∈ range T, (packet W ω k : ℂ)*E (ω*k)‖ := by
  have hz : osc T W 0 = ((∑ k ∈ range T, ψ ((k : ℝ)/W) : ℝ) : ℂ) := by
    simp [osc,E_zero]
  have hm := mass_lower T W hw ht
  have h0 : W/50000 ≤ ‖osc T W 0‖ := by
    rw [hz,Complex.norm_real,Real.norm_eq_abs]
    exact hm.trans (le_abs_self _)
  have htri := norm_sub_norm_le (osc T W 0) (-(osc T W (2*ω)))
  rw [sub_neg_eq_add,norm_neg,add_comm (osc T W 0)] at htri
  rw [split,← two_mul,sub_self,norm_div,show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  linarith only [htri,h0,h]

private theorem abel (N : ℕ) (a : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (ha : a 0 = 0) (hb : a N = 0) (B : ℝ)
    (hd : ∀ k < N, ‖a (k+1) - a k‖ ≤ B) :
    ‖1-z‖ * ‖∑ k ∈ range N, a k*z^k‖ ≤ (N : ℝ)*B := by
  have ht := sum_range_sub (fun k => a k*z^k) N
  simp only [hb,ha,zero_mul,sub_zero] at ht
  have he : (1-z)*(∑ k ∈ range N, a k*z^k) =
      ∑ k ∈ range N, (a (k+1)-a k)*z^(k+1) := by
    rw [Finset.mul_sum]
    calc
      _ = (∑ k ∈ range N, (a (k+1)-a k)*z^(k+1)) -
          ∑ k ∈ range N, (a (k+1)*z^(k+1) - a k*z^k) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [pow_succ]
        ring
      _ = _ := by rw [ht,sub_zero]
  rw [← norm_mul,he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ range N, B := by
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul,norm_pow,hz,one_pow,mul_one]
      exact hd k (mem_range.mp hk)
    _ = _ := by simp

private theorem osc_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ (T : ℕ) (W θ : ℝ),
    1 ≤ W → W ≤ T → ‖1-E θ‖ * ‖osc T W θ‖ ≤ M := by
  obtain ⟨M,hM,hder⟩ := ψ_iteratedDeriv_bound 1
  refine ⟨2*M,by positivity,?_⟩
  intro T W θ hw ht
  let N := ⌈W⌉₊
  let a := fun k : ℕ => (ψ ((k : ℝ)/W) : ℂ)
  have hW : 0 < W := by linarith
  have hn : W ≤ N := Nat.le_ceil _
  have hn' : (N : ℝ) < W+1 := Nat.ceil_lt_add_one hW.le
  have hnt : N ≤ T := Nat.ceil_le.mpr ht
  have hz (k : ℕ) (hk : N ≤ k) : a k = 0 := by
    have hkr : (N : ℝ) ≤ k := by exact_mod_cast hk
    have h : 51/100 ≤ (k : ℝ)/W := by rw [le_div_iff₀ hW]; linarith
    simp only [a,ψ_eq_zero_of_ge h,Complex.ofReal_zero]
  have h0 : a 0 = 0 := by
    simp only [a,Nat.cast_zero,zero_div,ψ_eq_zero_of_le (x := 0) (by norm_num),Complex.ofReal_zero]
  have he : osc T W θ = ∑ k ∈ range N, a k*E θ^k := by
    unfold osc
    calc
      _ = ∑ k ∈ range T, a k*E θ^k := by
        refine sum_congr rfl fun k _ => ?_
        have hh : E θ^k = E (θ*k) := by
          unfold E
          rw [← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hh]
      _ = _ := by
        symm
        apply sum_subset (range_mono hnt)
        intro k _ hk
        rw [hz k (le_of_not_gt (fun h => hk (mem_range.mpr h))), zero_mul]
  have hd (k : ℕ) (_hk : k < N) : ‖a (k+1)-a k‖ ≤ M/W := by
    have hc : Differentiable ℝ ψ := ψ_contDiff.differentiable (by simp)
    have hd' (x : ℝ) (_hx : x ∈ Set.univ) : ‖deriv ψ x‖ ≤ M := by
      simpa only [iteratedDeriv_one,Real.norm_eq_abs] using hder x
    have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hc y).hasDerivAt.hasDerivWithinAt) hd'
      (Set.mem_univ ((k : ℝ)/W)) (Set.mem_univ (((k+1 : ℕ) : ℝ)/W))
    unfold a
    rw [← Complex.ofReal_sub, Complex.norm_real]
    apply h.trans
    rw [Real.norm_eq_abs, Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left,
      abs_of_pos (by positivity : 0 < 1/W)]
    exact le_of_eq (by ring)
  rw [he]
  apply (abel N a (E θ) (norm_E _) h0 (hz N le_rfl) (M/W) hd).trans
  rw [← mul_div_assoc,div_le_iff₀ hW]
  nlinarith [mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ 2*W by linarith) hM]

private theorem local_error (T : ℕ) (W ω ε : ℝ) (hw : 1 ≤ W) (ht : W ≤ T)
    (hε : 0 ≤ ε) (f : ℕ → ℂ) (hf : ∀ k : ℕ, (k : ℝ) < W → ‖f k‖ ≤ ε) :
    ∑ k ∈ range T, ‖(packet W ω k : ℂ)*f k‖ ≤ 2*W*ε := by
  let N := ⌈W⌉₊
  have hN : N ≤ T := Nat.ceil_le.mpr ht
  have hp : 0 < W := by linarith
  calc
    _ = ∑ k ∈ range N, ‖(packet W ω k : ℂ)*f k‖ := by
      symm
      apply sum_subset (range_mono hN)
      intro k _ hk
      have hk' : N ≤ k := le_of_not_gt (fun h => hk (mem_range.mpr h))
      have hkw : W ≤ (k : ℝ) := Nat.ceil_le.mp hk'
      have hzero := ψ_eq_zero_of_ge (x := (k : ℝ)/W) ((le_div_iff₀ hp).mpr (by linarith))
      simp [packet,hzero]
    _ ≤ ∑ _k ∈ range N, ε := by
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_left (norm_nonneg _) (packet_bound _ _ _)).trans
      apply hf
      by_contra! h
      exact (not_le_of_gt (mem_range.mp hk)) (Nat.ceil_le.mpr h)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have h : (N : ℝ) < W+1 := Nat.ceil_lt_add_one hp.le
      exact mul_le_mul_of_nonneg_right (by linarith) hε

end GM03Resonance

private theorem gm03_entropy (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    |(y*Real.log y-y) - (x*Real.log x-x) - Real.log x*(y-x)| ≤ (y-x)^2/x := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hu := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at hl
  rw [Real.log_div hy.ne' hx.ne'] at hu
  have hl' := mul_le_mul_of_nonneg_left hl hy.le
  have hu' := mul_le_mul_of_nonneg_left hu hy.le
  rw [mul_sub y (x/y) 1, mul_div_cancel₀ _ hy.ne', mul_one] at hl'
  have hnn : 0 ≤ (y-x)^2/x := div_nonneg (sq_nonneg _) hx.le
  rw [abs_le]
  constructor
  · linarith only [hl',hnn]
  · calc
      _ ≤ y*(y/x-1) - y + x := by linarith only [hu']
      _ = _ := by field_simp; ring

namespace GM03Model
noncomputable def entropy (x : ℝ) := x*Real.log x-x
noncomputable def angle (t x y : ℝ) := entropy x + entropy y - entropy (x+y) + t*(x+y)

private theorem linear_error (t x y u v T W : ℝ) (ht : 0 < T)
    (hx : T ≤ x) (hy : T ≤ y) (hu : T ≤ u) (hv : T ≤ v)
    (h₁ : |u-x| ≤ W) (h₂ : |v-y| ≤ W) :
    |angle t u v - (angle t x y + (t+Real.log x-Real.log (x+y))*(u-x) +
      (t+Real.log y-Real.log (x+y))*(v-y))| ≤ 6*W^2/T := by
  have one (a b d : ℝ) (ha : T ≤ a) (hb : T ≤ b) (hd : |b-a| ≤ d) :
      |entropy b - entropy a - Real.log a*(b-a)| ≤ d^2/T := by
    apply (gm03_entropy a b (ht.trans_le ha) (ht.trans_le hb)).trans
    refine (div_le_div_of_nonneg_right ?_ (ht.trans_le ha).le).trans
      (div_le_div_of_nonneg_left (sq_nonneg d) ht ha)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hsum : |u+v-(x+y)| ≤ 2*W := by
    rw [show u+v-(x+y) = (u-x)+(v-y) by ring,two_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have h₃ := one x u W hx hu h₁
  have h₄ := one y v W hy hv h₂
  have h₅ := one (x+y) (u+v) (2*W) (by linarith) (by linarith) hsum
  rw [show (2*W)^2/T = 4*(W^2/T) by ring] at h₅
  rw [show 6*W^2/T = 6*(W^2/T) by ring]
  rw [abs_le] at h₃ h₄ h₅ ⊢
  unfold angle
  constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]

open SignedSaddle Conjectures.TriangleLogSaving.Mbr15Proof

noncomputable def raw (t x y : ℝ) :=
  let ρ := fun v : ℝ => (1/2 : ℂ)+(v : ℂ)*Complex.I
  Complex.Gamma (ρ x)*Complex.Gamma (ρ y)*E ((x+y)*t)/Complex.Gamma (1+ρ x+ρ y)

private theorem stirling {T x y : ℝ} (t : ℝ) (hT : 100 ≤ T) (hx : T ≤ x) (hy : T ≤ y) :
    ‖raw t x y - (amp x y : ℂ)*E (angle t x y - 3*Real.pi/4)‖ ≤ 132/T*amp x y := by
  let s := (x+y)*(t-Real.log 2)
  have hraw : raw t x y = gammaKernel x y * E s := by
    have he : E ((x+y)*t) = E ((x+y)*Real.log 2)*E s := by
      rw [← E_add]
      unfold s
      congr 1
      ring
    have hd : 1+((1/2 : ℂ)+(x : ℂ)*Complex.I)+((1/2 : ℂ)+(y : ℂ)*Complex.I) =
        AM103.argZ 2 (x+y) := by unfold AM103.argZ; push_cast; ring
    unfold raw gammaKernel
    dsimp only
    rw [hd,he]
    unfold AM103.argZ E
    push_cast
    ring
  have hangle : angle t x y - 3*Real.pi/4 = SignedSaddle.phase x y - 3*Real.pi/4 + s := by
    unfold angle entropy SignedSaddle.phase AM103.ent AM103.q s
    rw [div_one,one_add_one_eq_two]
    ring
  have hmod : (amp x y : ℂ)*E (angle t x y - 3*Real.pi/4) = model x y * E s := by
    rw [hangle,E_add,← mul_assoc]
    unfold model E
    push_cast
    rfl
  rw [hraw,hmod,← sub_mul,norm_mul,norm_E,mul_one]
  exact gamma_model_error hT hx hy

private theorem amp_move {T x y v : ℝ} (ht : 0 < T) (hx : T ≤ x) (hy : T ≤ y) (hv : T ≤ v) :
    |amp x v - amp x y| ≤ (5/(T*Real.sqrt T)/T)*|v-y| := by
  have hd (z : ℝ) (hz : z ∈ Set.Ici T) : HasDerivWithinAt (amp x) (ampDeriv x z) (Set.Ici T) z := by
    have hz' : T ≤ z := hz
    exact (amp_deriv (by linarith : 0 < x+z)).hasDerivWithinAt
  have hb (z : ℝ) (hz : z ∈ Set.Ici T) : ‖ampDeriv x z‖ ≤ 5/(T*Real.sqrt T)/T := by
    have hz' : T ≤ z := hz
    obtain ⟨hn,ha⟩ := amp_bound ht hx hz'
    have hpos : 0 < x+z := by linarith
    rw [ampDeriv, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_nonneg hn, abs_of_pos hpos, abs_of_pos (by norm_num : (0 : ℝ) < 3/2)]
    have hnum : 3/2*amp x z ≤ 5/(T*Real.sqrt T) := by
      have h := (le_div_iff₀ (by positivity : 0 < T*Real.sqrt T)).mp ha
      rw [le_div_iff₀ (by positivity : 0 < T*Real.sqrt T)]
      linarith only [h]
    exact (div_le_div_of_nonneg_right hnum hpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) ht (by linarith))
  have hm := (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show y ∈ Set.Ici T from hy) (show v ∈ Set.Ici T from hv)
  simpa only [Real.norm_eq_abs] using hm

noncomputable def base (t x y : ℝ) := (amp x y : ℂ)*E (angle t x y - 3*Real.pi/4)

private theorem near {T x y u v W : ℝ} (t : ℝ) (ht : 100 ≤ T) (hw : 1 ≤ W)
    (hx : T ≤ x) (hy : T ≤ y) (hu : T ≤ u) (hv : T ≤ v)
    (h₁ : |u-x| ≤ W) (h₂ : |v-y| ≤ W) :
    ‖raw t u v - base t x y * E ((t+Real.log x-Real.log (x+y))*(u-x) +
      (t+Real.log y-Real.log (x+y))*(v-y))‖ ≤ (500*W^2/T)*(1/(T*Real.sqrt T)) := by
  have ht' : 0 < T := by linarith
  let B := 1/(T*Real.sqrt T)
  let C := 5/(T*Real.sqrt T)/T
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hsym (a b : ℝ) : amp a b = amp b a := by unfold amp; rw [add_comm a b]
  have hmove : |amp u v - amp x y| ≤ C*W+C*W := by
    apply (abs_sub_le (amp u v) (amp u y) (amp x y)).trans
    refine add_le_add ((amp_move ht' hu hy hv).trans (mul_le_mul_of_nonneg_left h₂ hC)) ?_
    rw [hsym u y,hsym x y]
    exact (amp_move ht' hy hx hu).trans (mul_le_mul_of_nonneg_left h₁ hC)
  let d := (t+Real.log x-Real.log (x+y))*(u-x) + (t+Real.log y-Real.log (x+y))*(v-y)
  let q := angle t u v - 3*Real.pi/4
  let r := angle t x y - 3*Real.pi/4 + d
  have hqr : ‖E q - E r‖ ≤ 6*W^2/T := by
    apply (norm_E_sub_E_le q r).trans
    have he : q-r = angle t u v - (angle t x y + (t+Real.log x-Real.log (x+y))*(u-x) +
        (t+Real.log y-Real.log (x+y))*(v-y)) := by unfold q r d; ring
    rw [he]
    exact linear_error t x y u v T W ht' hx hy hu hv h₁ h₂
  have hbase : base t x y * E d = (amp x y : ℂ)*E r := by
    unfold base r
    rw [E_add (angle t x y - 3*Real.pi/4) d, mul_assoc]
  have ha : amp u v ≤ 3*B := by simpa [B,div_eq_mul_inv] using (amp_bound ht' hu hv).2
  have hb : amp x y ≤ 3*B := by simpa [B,div_eq_mul_inv] using (amp_bound ht' hx hy).2
  have hst := (stirling t ht hu hv).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [hbase]
  have tri (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  apply (tri _ ((amp u v : ℂ)*E q) _).trans
  apply (add_le_add hst (tri _ ((amp x y : ℂ)*E q) _)).trans
  rw [← sub_mul, norm_mul, norm_E, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (amp_bound ht' hx hy).1]
  have hprod := mul_le_mul hb hqr (norm_nonneg _) (by positivity)
  apply (add_le_add le_rfl (add_le_add hmove hprod)).trans
  have haux : 132*3 + (5*W+5*W) + 3*6*W^2 ≤ 500*W^2 := by nlinarith
  have hf := mul_le_mul_of_nonneg_right haux (div_nonneg hB ht'.le)
  unfold C B
  unfold B at hf
  convert hf using 1 <;> ring

private theorem endpoint (T W t ε : ℝ) (hT : 100 ≤ T) (hW : 1 ≤ W)
    (hsmall : 1000*W^2/T ≤ ε) :
    ∃ R : ℂ, (1/(T*Real.sqrt T))/10 ≤ ‖R‖ ∧
      ∀ l : ℝ, 0 ≤ l → l+1 ≤ W → l+1 ≤ T → ∃ A : ℂ, ‖A‖ ≤ 2*(1/(T*Real.sqrt T)) ∧
      ∀ k : ℝ, 0 ≤ k → k ≤ W →
        ‖(raw t (T+l) (T+k)+raw t (2*T-1-l) (T+k)) -
          (A*E ((t-Real.log 2)*k) + R*E (-(t-Real.log 3+Real.log 2)*l)*E ((t-Real.log 3)*k))‖ ≤
          ε*(1/(T*Real.sqrt T)) := by
  have ht : 0 < T := by linarith
  have hπ : 2 ≤ Real.sqrt (2*Real.pi) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi),Real.pi_gt_three,Real.sqrt_nonneg (2*Real.pi)]
  have hπ' : Real.sqrt (2*Real.pi) ≤ 3 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi),Real.pi_lt_four]
  have hn (x y : ℝ) (hx : T ≤ x) (hy : T ≤ y) : ‖base t x y‖ = amp x y := by
    rw [base,norm_mul,norm_E,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (amp_bound ht hx hy).1]
  let μ := t-Real.log 3+Real.log 2
  refine ⟨base t (2*T) T * E (-μ),?_,?_⟩
  · rw [norm_mul,norm_E,mul_one,hn _ _ (by linarith) le_rfl,amp]
    have hs : Real.sqrt (2*T+T) ≤ 2*Real.sqrt T := by
      have h := Real.sqrt_le_sqrt (show 2*T+T ≤ 4*T by linarith)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num] at h
      exact h
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*T+T by positivity)
    have h' := mul_le_mul_of_nonneg_right hπ (show 0 ≤ T*Real.sqrt T*10 by positivity)
    linarith [show 0 ≤ T*Real.sqrt T by positivity]
  intro l hl hlw hlt
  refine ⟨base t T T * E ((t-Real.log 2)*l),?_,?_⟩
  · rw [norm_mul,norm_E,mul_one,hn _ _ le_rfl le_rfl,amp,← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show T ≤ T+T by linarith)) ht.le
    have h' := mul_le_mul_of_nonneg_right hπ' (show 0 ≤ T*Real.sqrt T by positivity)
    linarith [show 0 ≤ T*Real.sqrt T by positivity]
  intro k hk hkw
  have hleft := near (x:=T) (y:=T) (u:=T+l) (v:=T+k) t hT hW le_rfl le_rfl
    (by linarith) (by linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have hright := near (x:=2*T) (y:=T) (u:=2*T-1-l) (v:=T+k) t hT hW (by linarith) le_rfl
    (by linarith) (by linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have h2 : Real.log (T+T) = Real.log 2 + Real.log T := by rw [← two_mul,Real.log_mul (by norm_num) ht.ne']
  have h3 : Real.log (2*T+T) = Real.log 3 + Real.log T := by
    rw [show 2*T+T = 3*T by ring,Real.log_mul (by norm_num) ht.ne']
  rw [h2] at hleft
  rw [h3,Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ht.ne'] at hright
  have hll : base t T T * E ((t-Real.log 2)*l) * E ((t-Real.log 2)*k) =
      base t T T * E ((t+Real.log T-(Real.log 2+Real.log T))*(T+l-T) +
        (t+Real.log T-(Real.log 2+Real.log T))*(T+k-T)) := by
    rw [mul_assoc,← E_add]; congr 2; ring
  have hrr : base t (2*T) T * E (-μ) * E (-(t-Real.log 3+Real.log 2)*l)*E ((t-Real.log 3)*k) =
      base t (2*T) T * E ((t+(Real.log 2+Real.log T)-(Real.log 3+Real.log T))*(2*T-1-l-2*T) +
        (t+Real.log T-(Real.log 3+Real.log T))*(T+k-T)) := by
    rw [mul_assoc,mul_assoc,← E_add,← E_add]; unfold μ; congr 2; ring
  rw [hll,hrr,add_sub_add_comm]
  apply (norm_add_le _ _).trans
  apply (add_le_add hleft hright).trans
  have h := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 1/(T*Real.sqrt T) by positivity)
  convert h using 1 <;> ring

end GM03Model

namespace GM03Primes
open Filter Topology Finset Conjectures.TriangleLogSaving.Mbr15Proof

private theorem select (X : ℝ) : ∃ T : ℕ, X ≤ (T : ℝ) ∧ Nat.Prime T ∧
    ∃ (θ : ℝ) (n : ℕ), θ ∈ Set.Icc (13/10 : ℝ) (7/3) ∧
    3*Real.log T - Real.log 3 = θ + n*(2*Real.pi) := by
  obtain ⟨N,hN,hP⟩ := Pf10.prime_interval_ge
  let H := max (max (N : ℝ) (2*X)) 1000
  have hH : 1000 ≤ H := le_max_right _ _
  have hHN : (N : ℝ) ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hHX : 2*X ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (3*H)
  let y := (23/10 + Real.log 3 + (n : ℝ)*(2*Real.pi))/3
  let Y := Real.exp y
  have hY : H ≤ Y := by
    have hπ := mul_le_mul_of_nonneg_left Real.pi_gt_three.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hl := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hy := Real.add_one_le_exp y
    change H ≤ Real.exp y
    unfold y at hy
    linarith
  have hy : 0 < Y := Real.exp_pos _
  let M := ⌈Y⌉₊
  have hm : Y ≤ M := Nat.le_ceil _
  have hm' : (M : ℝ) < Y+1 := Nat.ceil_lt_add_one hy.le
  have hnm : N ≤ M := by exact_mod_cast hHN.trans (hY.trans hm)
  have hlog := Real.log_pos (show (1 : ℝ) < M by linarith)
  have hcard := (hP M hnm).1
  have hcard' : 0 < (((Ioc (3*M/4) M).filter Nat.Prime).card : ℝ) :=
    lt_of_lt_of_le (div_pos (by linarith : (0 : ℝ) < M) (mul_pos (by norm_num) hlog)) hcard
  obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0 < ((Ioc (3*M/4) M).filter Nat.Prime).card by exact_mod_cast hcard')
  obtain ⟨hT,hp⟩ := mem_filter.mp hT
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hT
  have hlo : 3*(M : ℝ) < 4*T := by exact_mod_cast (show 3*M < 4*T by omega)
  have hhi : (T : ℝ) ≤ M := by exact_mod_cast hu
  have ht : (0 : ℝ) < T := by exact_mod_cast hp.pos
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hy ht)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos ht hy)
  rw [Real.log_div hy.ne' ht.ne',show Real.log Y = y from Real.log_exp y] at h₁
  rw [Real.log_div ht.ne' hy.ne',show Real.log Y = y from Real.log_exp y] at h₂
  have ha : Y/T ≤ 4/3 := (div_le_iff₀ ht).mpr (by linarith)
  have hb : (T : ℝ)/Y ≤ 101/100 := (div_le_iff₀ hy).mpr (by linarith)
  refine ⟨T,by linarith,hp,3*Real.log T - Real.log 3 - n*(2*Real.pi),n,?_,by ring⟩
  unfold y at h₁ h₂
  constructor <;> linarith

private theorem cluster : ∃ θ : ℝ, θ ∈ Set.Icc (13/10 : ℝ) (7/3) ∧
    ∀ U : Set ℝ, IsOpen U → θ ∈ U → ∀ X : ℝ, ∃ T : ℕ, X ≤ (T : ℝ) ∧ Nat.Prime T ∧
      ∃ (φ : ℝ) (n : ℕ), φ ∈ U ∧ 3*Real.log T - Real.log 3 = φ + n*(2*Real.pi) := by
  have h (j : ℕ) := select (j : ℝ)
  choose T hT hp θ n hθ he using h
  obtain ⟨a,ha,g,hg,hlim⟩ := isCompact_Icc.tendsto_subseq hθ
  refine ⟨a,ha,?_⟩
  intro U hu hmem X
  obtain ⟨N,hN⟩ := exists_nat_gt X
  obtain ⟨j,hj,hj'⟩ := ((hlim.eventually (hu.mem_nhds hmem)).and (eventually_ge_atTop N)).exists
  have hx : (N : ℝ) ≤ (g j : ℝ) := by exact_mod_cast hj'.trans (hg.id_le j)
  exact ⟨T (g j),hN.le.trans (hx.trans (hT _)),hp _,θ (g j),n (g j),hj,he _⟩

private theorem not_one {x : ℝ} (hx : 0 < x) (hy : x < 2*Real.pi) : E x ≠ 1 := by
  intro he
  unfold E at he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have h := congrArg Complex.im hn
  simp [Complex.mul_im,Complex.mul_re] at h
  have hπ := Real.pi_pos
  rcases le_or_gt n 0 with h₁ | h₁
  · have h₂ : (n : ℝ) ≤ 0 := by exact_mod_cast h₁
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h₂ hπ.le]
  · have h₂ : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_right h₂ hπ.le]

private theorem nonzero (θ : ℝ) (hθ : θ ∈ Set.Icc (13/10 : ℝ) (7/3)) (s : ℝ)
    (hs : s = 1 ∨ s = -1) : 0 < GM03Moments.response s
      (E θ ^ 2, E (-(θ+Real.log 2)) ^ 2) := by
  let μ := θ+Real.log 2
  have hl : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 < 0.70 := by linarith [Real.log_two_lt_d9]
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_four
  obtain ⟨hlo,hhi⟩ := hθ
  have hμ : 0 < μ := by unfold μ; linarith
  have hμ' : μ < Real.pi := by unfold μ; linarith
  have hμ2 : Real.pi < 2*μ := by unfold μ; linarith [Real.pi_lt_d2]
  have havoid (x : ℝ) (h : 0 < x) (h' : x < 2*Real.pi) : E (-x) ≠ 1 := by
    intro he
    apply not_one h h'
    simpa [he,E_zero] using (E_add x (-x)).symm
  have hb : E (-(2*μ)) ≠ 1 := havoid _ (by linarith) (by linarith)
  have hbn : E (-(2*μ)) ≠ -1 := by
    intro he
    have hpi : E Real.pi = -1 := by unfold E; rw [mul_comm,Complex.exp_pi_mul_I]
    apply havoid (2*μ-Real.pi) (by linarith) (by linarith)
    rw [show -(2*μ-Real.pi) = -(2*μ)+Real.pi by ring,E_add,he,hpi]
    norm_num
  have hdiff : E (-(2*μ)) ≠ E (-(2*θ)) := by
    intro he
    apply havoid (2*Real.log 2) (by linarith) (by linarith)
    rw [show -(2*Real.log 2) = -(2*μ)+2*θ by unfold μ; ring,E_add,he,← E_add,neg_add_cancel,E_zero]
  have hsum : E (-(2*μ)) ≠ E (2*θ) := by
    intro he
    have hh : 2*Real.pi < 2*μ+2*θ := by unfold μ; linarith [Real.pi_lt_d2]
    have hh' : 2*μ+2*θ < 4*Real.pi := by unfold μ; linarith
    apply havoid (2*μ+2*θ-2*Real.pi) (by linarith) (by linarith)
    have hper : E (2*Real.pi) = 1 := by simpa using E_two_pi_mul_int 1
    rw [show -(2*μ+2*θ-2*Real.pi) = (-(2*μ)+ -(2*θ))+2*Real.pi by ring,
      E_add,hper,mul_one,E_add,he,← E_add,add_neg_cancel,E_zero]
  have hcos : 2*((E (2*θ)).re : ℂ) = E (2*θ) + E (-(2*θ)) := by
    rw [E_neg]
    apply Complex.ext <;> simp [two_mul]
  have hprod : E (2*θ)*E (-(2*θ)) = 1 := by rw [← E_add,add_neg_cancel,E_zero]
  have hquad (z : ℂ) : z^2 - 2*((E (2*θ)).re : ℂ)*z + 1 = (z-E (2*θ))*(z-E (-(2*θ))) := by
    rw [hcos]
    linear_combination -hprod
  unfold GM03Moments.response
  change 0 < ‖((E (-μ)^2)^2 - 2*((E θ ^ 2).re : ℂ)*(E (-μ)^2)+1)*(1+(s : ℂ)*(E (-μ)^2))‖
  have hpow (x : ℝ) : E x ^ 2 = E (2*x) := by rw [sq,← E_add,two_mul]
  rw [hpow θ,hpow (-μ),mul_neg,hquad,norm_pos_iff]
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hsum) (sub_ne_zero.mpr hdiff))
  rcases hs with rfl | rfl
  · simp only [Complex.ofReal_one,one_mul]
    intro h
    exact hbn (by linear_combination h)
  · simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,← sub_eq_add_neg]
    exact sub_ne_zero.mpr hb.symm

end GM03Primes

private theorem gm03_row_error (T : ℕ) (v : ℕ → ℝ) (K U Z : ℕ → ℂ)
    (A R : ℂ) (e d : ℝ)
    (hmodel : ∑ k ∈ Finset.range T, ‖(v k : ℂ)*(K k - (A*U k + R*Z k))‖ ≤ e)
    (hosc : ‖A‖ * ‖∑ k ∈ Finset.range T, (v k : ℂ)*U k‖ ≤ d) :
    ‖(∑ k ∈ Finset.range T, (v k : ℂ)*K k) -
      R*(∑ k ∈ Finset.range T, (v k : ℂ)*Z k)‖ ≤ e+d := by
  have heq : (∑ k ∈ Finset.range T, (v k : ℂ)*K k) -
      R*(∑ k ∈ Finset.range T, (v k : ℂ)*Z k) =
      (∑ k ∈ Finset.range T, (v k : ℂ)*(K k - (A*U k + R*Z k))) +
      A*(∑ k ∈ Finset.range T, (v k : ℂ)*U k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_mul A]
  exact add_le_add ((norm_sum_le _ _).trans hmodel) hosc

private theorem gm03_rows (L : ℕ) (p : ℕ → ℝ) (row : ℕ → ℂ) (z R : ℂ)
    (η s err : ℝ) (hη : 0 < η) (herr : 0 ≤ err)
    (hp : ∀ j, |p j| ≤ 1) (hpass : η ≤ ‖∑ l ∈ Finset.range L, (p l : ℂ)*z^l‖)
    (hmain : s ≤ ‖R‖) (hsmall : 2*(L : ℝ)*err ≤ η*s)
    (hrow : ∀ l < L, ‖row l - R*z^l‖ ≤ err) :
    2*η*s ≤ ‖4 * ∑ l ∈ Finset.range L, (p l : ℂ)*row l‖ := by
  let A := ∑ l ∈ Finset.range L, (p l : ℂ)*row l
  let P := ∑ l ∈ Finset.range L, (p l : ℂ)*z^l
  have hdiff : ‖A - R*P‖ ≤ (L : ℝ)*err := by
    unfold A P
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _l ∈ Finset.range L, err := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [mul_left_comm R (p l : ℂ), ← mul_sub, norm_mul, Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hp l)).trans (hrow _ (Finset.mem_range.mp hl))
      _ = _ := by simp
  have hlarge : η*s ≤ ‖R*P‖ := by
    rw [norm_mul,mul_comm ‖R‖]
    exact (mul_le_mul_of_nonneg_left hmain hη.le).trans (mul_le_mul_of_nonneg_right hpass (norm_nonneg _))
  have ht := norm_sub_norm_le (R*P) A
  rw [norm_sub_rev] at ht
  change 2*η*s ≤ ‖(4 : ℂ)*A‖
  rw [norm_mul,show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  linarith only [hdiff,hlarge,ht,hsmall]

private theorem gm03_separate (c B C : ℝ) (hc : 0 < c) (A : ℝ)
    (m : ℕ) (hm : 4*A+2 < (m : ℝ)) :
    ∀ᶠ T : ℝ in Filter.atTop,
      C * T^A * (B * T^((-1 : ℝ) - (m : ℝ)/4)) < c * T^((-5 : ℝ)/4) := by
  let d : ℝ := -5/4 - (A + (-1 - (m : ℝ)/4))
  have hd : 0 < d := by dsimp [d]; linarith
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hd).eventually (Filter.eventually_gt_atTop (C*B/c))] with T hT h
  have h' : C * B < T^d * c := (div_lt_iff₀ hc).mp h
  have he : (-5 : ℝ)/4 = d + (A + (-1 - (m : ℝ)/4)) := by dsimp [d]; ring
  rw [he, Real.rpow_add hT, Real.rpow_add hT A]
  have hmul := mul_lt_mul_of_pos_right h' (show 0 < T^A * T^((-1 : ℝ) - (m : ℝ)/4) by positivity)
  linarith only [hmul]

theorem Conjectures.Cuts.Refutec6695775808acdd4b6d22ff1 : ¬ (open scoped Classical in
let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let e := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
let K := fun (t y z : ℝ) => Complex.Gamma (ρ y)*Complex.Gamma (ρ z)*
 e ((y+z)*t)/Complex.Gamma (1+ρ y+ρ z)
let Q := fun (T : ℕ) (a : ℕ → ℝ) =>
 ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
 (a j:ℂ)*a k*K (3*Real.log T) ((T:ℝ)+j) ((T:ℝ)+k)
∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ T : ℕ, 100 ≤ T → Nat.Prime T →
let ok := fun v : ℕ → ℝ => v 0=1 ∧ v (T-1)=1 ∧ ∀ j < T, |v j| ≤ 1
let D := fun (a : ℕ → ℝ) (r h : ℕ) =>
 (∑ j ∈ Finset.range (T-h), (a j:ℂ)*a (j+h)*
 e (Real.pi*r*(((j:ℝ)+h)^2-(j:ℝ)^2)/(2*T)))/(T:ℂ)
∀ a b, ok a → ok b → ∀ δ : ℝ, 0 < δ →
 (∀ r : ℕ, r ≤ 1 → ∀ h < T, ‖D a r h-D b r h‖ ≤ δ) →
 ‖Q T a-Q T b‖ ≤ C*(T:ℝ)^A*δ) := by
  classical
  intro hstable
  obtain ⟨A, C, _, _, hbound⟩ := hstable
  obtain ⟨m, hm⟩ := exists_nat_gt (4*A + 2)
  let E (x : ℝ) := Complex.exp (Complex.I * (x : ℂ))
  let R (y : ℝ) := (1/2 : ℂ) + (y : ℂ)*Complex.I
  let F (T : ℕ) (y z : ℝ) := Complex.Gamma (R y)*Complex.Gamma (R z)*
    E ((y+z)*(3*Real.log T))/Complex.Gamma (1+R y+R z)
  let V (T : ℕ) (a : ℕ → ℝ) := ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
    (a j : ℂ)*a k*F T ((T : ℝ)+j) ((T : ℝ)+k)
  let valid (T : ℕ) (a : ℕ → ℝ) := a 0 = 1 ∧ a (T-1) = 1 ∧ ∀ j < T, |a j| ≤ 1
  let D (T : ℕ) (a : ℕ → ℝ) (r h : ℕ) :=
    (∑ j ∈ Finset.range (T-h), (a j : ℂ)*a (j+h)*
      E (Real.pi*r*(((j : ℝ)+h)^2-(j : ℝ)^2)/(2*T)))/(T : ℂ)
  suffices ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ X : ℝ, ∃ T : ℕ,
      X ≤ (T : ℝ) ∧ 100 ≤ T ∧ Nat.Prime T ∧ ∃ a b : ℕ → ℝ,
      valid T a ∧ valid T b ∧
      (∀ r : ℕ, r ≤ 1 → ∀ h < T, ‖D T a r h - D T b r h‖ ≤
        B * (T : ℝ)^((-1 : ℝ) - (m : ℝ)/4)) ∧
      c * (T : ℝ)^((-5 : ℝ)/4) ≤ ‖V T a - V T b‖ by
    obtain ⟨c, B, hc, hB, hw⟩ := this
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (gm03_separate c B C hc A m hm)
    obtain ⟨T, hTX, hT, hp, a, b, ha, hb, hd, hv⟩ := hw X
    have ht : 0 < (T : ℝ) := by exact_mod_cast hp.pos
    have hδ : 0 < B * (T : ℝ)^((-1 : ℝ) - (m : ℝ)/4) := by positivity
    exact (not_lt_of_ge (hv.trans (hbound T hT hp a b ha hb _ hδ hd))) (hX T hTX)
  let weight (T r h j : ℕ) := E (Real.pi*r*(((j : ℝ)+h)^2-(j : ℝ)^2)/(2*T))
  let kernel (T j k : ℕ) := F T ((T : ℝ)+j) ((T : ℝ)+k)
  have symmK (T j k : ℕ) : kernel T j k = kernel T k j := by
    unfold kernel F
    rw [add_comm ((T : ℝ)+j) ((T : ℝ)+k), add_right_comm (1 : ℂ),
      mul_comm (Complex.Gamma (R ((T : ℝ)+j))) (Complex.Gamma (R ((T : ℝ)+k)))]
  suffices ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ X : ℝ, ∃ T : ℕ,
      X ≤ (T : ℝ) ∧ 100 ≤ T ∧ Nat.Prime T ∧ ∃ u v : ℕ → ℝ,
      u 0 = 1 ∧ u (T-1) = 1 ∧ v 0 = 0 ∧ v (T-1) = 0 ∧
      (∀ j < T, |u j| + |v j| ≤ 1) ∧
      (∀ r : ℕ, r ≤ 1 → ∀ h < T,
        ‖2 * (∑ j ∈ Finset.range (T-h),
          ((u j : ℂ)*v (j+h) + (v j : ℂ)*u (j+h)) * weight T r h j) / (T : ℂ)‖ ≤
        B * (T : ℝ)^((-1 : ℝ) - (m : ℝ)/4)) ∧
      c * (T : ℝ)^((-5 : ℝ)/4) ≤ ‖4 * ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
        (u j : ℂ)*v k*kernel T j k‖ by
    obtain ⟨c,B,hc,hB,hw⟩ := this
    refine ⟨c,B,hc,hB,?_⟩
    intro X
    obtain ⟨T,hX,hT,hp,u,v,hu,hu',hv,hv',hb,hd,hq⟩ := hw X
    refine ⟨T,hX,hT,hp,fun j => u j + v j,fun j => u j - v j,?_,?_,?_,?_⟩
    · exact ⟨by simp [hu,hv], by simp [hu',hv'], fun j hj => (abs_add_le _ _).trans (hb j hj)⟩
    · exact ⟨by simp [hu,hv], by simp [hu',hv'], fun j hj => (abs_sub _ _).trans (hb j hj)⟩
    · intro r hr h hh
      have e := congrArg (fun z : ℂ => ‖z‖) (gm03_lag T h u v (weight T r h))
      exact e.le.trans (hd r hr h hh)
    · have e := congrArg (fun z : ℂ => ‖z‖) (gm03_cross T u v (kernel T) (symmK T))
      exact hq.trans e.ge
  suffices ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ X : ℝ, ∃ T L : ℕ,
      X ≤ (T : ℝ) ∧ 100 ≤ T ∧ Nat.Prime T ∧ 0 < L ∧ 2*L ≤ T ∧ ∃ p v : ℕ → ℝ,
      p 0 = 1 ∧ (∀ j, L ≤ j → p j = 0) ∧ (∀ j, |p j| ≤ 1) ∧
      (∀ j, j < L ∨ T ≤ j+L → v j = 0) ∧ (∀ j, |v j| ≤ 1) ∧
      (∀ r : ℕ, r ≤ 1 → ∀ h < T,
        ‖∑ l ∈ Finset.range L, (p l : ℂ)*v (l+h)*weight T r h l‖ ≤
          B * (T : ℝ)^(-((m : ℝ)/4)) ∧
        ‖∑ l ∈ Finset.range L, (p l : ℂ)*v (T-h-1-l)*weight T r h (T-h-1-l)‖ ≤
          B * (T : ℝ)^(-((m : ℝ)/4))) ∧
      c * (T : ℝ)^((-5 : ℝ)/4) ≤ ‖4 * ∑ l ∈ Finset.range L, (p l : ℂ) *
        ∑ k ∈ Finset.range T, (v k : ℂ)*(kernel T l k + kernel T (T-1-l) k)‖ by
    obtain ⟨c,B,hc,hB,hw⟩ := this
    refine ⟨c,4*B,hc,by positivity,?_⟩
    intro X
    obtain ⟨T,L,hX,hT,ht,hl,hlT,p,v,h0,hp,hp1,hv,hv1,hread,hq⟩ := hw X
    rw [← gm03_kernel_edges T L p v (kernel T) (by omega) hp] at hq
    have hend : p (T-1) = 0 := hp _ (by omega)
    refine ⟨T,hX,hT,ht,fun j => p j + p (T-1-j),v,?_,?_,
      hv 0 (Or.inl hl),hv _ (Or.inr (by omega)),?_,?_,hq⟩
    · simp [h0,hend]
    · simp [h0,hend]
    · intro j hj
      change |p j + p (T-1-j)| + |v j| ≤ 1
      by_cases hjl : j < L
      · simpa only [hp (T-1-j) (by omega), hv j (Or.inl hjl), abs_zero, add_zero] using hp1 j
      · rw [hp j (by omega), zero_add]
        by_cases hjr : T ≤ j+L
        · rw [hv j (Or.inr hjr), abs_zero, add_zero]
          exact hp1 _
        · rw [hp (T-1-j) (by omega), abs_zero, zero_add]
          exact hv1 j
    · intro r hr h hh
      have hpos : 0 < (T : ℝ) := by exact_mod_cast ht.pos
      obtain ⟨hleft,hright⟩ := hread r hr h hh
      rw [gm03_edges T h L p v (weight T r h) hp hv hl, norm_div, norm_mul,
        Complex.norm_natCast, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      apply (div_le_iff₀ hpos).mpr
      have hsum := (norm_add_le _ _).trans (add_le_add hleft hright)
      apply (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)).trans
      have he : (T : ℝ)^((-1 : ℝ) - (m : ℝ)/4) * T = (T : ℝ)^(-((m : ℝ)/4)) := by
        rw [← Real.rpow_add_one hpos.ne']
        congr 1
        ring
      rw [mul_assoc (4*B), he]
      exact le_of_eq (by ring)
  let W (T : ℕ) := (T : ℝ)^((1 : ℝ)/4)
  let ω (T : ℕ) := 3*Real.log T - Real.log 3
  let wave (T : ℕ) := GM03Window.packet (W T) (ω T)
  suffices ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ X : ℝ, ∃ T L : ℕ,
      X ≤ (T : ℝ) ∧ 100 ≤ T ∧ Nat.Prime T ∧ 0 < L ∧
      4*(L : ℝ) ≤ W T ∧ 2*W T ≤ (T : ℝ) ∧ ∃ p : ℕ → ℝ,
      p 0 = 1 ∧ (∀ j, L ≤ j → p j = 0) ∧ (∀ j, |p j| ≤ 1) ∧
      (∀ r : ℕ, r ≤ 1 → ∀ h < T,
        ‖∑ l ∈ Finset.range L, (p l : ℂ)*wave T (l+h)*weight T r h l‖ ≤
          B * (T : ℝ)^(-((m : ℝ)/4)) ∧
        ‖∑ l ∈ Finset.range L, (p l : ℂ)*wave T (T-h-1-l)*weight T r h (T-h-1-l)‖ ≤
          B * (T : ℝ)^(-((m : ℝ)/4))) ∧
      c * (T : ℝ)^((-5 : ℝ)/4) ≤ ‖4 * ∑ l ∈ Finset.range L, (p l : ℂ) *
        ∑ k ∈ Finset.range T, (wave T k : ℂ)*(kernel T l k + kernel T (T-1-l) k)‖ by
    obtain ⟨c,B,hc,hB,hw⟩ := this
    refine ⟨c,B,hc,hB,?_⟩
    intro X
    obtain ⟨T,L,hX,hT,ht,hl,hL,hW,p,h0,hp,hp1,hr,hq⟩ := hw X
    have hL' : (0 : ℝ) < L := by exact_mod_cast hl
    have hpos : 0 < W T := by linarith
    have hlt : 2*L ≤ T := by exact_mod_cast (show 2*(L : ℝ) ≤ T by linarith)
    exact ⟨T,L,hX,hT,ht,hl,hlt,p,wave T,h0,hp,hp1,
      GM03Window.packet_zero T L (W T) (ω T) hpos hL hW,
      GM03Window.packet_bound (W T) (ω T),hr,hq⟩
  let w := fun T : ℕ => E (-(ω T + Real.log 2))
  let pair := fun T : ℕ => (Complex.exp ((ω T : ℂ)*Complex.I),w T)
  suffices ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      0 < GM03Moments.response 1 (a^2,b^2) ∧ 0 < GM03Moments.response (-1) (a^2,b^2) ∧
      ∀ (V : Set (ℂ × ℂ)), IsOpen V → (a,b) ∈ V → ∀ L : ℕ, 0 < L →
      ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ T : ℕ,
      X ≤ (T : ℝ) ∧ 100 ≤ T ∧ Nat.Prime T ∧ pair T ∈ V ∧
      4*(L : ℝ) ≤ W T ∧ 2*W T ≤ (T : ℝ) ∧ 8*(W T)^2 ≤ (T : ℝ) ∧
      ∀ p : ℕ → ℝ, (∀ j, |p j| ≤ 1) → η ≤ ‖∑ l ∈ Finset.range L, (p l : ℂ)*(w T)^l‖ →
      c * (T : ℝ)^((-5 : ℝ)/4) ≤ ‖4 * ∑ l ∈ Finset.range L, (p l : ℂ) *
        ∑ k ∈ Finset.range T, (wave T k : ℂ)*(kernel T l k + kernel T (T-1-l) k)‖ by
    obtain ⟨a,b,ha,hb,hpos,hneg,main⟩ := this
    obtain ⟨L,η,U,hL,hη,ho,hu,make⟩ := GM03Moments.local_filter m a b ha hb hpos hneg
    obtain ⟨c,hc,hmain⟩ := main U ho hu L hL η hη
    obtain ⟨B,hB,hread⟩ := GM03Decay.readings L m
    refine ⟨c,B,hc,hB,?_⟩
    intro X
    obtain ⟨T,hX,hT,ht,hU,hsize,hscale,hscale',hkernel⟩ := hmain X
    obtain ⟨p,h0,hcut,hp,he,hpass,hmom⟩ := make (ω T) (w T) hU
    refine ⟨T,L,hX,hT,ht,hL,hsize,hscale,p,h0,hcut,hp,?_,hkernel p hp hpass⟩
    have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hw : 1 ≤ W T := by linarith
    have hwp : 0 < W T := by linarith
    have hpow : (W T)⁻¹ ^ m = (T : ℝ)^(-((m : ℝ)/4)) := by
      unfold W
      rw [inv_pow, Real.rpow_neg (Nat.cast_nonneg T)]
      apply congrArg (fun x : ℝ => x⁻¹)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T)]
      congr 1
      ring
    intro r hr h hh
    rw [← hpow]
    exact hread T p (ω T) (W T) hwp hsize hscale' hw hp he hmom r hr h hh
  let row := fun T l : ℕ => ∑ k ∈ Finset.range T,
    (wave T k : ℂ)*(kernel T l k + kernel T (T-1-l) k)
  let scale := fun T : ℕ => (T : ℝ)^((-5 : ℝ)/4)
  suffices ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      0 < GM03Moments.response 1 (a^2,b^2) ∧ 0 < GM03Moments.response (-1) (a^2,b^2) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ V : Set (ℂ × ℂ), IsOpen V → (a,b) ∈ V →
      ∀ L : ℕ, 0 < L → ∀ ε : ℝ, 0 < ε → ∀ X : ℝ, ∃ T : ℕ,
      X ≤ (T : ℝ) ∧ 100 ≤ T ∧ Nat.Prime T ∧ pair T ∈ V ∧
      4*(L : ℝ) ≤ W T ∧ 2*W T ≤ (T : ℝ) ∧ 8*(W T)^2 ≤ (T : ℝ) ∧
      ∃ R : ℂ, κ * scale T ≤ ‖R‖ ∧ ∀ l < L, ‖row T l - R*(w T)^l‖ ≤ ε * scale T by
    obtain ⟨a,b,ha,hb,h₁,h₂,κ,hκ,hrows⟩ := this
    refine ⟨a,b,ha,hb,h₁,h₂,?_⟩
    intro U hu hmem L hL η hη
    have hl : (0 : ℝ) < L := by exact_mod_cast hL
    let ε := η*κ/(2*(L : ℝ))
    have hε : 0 < ε := by unfold ε; positivity
    refine ⟨2*η*κ,by positivity,?_⟩
    intro X
    obtain ⟨T,hX,hT,ht,hu',hl',hw,hw',R,hr,hrow⟩ := hrows U hu hmem L hL ε hε X
    refine ⟨T,hX,hT,ht,hu',hl',hw,hw',?_⟩
    intro p hp hpass
    have hs : 0 ≤ scale T := by unfold scale; positivity
    have herr : 2*(L : ℝ)*(ε*scale T) ≤ η*(κ*scale T) := by
      apply le_of_eq
      unfold ε
      field_simp
    have h := gm03_rows L p (row T) (w T) R η (κ*scale T) (ε*scale T)
      hη (mul_nonneg hε.le hs) hp hpass hr herr hrow
    rw [← mul_assoc (2*η) κ] at h
    exact h
  let freqL := fun T : ℕ => 3*Real.log T - Real.log 2
  let amp := fun T : ℕ => (T : ℝ)^((-3 : ℝ)/2)
  suffices ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      0 < GM03Moments.response 1 (a^2,b^2) ∧ 0 < GM03Moments.response (-1) (a^2,b^2) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ V : Set (ℂ × ℂ), IsOpen V → (a,b) ∈ V →
      ∀ L : ℕ, 0 < L → ∀ ε : ℝ, 0 < ε → ∀ X Y : ℝ, ∃ T : ℕ,
      X ≤ (T : ℝ) ∧ 100 ≤ T ∧ Nat.Prime T ∧ pair T ∈ V ∧
      4*(L : ℝ) ≤ W T ∧ 2*W T ≤ (T : ℝ) ∧ 8*(W T)^2 ≤ (T : ℝ) ∧ Y ≤ W T ∧
      δ ≤ ‖1-E (2*ω T)‖ ∧ δ ≤ ‖1-E (freqL T + ω T)‖ ∧ δ ≤ ‖1-E (freqL T - ω T)‖ ∧
      ∃ R : ℂ, amp T / 10 ≤ ‖R‖ ∧ ∀ l < L, ∃ A : ℂ, ‖A‖ ≤ 2*amp T ∧
      (∑ k ∈ Finset.range T, ‖(wave T k : ℂ)*((kernel T l k + kernel T (T-1-l) k) -
        (A*E (freqL T*k) + R*(w T)^l*E (ω T*k)))‖) ≤ ε * scale T by
    obtain ⟨a,b,ha,hb,h₁,h₂,δ,hδ,hmodel⟩ := this
    refine ⟨a,b,ha,hb,h₁,h₂,1/2000000,by norm_num,?_⟩
    intro U hu hmem L hL ε hε X
    obtain ⟨M,hM,hbound⟩ := GM03Resonance.osc_bound
    let D := M/δ
    have hD : 0 ≤ D := div_nonneg hM hδ.le
    obtain ⟨T,hX,hT,ht,hu',hl',hw,hw',hY,hz,hz',hz'',R,hR,hrows⟩ :=
      hmodel U hu hmem L hL (ε/2) (by positivity) X
        (max 100000 (max (100000*D) (4*D/ε)))
    obtain ⟨hw1,hY'⟩ := max_le_iff.mp hY
    obtain ⟨hw2,hw3⟩ := max_le_iff.mp hY'
    have hwT : W T ≤ (T : ℝ) := by linarith
    have hosc (θ : ℝ) (hθ : δ ≤ ‖1-E θ‖) : ‖GM03Resonance.osc T (W T) θ‖ ≤ D := by
      apply (le_div_iff₀ hδ).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hθ (norm_nonneg _)).trans
        (hbound T (W T) θ (by linarith) hwT)
    let Z := ∑ k ∈ Finset.range T, (wave T k : ℂ)*E (ω T*k)
    have hZ : W T/200000 ≤ ‖Z‖ := by
      apply GM03Resonance.resonant T (W T) (ω T) hw1 hwT
      exact (hosc _ hz).trans (by linarith)
    have hU : ‖∑ k ∈ Finset.range T, (wave T k : ℂ)*E (freqL T*k)‖ ≤ D := by
      change ‖∑ k ∈ Finset.range T, (GM03Window.packet (W T) (ω T) k : ℂ)*
        Conjectures.TriangleLogSaving.Mbr15Proof.E (freqL T*k)‖ ≤ D
      rw [GM03Resonance.split,norm_div,show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      exact (norm_add_le _ _).trans ((add_le_add (hosc _ hz') (hosc _ hz'')).trans (by linarith))
    have ht' : 0 < (T : ℝ) := by exact_mod_cast ht.pos
    have hscale : scale T = amp T * W T := by
      unfold scale amp W
      rw [← Real.rpow_add ht']
      congr 1
      ring
    have hamp : 0 ≤ amp T := by unfold amp; positivity
    refine ⟨T,hX,hT,ht,hu',hl',hw,hw',R*Z,?_,?_⟩
    · rw [norm_mul,hscale]
      have h := mul_le_mul hR hZ (by linarith : 0 ≤ W T/200000) (norm_nonneg _)
      linarith only [h]
    intro l hl
    obtain ⟨A,hA,herr⟩ := hrows l hl
    have hsmall : ‖A‖*‖∑ k ∈ Finset.range T, (wave T k : ℂ)*E (freqL T*k)‖ ≤ ε/2*scale T := by
      apply (mul_le_mul hA hU (norm_nonneg _) (by positivity)).trans
      rw [hscale]
      have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hw3) hamp
      linarith only [h]
    have h := gm03_row_error T (wave T) (fun k => kernel T l k + kernel T (T-1-l) k)
      (fun k => E (freqL T*k)) (fun k => E (ω T*k)) A (R*(w T)^l)
      (ε/2*scale T) (ε/2*scale T) herr hsmall
    rw [mul_right_comm R Z ((w T)^l)]
    exact h.trans (by linarith)
  suffices ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      0 < GM03Moments.response 1 (a^2,b^2) ∧ 0 < GM03Moments.response (-1) (a^2,b^2) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ V : Set (ℂ × ℂ), IsOpen V → (a,b) ∈ V →
      ∀ L : ℕ, 0 < L → ∀ ε : ℝ, 0 < ε → ∀ X Y : ℝ, ∃ T : ℕ,
      X ≤ (T : ℝ) ∧ 100 ≤ T ∧ Nat.Prime T ∧ pair T ∈ V ∧
      4*(L : ℝ) ≤ W T ∧ 2*W T ≤ (T : ℝ) ∧ 8*(W T)^2 ≤ (T : ℝ) ∧ Y ≤ W T ∧
      δ ≤ ‖1-E (2*ω T)‖ ∧ δ ≤ ‖1-E (freqL T + ω T)‖ ∧ δ ≤ ‖1-E (freqL T - ω T)‖ ∧
      ∃ R : ℂ, amp T / 10 ≤ ‖R‖ ∧ ∀ l < L, ∃ A : ℂ, ‖A‖ ≤ 2*amp T ∧
      ∀ k : ℕ, (k : ℝ) < W T → ‖(kernel T l k + kernel T (T-1-l) k) -
        (A*E (freqL T*k) + R*(w T)^l*E (ω T*k))‖ ≤ ε*amp T by
    obtain ⟨a,b,ha,hb,h₁,h₂,δ,hδ,h⟩ := this
    refine ⟨a,b,ha,hb,h₁,h₂,δ,hδ,?_⟩
    intro U hu hmem L hl ε hε X Y
    obtain ⟨T,hX,hT,ht,hU,hL,hw,hw',hY,hz,hz',hz'',R,hR,hmodel⟩ :=
      h U hu hmem L hl (ε/2) (by positivity) X (max Y 1)
    obtain ⟨hy,h1⟩ := max_le_iff.mp hY
    refine ⟨T,hX,hT,ht,hU,hL,hw,hw',hy,hz,hz',hz'',R,hR,?_⟩
    intro l hll
    obtain ⟨A,hA,hk⟩ := hmodel l hll
    refine ⟨A,hA,?_⟩
    have hamp : 0 ≤ amp T := by unfold amp; positivity
    have ht' : 0 < (T : ℝ) := by exact_mod_cast ht.pos
    have hs : scale T = amp T * W T := by
      unfold scale amp W
      rw [← Real.rpow_add ht']
      congr 1
      ring
    apply (GM03Resonance.local_error T (W T) (ω T) (ε/2*amp T) h1 (by linarith)
      (by positivity) (fun k => (kernel T l k + kernel T (T-1-l) k) -
        (A*E (freqL T*k) + R*(w T)^l*E (ω T*k))) hk).trans
    rw [hs]
    exact le_of_eq (by ring)
  obtain ⟨θ,hθ,hcluster⟩ := GM03Primes.cluster
  let a := E θ
  let b := E (-(θ+Real.log 2))
  have normE (x : ℝ) : ‖E x‖ = 1 := Conjectures.TriangleLogSaving.Mbr15Proof.norm_E _
  refine ⟨a,b,normE _,normE _,GM03Primes.nonzero θ hθ 1 (Or.inl rfl),
    GM03Primes.nonzero θ hθ (-1) (Or.inr rfl),?_⟩
  let d := Real.log 3 - Real.log 2
  have hd : 0 < d := sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hd' : d ≤ 1/2 := by
    unfold d
    rw [← Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)]
  let gap := fun x : ℝ => ‖1-E x‖
  have hg (x : ℝ) (hx : 0 < x) (hy : x < 2*Real.pi) : 0 < gap x :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (GM03Primes.not_one hx hy).symm)
  have hp := Real.pi_gt_three
  have hlo := hθ.1
  have hhi := hθ.2
  let δ := min (gap d) (min (gap (2*θ)) (gap (2*θ+d))) / 2
  have hgap : 0 < min (gap d) (min (gap (2*θ)) (gap (2*θ+d))) := by
    exact lt_min (hg _ hd (by linarith)) (lt_min (hg _ (by linarith) (by linarith))
      (hg _ (by linarith) (by linarith)))
  refine ⟨δ,half_pos hgap,?_⟩
  intro U hu hmem L hL ε hε X Y
  let orbit := fun x : ℝ => (E x,E (-(x+Real.log 2)))
  let V := orbit ⁻¹' U ∩ {x : ℝ | δ < gap (2*x)} ∩ {x : ℝ | δ < gap (2*x+d)}
  have ho : Continuous orbit := by unfold orbit E; fun_prop
  have hc : Continuous gap := by unfold gap E; fun_prop
  have hv : IsOpen V := by
    apply IsOpen.inter
    · exact (hu.preimage ho).inter (isOpen_lt continuous_const (hc.comp (by fun_prop : Continuous (fun x : ℝ => 2*x))))
    · exact isOpen_lt continuous_const (hc.comp (by fun_prop : Continuous (fun x : ℝ => 2*x+d)))
  have hδ := lt_min_iff.mp (half_lt_self hgap)
  have hvθ : θ ∈ V := ⟨⟨hmem,(lt_min_iff.mp hδ.2).1⟩,(lt_min_iff.mp hδ.2).2⟩
  let H := max (max (4*(L : ℝ)) Y) (max 10 (1000/ε))
  obtain ⟨T,hT,ht,φ,n,hφ,hω⟩ := hcluster V hv hvθ (max (max X 100) (H^4))
  obtain ⟨hx,hH⟩ := max_le_iff.mp hT
  obtain ⟨hX,ht100⟩ := max_le_iff.mp hx
  have ht0 : 0 < (T : ℝ) := by linarith
  have hw4 : W T ^ 4 = (T : ℝ) := by
    unfold W
    rw [← Real.rpow_natCast,← Real.rpow_mul ht0.le]
    norm_num
  have hHW : H ≤ W T := by
    by_contra! h
    have h0 : 0 ≤ W T := by unfold W; positivity
    have hlt := pow_lt_pow_left₀ h h0 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  obtain ⟨hLY,hbig⟩ := max_le_iff.mp hHW
  obtain ⟨hsize,hY⟩ := max_le_iff.mp hLY
  obtain ⟨hw10,hεW⟩ := max_le_iff.mp hbig
  have hw2 : W T ≤ W T ^ 2 := by nlinarith
  have hw8 : 8*W T ^ 2 ≤ (T : ℝ) := by
    rw [← hw4]
    nlinarith [mul_le_mul_of_nonneg_right (show 8 ≤ W T^2 by linarith) (sq_nonneg (W T))]
  have hw : 2*W T ≤ (T : ℝ) := by linarith
  have hsmall : 1000*W T^2/(T : ℝ) ≤ ε := by
    rw [div_le_iff₀ ht0,← hw4]
    have h := (div_le_iff₀ hε).mp hεW
    have h' : 1000 ≤ ε*W T^2 := by nlinarith [mul_le_mul_of_nonneg_left hw2 hε.le]
    nlinarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (W T))]
  have hper (x : ℝ) : E (x+n*(2*Real.pi)) = E x := by
    have h := Conjectures.TriangleLogSaving.Mbr15Proof.E_two_pi_mul_int (n : ℤ)
    push_cast at h
    rw [show E (x+n*(2*Real.pi)) = E x * E (n*(2*Real.pi)) from
      Conjectures.TriangleLogSaving.Mbr15Proof.E_add _ _, show E (n*(2*Real.pi)) = 1 from h, mul_one]
  change ω T = φ+n*(2*Real.pi) at hω
  have hpair : pair T = orbit φ := by
    unfold pair orbit w
    rw [hω,mul_comm (↑(φ + ↑n * (2 * Real.pi)) : ℂ) Complex.I]
    apply Prod.ext
    · exact hper φ
    · change E (-(φ+n*(2*Real.pi)+Real.log 2)) = E (-(φ+Real.log 2))
      rw [← hper (-(φ+n*(2*Real.pi)+Real.log 2))]
      congr 1
      ring
  have hfreq : freqL T = ω T+d := by unfold freqL ω d; ring
  have hper2 (x : ℝ) : E (2*ω T+x) = E (2*φ+x) := by
    rw [hω,show 2*(φ+n*(2*Real.pi))+x = 2*φ+x+n*(2*Real.pi)+n*(2*Real.pi) by ring,hper,hper]
  have hz : E (2*ω T) = E (2*φ) := by simpa using hper2 0
  refine ⟨T,hX,by exact_mod_cast ht100,ht,hpair.symm ▸ hφ.1.1,hsize,hw,hw8,hY,?_,?_,?_,?_⟩
  · rw [hz]; exact le_of_lt hφ.1.2
  · rw [hfreq,show ω T+d+ω T = 2*ω T+d by ring,hper2]; exact le_of_lt hφ.2
  · rw [hfreq,add_sub_cancel_left]; exact hδ.1.le
  obtain ⟨R',hr,hmodel⟩ := GM03Model.endpoint T (W T) (3*Real.log T) ε ht100 (by linarith) hsmall
  have hamp : amp T = 1/((T : ℝ)*Real.sqrt T) := by
    unfold amp
    rw [show (-3 : ℝ)/2 = -(1+1/2) by ring,Real.rpow_neg ht0.le,Real.rpow_add ht0,
      Real.rpow_one,← Real.sqrt_eq_rpow,one_div]
  rw [hamp]
  refine ⟨R',hr,?_⟩
  intro l hl
  have hl' : (l : ℝ)+1 ≤ L := by exact_mod_cast (show l+1 ≤ L by omega)
  have hlt : (l : ℝ)+1 ≤ T := by linarith
  obtain ⟨A',hA,hk⟩ := hmodel l (Nat.cast_nonneg _) (by linarith) hlt
  refine ⟨A',hA,?_⟩
  intro k hkw
  have hlt' : l+1 ≤ T := by exact_mod_cast hlt
  have he : (T : ℝ)+((T-1-l : ℕ) : ℝ) = 2*T-1-l := by
    rw [Nat.cast_sub (by omega : l ≤ T-1),Nat.cast_sub (by omega : 1 ≤ T),Nat.cast_one]
    ring
  have hwPow : (w T)^l = E (-(ω T+Real.log 2)*l) := by
    unfold w E
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold kernel
  rw [he,hwPow]
  exact hk k (Nat.cast_nonneg _) hkw.le
