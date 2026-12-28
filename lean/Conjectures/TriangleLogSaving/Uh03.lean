import Mathlib
import Conjectures.TriangleLogSaving.Wl02
import Conjectures.Cuts.Refute8d5065d45f90c74fe0b81865

/-!
The transverse component of a radial shift controls the interval of radii
available after cancelling the shift in the first variable.

For necessity we perturb the open sets of small values from UH09. Compactness
makes the perturbation tolerance uniform in the phases. Powers of a single
finite probability sum then handle all sufficiently large table sizes.

For sufficiency we use interpolation twice. First it supplies a circle on
which the polynomial in the second variable is large everywhere. After
aligning the first phase by a bounded change of height, a second application
transfers the resulting estimate to the observed real interval.
-/

noncomputable section
namespace Conjectures.TriangleLogSaving.Directions
open Finset Complex Filter Topology Metric Conjectures.Cuts.UH09
open scoped Classical ComplexConjugate

/- Separating the longitudinal and transverse displacements -/

def damp (t p θ : ℝ) := Complex.exp ((-t*p:ℝ)+Complex.I*θ)
def offset (p q : ℝ) := p*Conjectures.Cuts.UH09.slope-q

lemma offset_abs (p q : ℝ) : |offset p q| = |q-p*Real.log 3/Real.log 2| := by
  rw [offset,abs_sub_comm,Conjectures.Cuts.UH09.slope,mul_div_assoc]

lemma damp_shift (t p θ : ℝ) (u : ℝ) :
    damp t p θ * Complex.exp (((t*p/Real.log 2:ℝ) : ℂ)*Real.log 2 + I*(time u:ℂ)*Real.log 2) =
      Complex.exp (I*θ) * turn u := by
  have he : (t*p/Real.log 2)*Real.log 2 = t*p := div_mul_cancel₀ _ (by linarith [log_two_lb])
  rw [← ofReal_mul,he,Complex.exp_add,(time_turn u).1,← mul_assoc,damp,← Complex.exp_add]
  push_cast
  ring_nf

lemma damp_shift' (t p q φ : ℝ) (u : ℝ) :
    damp t q φ * Complex.exp (((t*p/Real.log 2:ℝ) : ℂ)*Real.log 3 + I*(time u:ℂ)*Real.log 3) =
      Complex.exp (I*φ) * Complex.exp ((t*offset p q:ℝ):ℂ) * turn (u*Conjectures.Cuts.UH09.slope) := by
  rw [← ofReal_mul,Complex.exp_add,(time_turn u).2,← mul_assoc,damp,← Complex.exp_add,
    ← Complex.exp_add]
  unfold offset Conjectures.Cuts.UH09.slope
  push_cast
  ring_nf

lemma shifted_low {F : Wave} {d : ℕ} {B t p q u θ φ : ℝ}
    (hf : Packet d F) (hu : 0 ≤ u) (ht : t ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : (Complex.exp (I*θ)*turn u,
      Complex.exp (I*φ)*Complex.exp ((t*offset p q:ℝ):ℂ)*turn (u*Conjectures.Cuts.UH09.slope)) ∈ quiet F d B) :
    low F d B (idx u) (damp t p θ) (damp t q φ) := by
  intro x hx
  let a := t*p/Real.log 2
  let s : ℂ := ((x-a:ℝ):ℂ) + I * ((idx u:ℂ) - time u)
  have he : ‖s‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    have hj : (idx u:ℝ) ≤ time u := Nat.floor_le (time_nonneg hu)
    have hj' : time u < (idx u:ℝ)+1 := Nat.lt_floor_add_one _
    rw [norm_mul,norm_I,one_mul,← ofReal_natCast,← ofReal_sub,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hj)]
    have hl : 0 < Real.log 2 := by linarith [log_two_lb]
    have ha : 0 ≤ a := div_nonneg (mul_nonneg ht.1 hp.1) hl.le
    have ha' : a ≤ 2 := (div_le_iff₀ hl).mpr (((mul_le_of_le_one_left hp.1 ht.2).trans hp.2).trans (by linarith [log_two_lb]))
    have hh : |x-a| ≤ 2 := by rw [abs_le];constructor <;> linarith [hx.1,hx.2]
    linarith
  rw [show (x:ℂ)+I*idx u = s + ((a:ℂ)+I*(time u:ℂ)) by unfold s;push_cast;ring,
    hf.move,add_mul,add_mul,damp_shift,damp_shift']
  exact (hq s he).le

/- Uniformity under small radial perturbations -/

def tube (F : Wave) (d : ℕ) (B u : ℝ) : Set ((ℂ × ℂ) × ℝ) :=
  (fun p => (p.1.1 * turn u, p.1.2 * Complex.exp p.2 * turn (u*slope))) ⁻¹' quiet F d B

lemma tube_reach {F : Wave} {d : ℕ} {B y : ℝ} (hf : Packet d F)
    (hy : (turn 0,turn y) ∈ quiet F d B)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ∃ u : ℝ, 0 ≤ u ∧ ((z,w),0) ∈ tube F d B u := by
  let V := (fun x : ℂ × ℂ => (z*x.1,w*x.2)) ⁻¹' quiet F d B
  have ho : IsOpen V := (hf.quiet_open B).preimage (by fun_prop)
  have he : (turn 0/z,turn y/w) ∈ V := by
    change (z*(turn 0/z),w*(turn y/w)) ∈ quiet F d B
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hz];norm_num)),
        mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hw];norm_num))]
    exact hy
  obtain ⟨u,hu,hr⟩ := open_reach ho
    (by rw [norm_div,turn_norm,hz,div_one]) (by rw [norm_div,turn_norm,hw,div_one]) he
  refine ⟨u,hu,?_⟩
  change (z*turn u,w*Complex.exp ((0:ℝ):ℂ)*turn (u*slope)) ∈ quiet F d B
  rw [ofReal_zero,Complex.exp_zero,mul_one]
  exact hr

lemma wide_tube (B : ℝ) :
    ∃ (d J : ℕ) (F : Wave) (ε : ℝ), 0 < d ∧ Packet d F ∧ 0 < ε ∧
      ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∀ r : ℝ, |r| < ε →
        ∃ u : ℝ, 0 ≤ u ∧ idx u ≤ J ∧ ((z,w),r) ∈ tube F d B u := by
  obtain ⟨d,F,y,δ,hd,hf,hδ,hh⟩ := first_box B
  have hy := hh 0 0 (by simpa using hδ) (by simpa using hδ)
  rw [add_zero] at hy
  let C := sphere (0:ℂ) 1
  have hc : IsCompact C := isCompact_sphere _ _
  let U := fun t : Set.Ici (0:ℝ) => tube F d B t
  have ho (t : Set.Ici (0:ℝ)) : IsOpen (U t) := (hf.quiet_open B).preimage (by fun_prop)
  have hsub : (C ×ˢ C) ×ˢ ({0} : Set ℝ) ⊆ ⋃ t, U t := by
    rintro ⟨⟨z,w⟩,r⟩ ⟨⟨hz,hw⟩,hr⟩
    change r = 0 at hr
    subst r
    obtain ⟨u,hu,hu'⟩ := tube_reach (z := z) (w := w) hf hy
      (by simpa [C] using hz) (by simpa [C] using hw)
    exact Set.mem_iUnion.mpr ⟨⟨u,hu⟩,hu'⟩
  obtain ⟨s,hs⟩ := ((hc.prod hc).prod isCompact_singleton).elim_finite_subcover U ho hsub
  have hopen : IsOpen (⋃ t ∈ s, U t) := isOpen_biUnion (fun t _ => ho t)
  obtain ⟨P,Q,_,hq,hp,hr,hpq⟩ := generalized_tube_lemma (hc.prod hc) isCompact_singleton hopen hs
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hq 0 (hr rfl)
  refine ⟨d,s.sup (fun u => idx u),F,ε,hd,hf,hε,?_⟩
  intro z w hz hw r h
  have hv : ((z,w),r) ∈ P ×ˢ Q :=
    ⟨hp (by simp [C,hz,hw]),he (by simpa [Real.norm_eq_abs] using h)⟩
  obtain ⟨t,ht,ht'⟩ := Set.mem_iUnion₂.mp (hpq hv)
  exact ⟨t,t.property,le_sup (f := fun t : Set.Ici (0:ℝ) => idx t) ht,ht'⟩

/- Fitting the sum into an arbitrary sufficiently large table -/

lemma table_of_le {N : ℕ} {F : Wave} {d : ℕ} (hf : Packet d F) (hn : 4^d ≤ N) :
    ∃ u, prob N u ∧ ∀ z w s, signal N u z w s = F z w s := by
  obtain ⟨ι,hi,i,j,u,hij,hu,hu1,he⟩ := hf
  let v := fun x => (i x,j x)
  let W := fun t => ∑ x ∈ univ.filter (fun x => v x = t), u x
  have hm : ∀ x ∈ (univ : Finset ι), v x ∈ cells N := by
    intro x _
    obtain ⟨hl,hr⟩ := mem_filter.mp (cell_mem (hij x))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_product.mp hl).1).trans_le (Nat.add_le_add_right hn 1)),
      mem_range.mpr ((mem_range.mp (mem_product.mp hl).2).trans_le (Nat.add_le_add_right hn 1))⟩,
      hr.trans hn⟩
  refine ⟨W,⟨fun _ _ => sum_nonneg fun x _ => hu x,?_⟩,?_⟩
  · exact (sum_fiberwise_of_maps_to hm u).trans hu1
  · intro z w s
    rw [signal,he,← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun t _ => ?_
    unfold W
    rw [ofReal_sum,sum_mul,sum_mul,sum_mul]
    refine sum_congr rfl fun x hx => ?_
    obtain rfl := (mem_filter.mp hx).2.symm
    dsimp only [v]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,atom,rate]
    ring


lemma choose_degree {d N : ℕ} (hd : 0 < d) (hn : 4^d ≤ N) :
    ∃ m : ℕ, 0 < d*m ∧ 4^(d*m) ≤ N ∧ N ≤ 4^(2*(d*m)) := by
  let m := Nat.log (4^d) N
  have hb : 1 < 4^d := one_lt_pow₀ (by decide) hd.ne'
  have hm : 1 ≤ m := (Nat.le_log_iff_pow_le hb (by omega)).mpr (by rw [pow_one];exact hn)
  refine ⟨m,Nat.mul_pos hd hm,?_,?_⟩
  · rw [pow_mul]
    exact Nat.pow_log_le_self _ (by omega)
  · have hh : N < (4^d)^(m+1) := Nat.lt_pow_succ_log_self hb _
    rw [← pow_mul] at hh
    exact hh.le.trans (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_succ,two_mul]; have := Nat.le_mul_of_pos_right d hm; omega))

lemma low_reading {D j N : ℕ} {u : ℕ × ℕ → ℝ} {F : Wave} {z w : ℂ} {A : ℝ}
    (hA : 0 < A) (hn : 0 < N) (hd : 0 < D) (hu : N ≤ 4^(2*D))
    (hs : ∀ a b t, signal N u a b t = F a b t)
    (hl : low F D (2*A*Real.log 4+1) j z w) :
    reading N u j z w < (N:ℝ)^(-A) := by
  refine lt_of_le_of_lt (b := Real.exp (-(2*A*Real.log 4+1)*D)) ?_ ?_
  · apply csSup_le
    · exact (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)).image _
    · rintro _ ⟨x,hx,rfl⟩
      dsimp only
      rw [hs]
      exact hl x hx
  · have hh := Real.log_le_log (by positivity : 0 < (N:ℝ))
      (show (N:ℝ) ≤ 4^(2*D) by exact_mod_cast hu)
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hh
    rw [Real.rpow_def_of_pos (by positivity),Real.exp_lt_exp]
    have : (0:ℝ) < D := by positivity
    linarith [mul_le_mul_of_nonneg_left hh hA.le]

def Protected (p q : ℕ → ℝ) :=
  ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N → ∀ u, prob N u →
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ θ φ : ℝ, ∀ j : ℕ, j ≤ N^3 →
      (N:ℝ)^(-A) ≤ reading N u j (damp t (p N) θ) (damp t (q N) φ)

def Separated (p q : ℕ → ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → δ ≤ |q n-p n*Real.log 3/Real.log 2|

def Valid (p q : ℕ → ℝ) :=
  ∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc 0 1 ∧ q n ∈ Set.Icc 0 1

lemma necessary {p q : ℕ → ℝ} (hv : Valid p q) (h : Protected p q) : Separated p q := by
  obtain ⟨A,hA,hp⟩ := h
  obtain ⟨d,J,F,ε,hd,hf,hε,hc⟩ := wide_tube (2*A*Real.log 4+1)
  refine ⟨ε,hε,4^d+J+2,?_⟩
  intro N hN
  rw [← offset_abs]
  by_contra! hsmall
  have h4 : 0 < (4:ℕ)^d := by positivity
  have hn : 2 ≤ N := by omega
  obtain ⟨m,hm,hl,hu⟩ := choose_degree hd (by omega : 4^d ≤ N)
  obtain ⟨u,hprob,he⟩ := table_of_le (hf.pow m) hl
  obtain ⟨t,ht,θ,φ,hprot⟩ := hp N hn u hprob
  have herr : |t * offset (p N) (q N)| < ε := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hsmall
  obtain ⟨x,hx,hJ,hq⟩ := hc (Complex.exp (I*θ)) (Complex.exp (I*φ))
    (by rw [Complex.norm_exp];simp) (by rw [Complex.norm_exp];simp) _ herr
  have hbad := shifted_low (q := q N) (θ := θ) (φ := φ) (B := 2*A*Real.log 4+1)
    hf hx ht (hv N hn).1 hq
  have hlo := low_reading hA (by omega : 0 < N) hm hu he (hbad.pow m)
  exact hlo.not_ge (hprot _ (hJ.trans ((by omega : J ≤ N).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))))

/- Interpolation with an adjustable spacing constant -/

section
open Conjectures.TriangleLogSaving.WindowProof

variable {K : ℝ} {z : ℂ}
lemma scaled_weight (hk : 1 ≤ K) {s : Finset ℂ} {p : ℂ → ℝ} (hs : Spaced s p)
    (hp : ∀ x ∈ s, ∀ y ∈ s, |p x - p y| ≤ (2*K*s.card:ℝ) * ‖x-y‖)
    (hz : z ∈ s) : 1 ≤ (12*K)^s.card * weight s z := by
  have hk0 : 0 < K := by linarith
  let m := s.card-1
  have hh : Spaced (insert z (s.erase z)) p := by rwa [insert_erase hz]
  have hi := gap_product (D := (2*K*s.card:ℝ)) (by positivity)
    (fun w hw => hp z hz w (mem_of_mem_erase hw)) hh (notMem_erase _ _)
  rw [card_erase_of_mem hz] at hi
  change (m.factorial:ℝ) ≤ (2*(2*K*s.card:ℝ))^m * weight s z at hi
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨z,hz⟩
  have h1 : (s.card:ℝ)^m ≤ 3^s.card * m.factorial := by
    rw [← div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))]
    refine (Real.pow_div_factorial_le_exp _ hc.le m).trans ?_
    rw [show Real.exp (s.card:ℝ) = Real.exp 1 ^ s.card by simp]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have h2 : (4*K)^m ≤ (4*K)^s.card := by
    exact pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
  have hw := weight_pos s z
  apply le_of_mul_le_mul_left _ (pow_pos hc m)
  calc
    _ = (s.card:ℝ)^m := mul_one _
    _ ≤ 3^s.card * m.factorial := h1
    _ ≤ 3^s.card * ((2*(2*K*s.card:ℝ))^m * weight s z) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = (s.card:ℝ)^m * (3^s.card * (4*K)^m * weight s z) := by
      rw [show (2*(2*K*s.card:ℝ)) = 4*K*s.card by ring,mul_pow]
      ring
    _ ≤ (s.card:ℝ)^m * (3^s.card * (4*K)^s.card * weight s z) := by gcongr
    _ = _ := by rw [← mul_pow,show (3:ℝ)*(4*K) = 12*K by ring]


variable {n : ℕ} {u : ℕ → ℂ} {a : ℝ}

def coord (K : ℝ) (n : ℕ) (a : ℝ) (x : ℂ) : ℝ := 2*K*n*(‖x‖-a)

lemma scaled_sep {n : ℕ} {u : ℕ → ℂ} {s : Finset ℕ}
    (hu : ∀ i ∈ s, coord K n a (u i) = i) : Spaced (s.image u) (coord K n a) := by
  intro x hx y hy hne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [hu i hi,hu j hj]
  rcases lt_trichotomy i j with h|h|h
  · have h1 : (i:ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [neg_le_abs ((i:ℝ)-j)]
  · subst j; contradiction
  · have h1 : (j:ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [le_abs_self ((i:ℝ)-j)]

lemma scaled_small (hk : 1 ≤ K) {n : ℕ} {u : ℕ → ℂ} {s : Finset ℕ} (hs : s.card = n)
    (hu : ∀ i ∈ s, coord K n a (u i) = i)
    (hr : ∀ i ∈ s, ‖u i‖ ≤ 4)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M B : ℝ} (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ M)
    (hp : 0 ≤ B) (hv : ∀ i ∈ s, ‖f (u i)‖ ≤ B) (hz : ‖z‖ ≤ 4) :
    ‖f z‖ ≤ M / 2^n + gain n * K^n * B := by
  have hk0 : 0 < K := by linarith
  have hc : (s.image u).card = n := by
    refine (card_image_iff.mpr ?_).trans hs
    intro i hi j hj he
    have hh := congrArg (coord K n a) he
    rw [hu i hi,hu j hj] at hh
    exact_mod_cast hh
  have ht : ∀ t ∈ s.image u, ‖t‖ ≤ 4 := by
    intro t h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hr i hi
  have hd : ∀ x ∈ s.image u, ∀ y ∈ s.image u,
      |coord K n a x - coord K n a y| ≤ (2*K*(s.image u).card:ℝ) * ‖x-y‖ := by
    intro x _ y _
    rw [hc,coord,coord,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ (2*K*n:ℝ))]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
  have he : ∀ x ∈ s.image u, ‖f x‖ ≤ B * (12*K)^n * weight (s.image u) x := by
    intro x hx
    have h1 := scaled_weight hk (scaled_sep hu) hd hx
    rw [hc] at h1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [mul_assoc]
    exact (hv i hi).trans (le_mul_of_one_le_right hp h1)
  have ht' := small_values ht hf hb he hz
  rw [hc] at ht'
  refine ht'.trans_eq ?_
  unfold gain
  rw [mul_pow (12:ℝ) K]
  ring
end

/- Polynomial losses in the interpolation estimate -/

section
open Conjectures.TriangleLogSaving.WindowProof

variable {N k m l : ℕ} {a B : ℝ} {f : ℂ → ℂ} {z : ℂ}

def price (m k l : ℕ) := (m+l+3)*(11+k)+l+1

lemma gain_cost {n : ℕ} (h : (2:ℝ)^n ≤ (N:ℝ)^(m+l+3)) (k : ℕ) :
    gain n * ((2:ℝ)^k)^n ≤ (N:ℝ)^((m+l+3)*(11+k)) := by
  rw [← pow_mul,Nat.mul_comm k,pow_mul,pow_mul (N:ℝ),pow_add]
  exact mul_le_mul ((gain_le_pow n).trans (pow_le_pow_left₀ (by positivity) h _))
    (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity)

lemma relay (hN : 2 ≤ N) (hf : Differentiable ℂ f)
    (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ (N:ℝ)^m)
    (hz : ‖z‖ ≤ 4) (hl : 1 ≤ ‖f z‖ * (N:ℝ)^l)
    (hp : 0 ≤ B)
    (hu : ∀ r ∈ Set.Icc a (a + 1/(2*(2:ℝ)^k)), ∃ t : ℂ, ‖t‖ = r ∧ ‖t‖ ≤ 4 ∧ ‖f t‖ ≤ B) :
    1 ≤ B * (N:ℝ)^price m k l := by
  obtain ⟨n,h1,h2⟩ := scale_exists hN (m+l)
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have h4 : 4 ≤ (N:ℝ)^2 := by nlinarith
  have hbig : 1 < (N:ℝ)^(m+l+2) := one_lt_pow₀ (by linarith) (by omega)
  have hn' : 0 < (n:ℝ) := by
    by_contra! h
    have hh : n ≤ 0 := by exact_mod_cast h
    rw [show n = 0 by omega,pow_zero] at h1
    linarith
  let K := (2:ℝ)^k
  have hk : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hk0 : 0 < K := by linarith
  have he (i : ℕ) (hi : i ∈ range n) :
      ∃ t : ℂ, coord K n a t = i ∧ ‖t‖ ≤ 4 ∧ ‖f t‖ ≤ B := by
    have hv : (i:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hi).le
    have hj : (i:ℝ)/(2*K*n) ≤ 1/(2*K) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (i:ℝ)]
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    obtain ⟨t,ht,ht',ht''⟩ := hu (a+i/(2*K*n))
      ⟨le_add_of_nonneg_right (by positivity),add_le_add_right hj a⟩
    exact ⟨t,by rw [coord,ht,add_sub_cancel_left,mul_div_cancel₀ _ (by positivity)],ht',ht''⟩
  choose! u hu' hr hv using he
  have hsmall := scaled_small hk (card_range n) hu' hr hf hb hp hv hz
  have hA : (N:ℝ)^m / 2^n * (N:ℝ)^l ≤ 1/4 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,← pow_add]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (N:ℝ)^(m+l))).trans
      (by rw [← pow_add];exact h1)
  have hs := hl.trans (mul_le_mul_of_nonneg_right hsmall (by positivity))
  have hg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (gain_cost h2 k) hp)
    (by positivity : 0 ≤ (N:ℝ)^l)
  change gain n * K^n * B * (N:ℝ)^l ≤ _ at hg
  rw [price,pow_succ,pow_add,← mul_assoc]
  have hw : 1 ≤ B * ((N:ℝ)^((m+l+3)*(11+k)) * (N:ℝ)^l) * 2 := by linarith
  exact hw.trans (mul_le_mul_of_nonneg_left hn (by positivity))
end

/- Bounds from the support condition -/

section
variable {N : ℕ} {u : ℕ × ℕ → ℝ} {a : ℕ × ℕ} {z w s : ℂ}

lemma cell_real (ha : a ∈ cells N) :
    1 ≤ (2:ℝ)^a.1 * 3^a.2 ∧ (2:ℝ)^a.1 * 3^a.2 ≤ N := by
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)),?_⟩
  exact_mod_cast (mem_filter.mp ha).2

lemma as_packet (hu : prob N u) : Packet (N+N) (signal N u) := by
  refine ⟨↥(cells N),inferInstance,fun t => t.val.1,fun t => t.val.2,
    fun t => u t.val,?_,fun t => hu.1 _ t.property,?_,?_⟩
  · intro t
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp t.property).1
    exact Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
  · exact (sum_attach (cells N) u).trans hu.2
  · intro z w s
    rw [signal]
    refine Eq.trans (sum_attach (cells N) (fun t => (u t:ℂ)*z^t.1*w^t.2*
      Complex.exp (s*Real.log ((2:ℝ)^t.1*3^t.2)))).symm ?_
    refine sum_congr rfl fun t _ => ?_
    dsimp only
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,atom,rate]
    ring

lemma at_origin (hu : prob N u) : signal N u 1 1 0 = 1 := by
  simp only [signal,one_pow,mul_one,zero_mul,Complex.exp_zero]
  rw [← ofReal_sum,hu.2,ofReal_one]

lemma signal_bound (hu : prob N u) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {m : ℕ} (hs : s.re ≤ m) : ‖signal N u z w s‖ ≤ (N:ℝ)^m := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ cells N, u t * (N:ℝ)^m := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨hl,hh⟩ := cell_real ht
      rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu.1 t ht),
        norm_pow,norm_pow,Complex.norm_exp,Complex.mul_re,ofReal_im,ofReal_re,mul_zero,sub_zero]
      have h1 := mul_le_of_le_one_right (hu.1 t ht) (show ‖z‖^t.1 ≤ 1 from pow_le_one₀ (norm_nonneg _) hz)
      have h2 := mul_le_of_le_one_right (mul_nonneg (hu.1 t ht) (by positivity : 0 ≤ ‖z‖^t.1))
        (show ‖w‖^t.2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hw)
      refine mul_le_mul (h2.trans h1) ?_ (by positivity) (hu.1 t ht)
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (Real.log_nonneg hl))).trans ?_
      rw [Real.exp_nat_mul,Real.exp_log (by linarith : 0 < (2:ℝ)^t.1 * 3^t.2)]
      exact pow_le_pow_left₀ (by positivity) hh m
    _ = _ := by rw [← sum_mul,hu.2,one_mul]

lemma poly_diff (N : ℕ) (u : ℕ × ℕ → ℝ) :
    Differentiable ℂ (fun w => signal N u 1 w 0) := by unfold signal;fun_prop

lemma poly_bound (hu : prob N u) (hw : ‖w‖ = 20) :
    ‖signal N u 1 w 0‖ ≤ (N:ℝ)^3 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ cells N, u t * (N:ℝ)^3 := by
      refine sum_le_sum fun t ht => ?_
      simp only [one_pow,mul_one,zero_mul,Complex.exp_zero,norm_mul,norm_pow,hw,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu.1 t ht)]
      apply mul_le_mul_of_nonneg_left _ (hu.1 t ht)
      have he : (3:ℝ)^t.2 ≤ N := (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (cell_real ht).2
      refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (20:ℝ) ≤ 3^3) t.2).trans ?_
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      exact pow_le_pow_left₀ (by positivity) he 3
    _ = _ := by rw [← sum_mul,hu.2,one_mul]
end

/- The available interval of radii -/

lemma radius_interval {k : ℕ} {x : ℝ} (h : 1/(2:ℝ)^k ≤ |x|) :
    ∃ a : ℝ, ∀ r ∈ Set.Icc a (a + 1/(2*(2:ℝ)^k)), r ≤ 4 ∧
      ∃ t ∈ Set.Icc (0:ℝ) 1, Real.exp (t*x) = r := by
  let K := (2:ℝ)^k
  have hk : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hk' : 0 < K := by linarith
  have h1 : 1/(2*K) ≤ 1/K := by
    exact one_div_le_one_div_of_le hk' (by linarith)
  have h2 : 1/K ≤ 1 := (div_le_iff₀ hk').mpr (by linarith)
  have hc : Continuous (fun t : ℝ => Real.exp (t*x)) := by fun_prop
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    refine ⟨1,fun r hr => ⟨by linarith [hr.2],?_⟩⟩
    exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
      (show r ∈ Set.Icc (Real.exp (0*x)) (Real.exp (1*x)) by
        rw [zero_mul,Real.exp_zero,one_mul]
        exact ⟨hr.1,by linarith [hr.2,h1.trans h,Real.add_one_le_exp x]⟩)
  · rw [abs_of_nonpos hx] at h
    have hu : Real.exp x ≤ 1-1/(2*K) := by
      have hh : 1/K+1 ≤ Real.exp (-x) := (add_le_add_left h _).trans (Real.add_one_le_exp _)
      have hp : Real.exp x * (1/K+1) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      apply le_of_mul_le_mul_right _ (by positivity : 0 < 1/K+1)
      refine hp.trans ?_
      field_simp
      nlinarith
    refine ⟨1-1/(2*K),fun r hr => ⟨by linarith [hr.2],?_⟩⟩
    exact intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
      (show r ∈ Set.Icc (Real.exp (1*x)) (Real.exp (0*x)) by
        rw [zero_mul,Real.exp_zero,one_mul]
        exact ⟨hu.trans hr.1,by linarith [hr.2]⟩)

/- One radius working at every angle -/

def expense (k : ℕ) := price 3 k 0 + 1

lemma good_radius {N k : ℕ} {u : ℕ × ℕ → ℝ} {x : ℝ} (hN : 2 ≤ N) (hu : prob N u)
    (hx : 1/(2:ℝ)^k ≤ |x|) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ w : ℂ, ‖w‖ = Real.exp (t*x) →
      1 ≤ ‖signal N u 1 w 0‖ * (N:ℝ)^expense k := by
  obtain ⟨a,ha⟩ := radius_interval hx
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by linarith
  by_contra! h
  let B := 1/(N:ℝ)^expense k
  have hsmall : 1 ≤ B * (N:ℝ)^price 3 k 0 := by
    refine relay (k := k) (a := a) (z := 1) hN (poly_diff N u) (fun _ hw => poly_bound hu hw)
      (by norm_num) (by simp [at_origin hu]) (by unfold B; positivity) ?_
    intro r hr
    obtain ⟨hl,t,ht,rfl⟩ := ha r hr
    obtain ⟨w,hw,hv⟩ := h t ht
    exact ⟨w,hw,hw.trans_le hl,((lt_div_iff₀ (by positivity)).mpr hv).le⟩
  have he : B * (N:ℝ)^price 3 k 0 = 1/(N:ℝ) := by
    unfold B expense
    rw [pow_succ]
    field_simp
  rw [he,le_div_iff₀ hn'] at hsmall
  linarith

/- Aligning the first phase -/

lemma tick (j : ℕ) : ∃ n : ℕ, |time n-j| ≤ 16 := by
  let T := 2*Real.pi/Real.log 2
  have hp : 0 < Real.log 2 := by linarith [log_two_lb]
  have hT : 0 < T := by unfold T;positivity
  have hT' : T ≤ 16 := (div_le_iff₀ hp).mpr (by linarith [log_two_lb,Real.pi_lt_four])
  let n := ⌊(j:ℝ)/T⌋₊
  have hn : (n:ℝ)*T ≤ j := (le_div_iff₀ hT).mp (Nat.floor_le (by positivity))
  have hj : (j:ℝ) < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  refine ⟨n,?_⟩
  rw [show time n = n*T by unfold time T;ring,abs_le]
  constructor <;> linarith

lemma damp_norm {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) : ‖damp t p 0‖ ≤ 1 := by
  rw [damp,ofReal_zero,mul_zero,add_zero,Complex.norm_exp,ofReal_re,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hp

lemma at_tick {N l d : ℕ} {F : Wave} {p q t : ℝ}
    (hf : Packet d F) (ht : t ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ w : ℂ, ‖w‖ = Real.exp (t*offset p q) → 1 ≤ ‖F 1 w 0‖ * (N:ℝ)^l)
    (j : ℕ) :
    ∃ z : ℂ, ‖z‖ ≤ 18 ∧ 1 ≤ ‖F (damp t p 0) (damp t q 0) (z+I*j)‖ * (N:ℝ)^l := by
  obtain ⟨n,hn⟩ := tick j
  let a := t*p/Real.log 2
  have hl : 0 < Real.log 2 := by linarith [log_two_lb]
  have ha : 0 ≤ a := div_nonneg (mul_nonneg ht.1 hp.1) hl.le
  have ha' : a ≤ 2 := (div_le_iff₀ hl).mpr
    (((mul_le_of_le_one_left hp.1 ht.2).trans hp.2).trans (by linarith [log_two_lb]))
  let z := (a:ℂ)+I*((time n:ℂ)-j)
  refine ⟨z,?_,?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_I,one_mul,← ofReal_natCast,← ofReal_sub,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha]
    linarith
  · rw [show z+I*j = 0+((a:ℂ)+I*(time n:ℂ)) by unfold z;ring,hf.move,add_mul,add_mul,
      damp_shift,damp_shift',ofReal_zero,mul_zero,Complex.exp_zero,one_mul,one_mul,
      show turn n = 1 by simpa using turn_int (n:ℤ)]
    apply hu
    rw [norm_mul,turn_norm,mul_one,Complex.norm_exp,ofReal_re]

/- Transferring a complex value to the measurement interval -/

section
variable {N j k l : ℕ} {u : ℕ × ℕ → ℝ} {a b z : ℂ}

lemma reading_upper (hu : prob N u) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ‖signal N u a b ((r:ℂ)+I*j)‖ ≤ reading N u j a b := by
  apply le_csSup _ (Set.mem_image_of_mem _ hr)
  refine ⟨(N:ℝ)^1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  dsimp only
  exact signal_bound hu ha hb (by simpa using hx.2)

def finalCost (k l : ℕ) := price (20*2^k) k l

lemma read_lower (hN : 2 ≤ N) (hu : prob N u) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hz : ‖z‖ ≤ (2:ℝ)^k) (hv : 1 ≤ ‖signal N u a b (z+I*j)‖ * (N:ℝ)^l) :
    1 ≤ reading N u j a b * (N:ℝ)^finalCost k l := by
  let K := (2:ℝ)^k
  have hk : 0 < K := by unfold K;positivity
  have hK : 0 < ‖(K:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk];exact hk
  let f := fun t : ℂ => signal N u a b (t*K+I*j)
  have hf : Differentiable ℂ f := by
    exact ((as_packet hu).diff a b).comp (by fun_prop : Differentiable ℂ (fun t : ℂ => t*K+I*j))
  have hs (t : ℂ) (ht : ‖t‖ = 20) : ‖f t‖ ≤ (N:ℝ)^(20*2^k) := by
    apply signal_bound hu ha hb
    simp only [Complex.add_re,Complex.mul_re,ofReal_re,ofReal_im,Complex.I_re,Complex.I_im,
      natCast_re,natCast_im,mul_zero,zero_mul,sub_zero,add_zero]
    push_cast
    exact mul_le_mul_of_nonneg_right ((Complex.re_le_norm t).trans_eq ht) hk.le
  have h0 : 0 ≤ reading N u j a b :=
    (norm_nonneg _).trans (reading_upper hu ha hb (j := j) (Set.left_mem_Icc.mpr zero_le_one))
  have ht : ‖z/(K:ℂ)‖ ≤ 4 := by
    rw [norm_div,div_le_iff₀ hK,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    exact hz.trans (by linarith)
  apply relay (k := k) (a := 0) hN hf hs ht _ h0
  · intro r hr
    refine ⟨(r:ℂ),?_,?_,?_⟩
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
      have h1 : 1 ≤ K := one_le_pow₀ (by norm_num)
      have hh : r ≤ 0+1/(2*K) := hr.2
      have hh' : 1/(2*K) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    · unfold f
      rw [← ofReal_mul]
      apply reading_upper hu ha hb
      refine ⟨mul_nonneg hr.1 hk.le,?_⟩
      have hh : r ≤ 0+1/(2*K) := hr.2
      rw [zero_add,le_div_iff₀ (by positivity)] at hh
      linarith
  · unfold f
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mp hK.ne')]
    exact hv
end

/- The small tables and the asymptotic range -/

lemma param_choice {δ : ℝ} (hd : 0 < δ) (L : ℕ) :
    ∃ k : ℕ, 1/(2:ℝ)^k ≤ δ ∧ (18:ℝ) ≤ 2^k ∧ (L:ℝ)^3 ≤ (2:ℝ)^k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max (1/δ) (max 18 ((L:ℝ)^3))) (by norm_num : (1:ℝ) < 2)
  obtain ⟨h1,h2,h3⟩ := show 1/δ ≤ (2:ℝ)^k ∧ (18:ℝ) ≤ 2^k ∧ (L:ℝ)^3 ≤ 2^k by
    simpa only [max_le_iff] using hk.le
  rw [div_le_iff₀ hd,mul_comm] at h1
  exact ⟨k,(div_le_iff₀ (by positivity)).mpr h1,h2,h3⟩

lemma witness {p q : ℕ → ℝ} {N k L : ℕ} {u : ℕ × ℕ → ℝ}
    (hN : 2 ≤ N) (hu : prob N u) (hv : Valid p q)
    (h1 : L ≤ N → 1/(2:ℝ)^k ≤ |offset (p N) (q N)|)
    (h2 : (18:ℝ) ≤ 2^k) (h3 : (L:ℝ)^3 ≤ 2^k) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ j ≤ N^3,
      ∃ z : ℂ, ‖z‖ ≤ (2:ℝ)^k ∧
        1 ≤ ‖signal N u (damp t (p N) 0) (damp t (q N) 0) (z+I*j)‖ * (N:ℝ)^expense k := by
  by_cases hn : L ≤ N
  · obtain ⟨t,ht,hr⟩ := good_radius hN hu (h1 hn)
    refine ⟨t,ht,fun j _ => ?_⟩
    obtain ⟨z,hz,hz'⟩ := at_tick (as_packet hu) ht (hv _ hN).1 hr j
    exact ⟨z,hz.trans h2,hz'⟩
  · refine ⟨0,by simp,fun j hj => ⟨-(I*j),?_,?_⟩⟩
    · rw [norm_neg,norm_mul,norm_I,one_mul,Complex.norm_natCast]
      exact (show (j:ℝ) ≤ (L:ℝ)^3 by exact_mod_cast hj.trans (Nat.pow_le_pow_left (by omega : N ≤ L) 3)).trans h3
    · simp only [damp,neg_zero,zero_mul,ofReal_zero,mul_zero,add_zero,Complex.exp_zero,
        neg_add_cancel,at_origin hu,norm_one,one_mul]
      exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))

lemma sufficient {p q : ℕ → ℝ} (hv : Valid p q) (hs : Separated p q) : Protected p q := by
  obtain ⟨δ,hd,L,hl⟩ := hs
  obtain ⟨k,h1,h2,h3⟩ := param_choice hd L
  let A := finalCost k (expense k)
  have hA : 0 < A := by unfold A finalCost price; omega
  refine ⟨(A:ℝ),by positivity,?_⟩
  intro N hN u hu
  obtain ⟨t,ht,h⟩ := witness (L := L) hN hu hv
    (fun hn => by rw [offset_abs]; exact h1.trans (hl N hn)) h2 h3
  refine ⟨t,ht,0,0,fun j hj => ?_⟩
  obtain ⟨z,hz,he⟩ := h j hj
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← one_div,div_le_iff₀ (by positivity)]
  exact read_lower hN hu (damp_norm ht.1 (hv N hN).1.1) (damp_norm ht.1 (hv N hN).2.1) hz he

end Conjectures.TriangleLogSaving.Directions
end

theorem Conjectures.TriangleLogSaving.Uh03 : (open scoped Classical in
let S := fun N : ℕ => (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
 (fun t => 2^t.1 * 3^t.2 ≤ N)
let prob := fun (N : ℕ) (u : ℕ × ℕ → ℝ) => (∀ t ∈ S N, 0 ≤ u t) ∧
 (∑ t ∈ S N, u t) = 1
let R := fun (N : ℕ) (u : ℕ × ℕ → ℝ) (j : ℕ) (z w : ℂ) =>
 sSup ((fun x : ℝ => ‖∑ t ∈ S N, (u t : ℂ)*z^t.1*w^t.2 *
 Complex.exp (((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1*3^t.2))‖) '' Set.Icc 0 1)
∀ p q : ℕ → ℝ, (∀ n : ℕ, 2 ≤ n → p n ∈ Set.Icc 0 1 ∧ q n ∈ Set.Icc 0 1) →
((∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N → ∀ u, prob N u →
 ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ θ φ : ℝ, ∀ j : ℕ, j ≤ N^3 →
 (N:ℝ)^(-A) ≤ R N u j (Complex.exp ((-t*p N:ℝ)+Complex.I*θ))
 (Complex.exp ((-t*q N:ℝ)+Complex.I*φ))) ↔
 (∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → δ ≤ |q n-p n*Real.log 3/Real.log 2|))) := by
  intro S prob R p q hpq
  exact ⟨Conjectures.TriangleLogSaving.Directions.necessary hpq,
    Conjectures.TriangleLogSaving.Directions.sufficient hpq⟩
