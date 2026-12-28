import Mathlib

/-!
For every requested exponent we construct a table defeating any two pairs of phases.
We order a grid of exponent pairs by frequency so that their phases alternate.
Lagrange interpolation gives positive weights with many zeros on a real segment.
The maximum modulus principle then bounds the sum throughout a complex disk.

One factor is small on a fixed open set of phases. A second factor is small on
a fine grid, so a common rotation can put both factors in their respective sets.
Density and compactness give bounded rotation times. Taking powers pays for
those times while preserving the exponential estimates.
-/

noncomputable section
namespace Conjectures.Cuts.UH09
open Finset Complex Filter Topology Metric
open scoped Classical ComplexConjugate

/- Finite probability sums and their products -/

section
abbrev Wave := ℂ → ℂ → ℂ → ℂ

def rate (i j : ℕ) : ℝ := i * Real.log 2 + j * Real.log 3

def atom (i j : ℕ) (z w s : ℂ) : ℂ :=
  z^i * w^j * Complex.exp (s * rate i j)

def Packet (d : ℕ) (F : Wave) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (i j : ι → ℕ) (u : ι → ℝ),
    (∀ t, i t + j t ≤ d) ∧ (∀ t, 0 ≤ u t) ∧ (∑ t, u t) = 1 ∧
    ∀ z w s, F z w s = ∑ t, (u t:ℂ) * atom (i t) (j t) z w s

variable {F G : Wave} {d e : ℕ} {z w s : ℂ}

lemma atom_mul (i j a b : ℕ) (z w s : ℂ) :
    atom i j z w s * atom a b z w s = atom (i+a) (j+b) z w s := by
  have hh : rate (i+a) (j+b) = rate i j + rate a b := by
    unfold rate;push_cast;ring
  rw [atom,atom,atom,hh,ofReal_add,mul_add,Complex.exp_add,pow_add,pow_add]
  ring

lemma Packet.one : Packet 0 (fun _ _ _ => 1) := by
  refine ⟨Unit,inferInstance,fun _ => 0,fun _ => 0,fun _ => 1,by simp,by simp,by simp,?_⟩
  simp [atom,rate]

lemma Packet.mul (hF : Packet d F) (hG : Packet e G) :
    Packet (d+e) (fun z w s => F z w s * G z w s) := by
  obtain ⟨ι,hi,i,j,u,hij,hu,hu1,hf⟩ := hF
  obtain ⟨κ,hk,a,b,v,hab,hv,hv1,hg⟩ := hG
  refine ⟨ι × κ,inferInstance,fun t => i t.1 + a t.2,fun t => j t.1 + b t.2,
    fun t => u t.1 * v t.2,fun t => ?_,fun t => mul_nonneg (hu _) (hv _),?_,?_⟩
  · dsimp only
    have := hij t.1
    have := hab t.2
    omega
  · rw [Fintype.sum_prod_type,← sum_mul_sum,hu1,hv1,one_mul]
  · intro z w s
    dsimp only
    rw [hf,hg,Fintype.sum_prod_type,sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [ofReal_mul,← atom_mul]
    ring

lemma Packet.pow (hF : Packet d F) (m : ℕ) :
    Packet (d*m) (fun z w s => F z w s ^ m) := by
  induction m with
  | zero => simpa using Packet.one
  | succ m ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul hF

lemma Packet.cont (hF : Packet d F) :
    Continuous (fun t : (ℂ × ℂ) × ℂ => F t.1.1 t.1.2 t.2) := by
  obtain ⟨ι,hi,i,j,u,_,_,_,hf⟩ := hF
  simp only [hf,atom]
  fun_prop

lemma Packet.diff (hF : Packet d F) (z w : ℂ) : Differentiable ℂ (F z w) := by
  obtain ⟨ι,hi,i,j,u,_,_,_,hf⟩ := hF
  rw [show F z w = _ from funext (hf z w)]
  unfold atom
  fun_prop
end

section
variable {F : Wave} {d : ℕ} {z w s : ℂ}

lemma rate_le {i j : ℕ} (h : i+j ≤ d) : rate i j ≤ 2*d := by
  have ha := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have hd : (i:ℝ) + j ≤ d := by exact_mod_cast h
  unfold rate
  nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg i),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg j)]

lemma rate_nonneg (i j : ℕ) : 0 ≤ rate i j := by
  unfold rate
  exact add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
    (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))

lemma Packet.bound (hF : Packet d F) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    {B : ℝ} (hb : 0 ≤ B) (hs : s.re ≤ B) :
    ‖F z w s‖ ≤ Real.exp (B*(2*d)) := by
  obtain ⟨ι,hi,i,j,u,hij,hu,hu1,hf⟩ := hF
  rw [hf]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t, u t * Real.exp (B*(2*d)) := by
      refine sum_le_sum fun t _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu t),
        atom,norm_mul,norm_mul,norm_pow,norm_pow,hz,hw,one_pow,one_pow,one_mul,one_mul,
        Complex.norm_exp,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul hs (rate_le (hij t)) (rate_nonneg _ _) hb)) (hu t)
    _ = _ := by rw [← sum_mul,hu1,one_mul]

lemma Packet.move (hF : Packet d F) (z w s t : ℂ) :
    F z w (s+t) = F (z*Complex.exp (t*Real.log 2)) (w*Complex.exp (t*Real.log 3)) s := by
  obtain ⟨ι,hi,i,j,u,_,_,_,hf⟩ := hF
  rw [hf,hf]
  refine sum_congr rfl fun x _ => ?_
  rw [atom,atom,mul_pow,mul_pow,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  have he : (s+t)*(rate (i x) (j x):ℂ) = s*rate (i x) (j x) +
      (i x:ℂ)*(t*Real.log 2) + (j x:ℂ)*(t*Real.log 3) := by
    unfold rate;push_cast;ring
  rw [he,Complex.exp_add,Complex.exp_add]
  ring
end

def cells (N : ℕ) := (range (N+1) ×ˢ range (N+1)).filter
  (fun t => 2^t.1 * 3^t.2 ≤ N)

def prob (N : ℕ) (u : ℕ × ℕ → ℝ) :=
  (∀ t ∈ cells N, 0 ≤ u t) ∧ (∑ t ∈ cells N, u t) = 1

def signal (N : ℕ) (u : ℕ × ℕ → ℝ) (z w s : ℂ) :=
  ∑ t ∈ cells N, (u t:ℂ) * z^t.1 * w^t.2 *
    Complex.exp (s * Real.log ((2:ℝ)^t.1 * 3^t.2))

lemma cell_mem {i j d : ℕ} (h : i+j ≤ d) : (i,j) ∈ cells (4^d) := by
  have hh : d < 4^d := Nat.lt_pow_self (by decide)
  have he : 2^i*3^j ≤ 4^(i+j) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩,
    he.trans (Nat.pow_le_pow_right (by decide) h)⟩

lemma Packet.table {F : Wave} {d : ℕ} (hf : Packet d F) :
    ∃ u, prob (4^d) u ∧ ∀ z w s, signal (4^d) u z w s = F z w s := by
  obtain ⟨ι,hi,i,j,u,hij,hu,hu1,he⟩ := hf
  let v := fun x => (i x,j x)
  let W := fun t => ∑ x ∈ univ.filter (fun x => v x = t), u x
  have hm : ∀ x ∈ (univ : Finset ι), v x ∈ cells (4^d) := fun x _ => cell_mem (hij x)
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

/- Small positive steps for the rotation by log 3 / log 2 -/

def slope : ℝ := Real.log 3 / Real.log 2

lemma log_two_lb : 1/2 ≤ Real.log 2 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  linarith

lemma slope_mul : slope * Real.log 2 = Real.log 3 :=
  div_mul_cancel₀ _ (by linarith [log_two_lb])

lemma slope_gap (a b : ℕ) (hb : 0 < b) : (a:ℝ) ≠ b*slope := by
  intro he
  have hh : (2:ℝ)^a = 3^b := by
    apply Real.log_injOn_pos (by positivity : 0 < (2:ℝ)^a) (by positivity : 0 < (3:ℝ)^b)
    change Real.log ((2:ℝ)^a) = Real.log ((3:ℝ)^b)
    rw [Real.log_pow,Real.log_pow,he,mul_assoc,slope_mul]
  have h : (2:ℕ)^a = 3^b := by exact_mod_cast hh
  have hd : 3 ∣ (3:ℕ)^b := dvd_pow_self 3 hb.ne'
  rw [← h] at hd
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

lemma small_step {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℕ, 0 < b ∧ 0 < (a:ℝ)-b*slope ∧ (a:ℝ)-b*slope < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n from (by positivity : (0:ℝ) < 1/ε).trans hn)
  obtain ⟨b,hb,_,h⟩ := Real.exists_nat_abs_mul_sub_round_le slope hn0
  have hh : 1/((n:ℝ)+1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  let a := (round (b*slope)).toNat
  have hs : 1 ≤ slope := by
    rw [slope,le_div_iff₀ (by linarith [log_two_lb]),one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have ha : (a:ℝ) = round (b*slope) := by
    have hu := (abs_le.mp (abs_sub_round (b*slope))).2
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    have hl : (0:ℝ) ≤ (round (b*slope):ℝ) := by nlinarith
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ round (b*slope) by exact_mod_cast hl)
  rw [← ha] at h
  rcases lt_or_gt_of_ne (slope_gap a b hb) with hl|hl
  · let δ := (b:ℝ)*slope-a
    have hp : 0 < δ := sub_pos.mpr hl
    have h1 : δ < 1 := (le_abs_self _).trans_lt (h.trans_lt (by
      rw [div_lt_iff₀ (by positivity)]
      have : (0:ℝ) < n := by positivity
      linarith))
    let k := ⌊1/δ⌋₊
    have hk : 1 ≤ k := Nat.le_floor (by rw [le_div_iff₀ hp]; norm_num; linarith)
    have hbk : 0 < k*b := Nat.mul_pos hk hb
    refine ⟨k*a+1,k*b,hbk,?_,?_⟩
    · have hne := slope_gap (k*a+1) (k*b) hbk
      apply sub_pos.mpr
      refine lt_of_le_of_ne ?_ hne.symm
      have hk1 := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity : 0 ≤ 1/δ))
      change (k:ℝ)*δ ≤ 1 at hk1
      unfold δ at hk1
      push_cast
      linarith
    · have hk2 : 1 < ((k:ℝ)+1)*δ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (1/δ))
      have he : δ < ε := (le_abs_self _).trans_lt (h.trans_lt hh)
      unfold δ at hk2 he
      push_cast
      linarith
  · refine ⟨a,b,hb,sub_pos.mpr hl,?_⟩
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hl)] at h
    exact h.trans_lt hh

/- Alternating coefficients from Lagrange interpolation -/

section
variable {n : ℕ} {v : ℕ → ℝ}

def denom (n : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ (range (n+1)).erase i, (v i-v j)

lemma denom_sign (hv : StrictAntiOn v (Set.Iio (n+1))) {i : ℕ} (hi : i < n+1) :
    0 < (-1:ℝ)^i * denom n v i := by
  let T := (range (n+1)).erase i
  have he : T.filter (fun j => j < i) = range i := by
    ext j
    simp [T]
    omega
  have hp : (∏ j ∈ T, (if j < i then (-1:ℝ) else 1)) = (-1:ℝ)^i := by
    rw [← prod_filter,he,prod_const,card_range]
  rw [← hp,denom,← prod_mul_distrib]
  refine prod_pos fun j hj => ?_
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  have hji : j < n+1 := mem_range.mp hj'
  split
  · next h => simpa using sub_pos.mpr (hv hji hi h)
  · next h => simpa using sub_pos.mpr (hv hi hji (by omega))

lemma denom_cancel (hv : StrictAntiOn v (Set.Iio (n+1))) {m : ℕ} (hm : m < n) :
    ∑ i ∈ range (n+1), v i ^ m / denom n v i = 0 := by
  have hinj : Set.InjOn v (↑(range (n+1))) := by simpa using hv.injOn
  have hdeg : (Polynomial.X ^ m : Polynomial ℝ).degree < (range (n+1)).card := by
    rw [Polynomial.degree_X_pow,card_range]
    exact_mod_cast (show m < n+1 by omega)
  have he := Lagrange.coeff_eq_sum hinj hdeg
  simpa [denom,Polynomial.coeff_X_pow,hm.ne,hm.ne'] using he.symm

lemma alternator (hv : StrictAntiOn v (Set.Iio (n+1))) :
    ∃ u : ℕ → ℝ, (∀ i < n+1, 0 ≤ u i) ∧ (∑ i ∈ range (n+1), u i) = 1 ∧
      ∀ m < n, ∑ i ∈ range (n+1), u i * (-1:ℝ)^i * v i ^ m = 0 := by
  let b := fun i => (-1:ℝ)^i / denom n v i
  have hb (i : ℕ) (hi : i < n+1) : 0 < b i := by
    exact div_pos_iff.mpr (mul_pos_iff.mp (denom_sign hv hi))
  let C := ∑ i ∈ range (n+1), b i
  have hC : 0 < C := sum_pos (fun i hi => hb i (mem_range.mp hi)) (by simp)
  refine ⟨fun i => b i/C,fun i hi => (div_pos (hb i hi) hC).le,?_,?_⟩
  · rw [← sum_div]
    exact div_self hC.ne'
  · intro m hm
    rw [← zero_div C,← denom_cancel hv hm,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    have he : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
    unfold b
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,he]
    ring
end

section
variable {z : ℂ}
lemma zero_decay {s : Finset ℂ} (hs : ∀ t ∈ s, ‖t‖ ≤ 4)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ t ∈ s, f t = 0)
    {M : ℝ} (hb : ∀ t : ℂ, ‖t‖ = 20 → ‖f t‖ ≤ M)
    (hz : ‖z‖ ≤ 4) : ‖f z‖ * 2^s.card ≤ M := by
  induction s using Finset.induction_on generalizing f M with
  | empty =>
    rw [card_empty,pow_zero,mul_one]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0:ℂ) 20) isBounded_ball hf.diffContOnCl ?_ ?_
    · intro w hw
      exact hb w (by simpa [mem_sphere] using frontier_ball_subset_sphere hw)
    · apply subset_closure
      rw [mem_ball,dist_zero_right]
      linarith
  | @insert x s hx ih =>
    have hfx := h0 x (mem_insert_self _ _)
    have hx4 := hs x (mem_insert_self _ _)
    have hg : Differentiable ℂ (dslope f x) :=
      fun w => ((hf.analyticAt w).dslope x).differentiableAt
    have eq (w : ℂ) : (w-x) * dslope f x w = f w := by
      simpa only [smul_eq_mul,hfx,sub_zero] using sub_smul_dslope f x w
    have hgz (w : ℂ) (hw : w ∈ s) : dslope f x w = 0 := by
      have hwx : w ≠ x := fun e => hx (e ▸ hw)
      exact (mul_eq_zero.mp ((eq w).trans (h0 w (mem_insert_of_mem hw)))).resolve_left
        (sub_ne_zero.mpr hwx)
    have hgb (w : ℂ) (hw : ‖w‖ = 20) : ‖dslope f x w‖ ≤ M / 16 := by
      have hu := hb w hw
      rw [← eq w, norm_mul] at hu
      have hl : 16 ≤ ‖w-x‖ := by linarith [norm_sub_norm_le w x]
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16),mul_comm]
      exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans hu
    have hi := ih (fun w hw => hs w (mem_insert_of_mem hw)) hg hgz hgb
    have ht : ‖z-x‖ ≤ 8 := by linarith [norm_sub_le z x]
    rw [← eq z,norm_mul,card_insert_of_notMem hx,pow_succ]
    calc
      _ ≤ 8 * ‖dslope f x z‖ * (2^s.card * 2) := by gcongr
      _ ≤ M := by linarith
end

/- Decreasing frequencies in successive blocks -/

section
variable {M a b k R : ℕ}

def left (M a k R i : ℕ) := k * ((R-i/M) + a*(M-i % M))
def right (M b k i : ℕ) := k*b*(i % M)

lemma grid_bound (hM : 0 < M) (hR : (a+b)*M ≤ R) (k i : ℕ) :
    left M a k R i + right M b k i ≤ k*(2*R) := by
  unfold left right
  rw [mul_assoc k b,← mul_add]
  apply Nat.mul_le_mul_left
  rw [add_mul] at hR
  have ha := Nat.mul_le_mul_left a (Nat.sub_le M (i % M))
  have hb := Nat.mul_le_mul_left b (Nat.mod_lt i hM).le
  rw [add_assoc,two_mul]
  exact Nat.add_le_add (Nat.sub_le _ _) ((Nat.add_le_add ha hb).trans hR)

lemma left_rate (hM : 0 < M) (k a b : ℕ) {i : ℕ} (hi : i < M*R+1) :
    rate (left M a k R i) (right M b k i) =
      (k:ℝ) * Real.log 2 * ((R:ℝ) + a*M - ((i/M:ℕ):ℝ) -
        ((i % M:ℕ):ℝ) * ((a:ℝ)-b*slope)) := by
  have hi' : i / M ≤ R := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hM,Nat.succ_mul,Nat.mul_comm R]
    omega
  unfold rate left right
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hi',Nat.cast_mul,
    Nat.cast_sub (Nat.mod_lt i hM).le,← slope_mul]
  push_cast
  ring

lemma grid_order (hM : 0 < M) (hk : 0 < k) (h0 : 0 < (a:ℝ)-b*slope)
    (h1 : (M:ℝ)*((a:ℝ)-b*slope) < 1) (R : ℕ) :
    StrictAntiOn (fun i => rate (left M a k R i) (right M b k i)) (Set.Iio (M*R+1)) := by
  intro i hi j hj hij
  dsimp only
  rw [left_rate hM k a b hi,left_rate hM k a b hj]
  have hl : 0 < Real.log 2 := by linarith [log_two_lb]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have he : i/M ≤ j/M := Nat.div_le_div_right hij.le
  rcases he.eq_or_lt with he|he
  · have hg : i % M < j % M := by
      have hh := Nat.mod_add_div i M
      rw [he] at hh
      have := Nat.mod_add_div j M
      omega
    rw [he]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right (by exact_mod_cast hg) h0) _
  · have hf : ((i/M:ℕ):ℝ)+1 ≤ ((j/M:ℕ):ℝ) := by exact_mod_cast he
    have hg : ((i % M:ℕ):ℝ) < M := by exact_mod_cast Nat.mod_lt i hM
    linarith [mul_lt_mul_of_pos_right hg h0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (j % M)) h0.le]

lemma grid_phase {w : ℂ} (hM : Even M) (hw : w^(k*b) = -1) (i : ℕ) :
    w^right M b k i = (-1:ℂ)^i := by
  rw [right,pow_mul,hw]
  have hh : (-1:ℂ)^M = 1 := hM.neg_one_pow
  calc
    _ = (-1:ℂ)^(i % M + M*(i/M)) := by rw [pow_add,pow_mul,hh,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]
end

section
variable {d n : ℕ} {a b : ℕ → ℕ} {z w : ℂ}

def node (n m : ℕ) : ℂ := (m:ℂ)/((n:ℂ)+1)

lemma packet_range (hd : ∀ i < n+1, a i + b i ≤ d)
    (u : ℕ → ℝ) (hu : ∀ i < n+1, 0 ≤ u i) (hs : ∑ i ∈ range (n+1), u i = 1) :
    Packet d (fun z w s => ∑ i ∈ range (n+1), (u i:ℂ) * atom (a i) (b i) z w s) := by
  refine ⟨Fin (n+1),inferInstance,fun t => a t,fun t => b t,fun t => u t,
    fun t => hd t t.isLt,fun t => hu t t.isLt,?_,?_⟩
  · rw [← Fin.sum_univ_eq_sum_range] at hs
    exact hs
  · intro z w s
    exact (Fin.sum_univ_eq_sum_range (fun i => (u i:ℂ) * atom (a i) (b i) z w s) (n+1)).symm

lemma atom_at_node {i : ℕ} (hz : z^a i = 1) (hw : w^b i = (-1:ℂ)^i) (m n : ℕ) :
    atom (a i) (b i) z w (node n m) =
      ((-1:ℝ)^i * Real.exp (rate (a i) (b i) / ((n:ℝ)+1)) ^ m : ℝ) := by
  rw [atom,hz,one_mul,hw,ofReal_mul,ofReal_pow,ofReal_pow,ofReal_neg,ofReal_one,
    Complex.ofReal_exp,← Complex.exp_nat_mul]
  congr 2
  rw [node,ofReal_div,ofReal_add,ofReal_natCast,ofReal_one]
  ring

lemma packet_cancel (hd : ∀ i < n+1, a i + b i ≤ d)
    (hanti : StrictAntiOn (fun i => rate (a i) (b i)) (Set.Iio (n+1))) :
    ∃ F, Packet d F ∧ ∀ z w : ℂ, (∀ i < n+1, z^a i = 1) →
      (∀ i < n+1, w^b i = (-1:ℂ)^i) → ∀ m < n, F z w (node n m) = 0 := by
  let v := fun i => Real.exp (rate (a i) (b i) / ((n:ℝ)+1))
  have hv : StrictAntiOn v (Set.Iio (n+1)) :=
    fun _ hi _ hj hij => Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (hanti hi hj hij) (by positivity))
  obtain ⟨u,hu,hs,hc⟩ := alternator hv
  refine ⟨_,packet_range hd u hu hs,?_⟩
  intro z w hz hw m hm
  have hh := congrArg (fun x : ℝ => (x:ℂ)) (hc m hm)
  rw [ofReal_sum,ofReal_zero] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun i hi => ?_
  rw [atom_at_node (hz i (mem_range.mp hi)) (hw i (mem_range.mp hi)),← ofReal_mul,← mul_assoc]
end

section
variable {d n : ℕ} {F : Wave} {z w s : ℂ}

lemma node_norm {m n : ℕ} (hm : m < n) : ‖node n m‖ ≤ 4 := by
  have he : node n m = (((m:ℝ)/(n+1):ℝ):ℂ) := by unfold node;push_cast;rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have hh : (m:ℝ) < n := by exact_mod_cast hm
  linarith

lemma node_inj (n : ℕ) : Function.Injective (node n) := by
  intro i j h
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  exact_mod_cast (div_left_inj₀ hn).mp h

lemma Packet.decay (hf : Packet d F) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h0 : ∀ m < n, F z w (node n m) = 0)
    {B : ℝ} (hB : (B+40)*d < (n:ℝ)/2) (hs : ‖s‖ ≤ 4) :
    ‖F z w s‖ < Real.exp (-B*d) := by
  have he := zero_decay (s := (range n).image (node n)) (by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    exact node_norm (mem_range.mp hm)) (hf.diff z w)
    (by intro t ht; obtain ⟨m,hm,rfl⟩ := mem_image.mp ht; exact h0 m (mem_range.mp hm))
    (M := Real.exp (20*(2*d))) (fun t ht =>
      hf.bound hz hw (by norm_num) ((Complex.re_le_norm t).trans_eq ht)) hs
  rw [card_image_of_injective _ (node_inj n),card_range] at he
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2:ℝ)^n)
  refine he.trans_lt ?_
  rw [← Real.exp_log (by positivity : 0 < (2:ℝ)^n),← Real.exp_add,Real.exp_lt_exp,Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left log_two_lb (Nat.cast_nonneg n)]
end

/- Open sets of uniformly small values -/

def quiet (F : Wave) (d : ℕ) (B : ℝ) : Set (ℂ × ℂ) :=
  {p | ∀ s : ℂ, ‖s‖ ≤ 4 → ‖F p.1 p.2 s‖ < Real.exp (-B*d)}

lemma Packet.quiet_open {F : Wave} {d : ℕ} (hf : Packet d F) (B : ℝ) :
    IsOpen (quiet F d B) := by
  let V := {q : (ℂ × ℂ) × ℂ | ‖F q.1.1 q.1.2 q.2‖ < Real.exp (-B*d)}
  have ho : IsOpen V := isOpen_lt hf.cont.norm continuous_const
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  have he : ({p} : Set (ℂ × ℂ)) ×ˢ closedBall (0:ℂ) 4 ⊆ V := by
    rintro ⟨q,s⟩ ⟨hq,hs⟩
    change q = p at hq
    subst q
    exact hp s (by simpa using hs)
  obtain ⟨U,W,hU,_,hpu,hw,huw⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall (0:ℂ) 4) ho he
  refine ⟨U,?_,hU,hpu rfl⟩
  intro q hq s hs
  exact @huw (q,s) ⟨hq,hw (by simpa using hs)⟩

lemma grid_packet (B : ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ (d b : ℕ) (F : Wave), 0 < d ∧ 0 < b ∧ Packet d F ∧
      ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → z^k = 1 → w^(k*b) = -1 → (z,w) ∈ quiet F d B := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((B+40)*4*k)
  let M := 2*(m+1)
  have hM : 0 < M := by unfold M;omega
  have hE : Even M := even_two_mul _
  obtain ⟨a,b,hb,h0,h1⟩ := small_step (by positivity : 0 < 1/(M:ℝ))
  have hl : (M:ℝ)*((a:ℝ)-b*slope) < 1 := by
    rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp h1
  let R := (a+b)*M
  have hR : 0 < R := by unfold R;positivity
  have he : (B+40)*((k*(2*R):ℕ):ℝ) < ((M*R:ℕ):ℝ)/2 := by
    have hu : (B+40)*4*k < M := by unfold M;push_cast;linarith
    push_cast
    linarith [mul_lt_mul_of_pos_right hu (show (0:ℝ) < R by positivity)]
  obtain ⟨F,hF,hc⟩ := packet_cancel
    (fun i _ => grid_bound hM (le_refl R) k i) (grid_order hM hk h0 hl R)
  refine ⟨k*(2*R),b,F,by positivity,hb,hF,?_⟩
  intro z w hz hw hzk hwk s hs
  exact hF.decay hz hw (hc z w (fun i _ => by rw [left,pow_mul,hzk,one_pow])
    (fun i _ => grid_phase hE hwk i)) he hs

/- Rotation angles measured in turns -/

def turn (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*(2*Real.pi*I))

lemma turn_cont : Continuous turn :=
  (Complex.continuous_ofReal.mul continuous_const).cexp

lemma turn_norm (x : ℝ) : ‖turn x‖ = 1 := by
  rw [turn,Complex.norm_exp]
  simp

lemma turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  rw [turn,ofReal_add,add_mul,Complex.exp_add];rfl

lemma turn_int (n : ℤ) : turn n = 1 := by
  rw [turn,ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]

lemma turn_zero : turn 0 = 1 := by simp [turn]

lemma turn_half : turn (1/2) = -1 := by
  rw [turn,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

lemma turn_pow (n : ℕ) (x : ℝ) : turn x ^ n = turn (n*x) := by
  rw [turn,← Complex.exp_nat_mul,turn,ofReal_mul,ofReal_natCast,← mul_assoc]

lemma turn_surj {z : ℂ} (hz : ‖z‖ = 1) : ∃ x : ℝ, turn x = z := by
  refine ⟨z.arg/(2*Real.pi),?_⟩
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,ofReal_one,one_mul] at he
  refine Eq.trans ?_ he
  unfold turn
  congr 1
  push_cast
  field_simp

lemma near_turn {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 < (k:ℝ)*ε)
    (x t : ℝ) :
    ∃ r : ℝ, |r| < ε ∧ turn (x+r) ^ k = turn t := by
  have hkp : (0:ℝ) < k := pos_of_mul_pos_left (zero_lt_one.trans hk) hε.le
  let m := round ((k:ℝ)*x-t)
  let r := ((m:ℝ)+t)/k-x
  refine ⟨r,?_,?_⟩
  · have hh : |(k:ℝ)*x-t-m| ≤ 1/2 := abs_sub_round _
    rw [← mul_lt_mul_iff_right₀ hkp,← abs_of_pos hkp,← abs_mul,abs_of_pos hkp]
    rw [show (k:ℝ)*r = -((k:ℝ)*x-t-m) by unfold r;field_simp;ring,abs_neg]
    linarith
  · rw [turn_pow,show (k:ℝ)*(x+r) = (m:ℝ)+t by unfold r;field_simp;ring,
      turn_add,turn_int,one_mul]

/- Approximation along the forward orbit -/

lemma turn_fract (x : ℝ) : turn (Int.fract x) = turn x := by
  calc
    _ = turn (Int.fract x + ↑⌊x⌋) := by rw [turn_add,turn_int,mul_one]
    _ = _ := by rw [add_comm,Int.floor_add_fract]

lemma reach {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ turn t = turn x ∧
      ∃ r : ℝ, |r| < ε ∧ turn (t*slope) = turn (y+r) := by
  obtain ⟨a,b,_,h0,h1⟩ := small_step hε
  let δ := (a:ℝ)-b*slope
  let u := Int.fract x
  let v := Int.fract (u*slope-y)
  let n := ⌊v/δ⌋₊
  let r := v - (n:ℝ)*δ
  have hv : 0 ≤ v := Int.fract_nonneg _
  have hd : 0 < δ := h0
  have hl : (n:ℝ)*δ ≤ v := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hr : v < ((n:ℝ)+1)*δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (v/δ))
  have hu : 0 ≤ u := Int.fract_nonneg _
  refine ⟨u+n*b,by positivity,?_,r,?_,?_⟩
  · rw [turn_add,show (n:ℝ)*b = ((↑(n*b):ℤ):ℝ) by push_cast;rfl,turn_int,mul_one]
    exact turn_fract _
  · rw [abs_of_nonneg (sub_nonneg.mpr hl : 0 ≤ r)]
    change δ < ε at h1
    linarith
  · have hh : (u+(n:ℝ)*b)*slope = y+r+↑(⌊u*slope-y⌋ + ↑(n*a) : ℤ) := by
      unfold r v δ Int.fract
      push_cast
      ring
    rw [hh,turn_add,turn_int,mul_one]

lemma open_reach {V : Set (ℂ × ℂ)} (ho : IsOpen V) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hv : (z,w) ∈ V) :
    ∃ t : ℝ, 0 ≤ t ∧ (turn t,turn (t*slope)) ∈ V := by
  obtain ⟨x,rfl⟩ := turn_surj hz
  obtain ⟨y,rfl⟩ := turn_surj hw
  have hu : IsOpen ((fun r : ℝ => (turn x,turn (y+r))) ⁻¹' V) :=
    ho.preimage (continuous_const.prodMk (turn_cont.comp (continuous_const.add continuous_id)))
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hu 0 (by simpa using hv)
  obtain ⟨t,ht,htx,r,hr,hry⟩ := reach hε x y
  refine ⟨t,ht,?_⟩
  rw [htx,hry]
  exact he (show r ∈ ball (0:ℝ) ε by simpa [Real.norm_eq_abs] using hr)

/- Passing from real to integer heights -/

def time (t : ℝ) : ℝ := t * (2*Real.pi) / Real.log 2

def idx (t : ℝ) := ⌊time t⌋₊

lemma time_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ time t :=
  div_nonneg (mul_nonneg ht (by positivity)) (by linarith [log_two_lb])

lemma time_turn (t : ℝ) :
    Complex.exp (I*(time t:ℂ)*Real.log 2) = turn t ∧
    Complex.exp (I*(time t:ℂ)*Real.log 3) = turn (t*slope) := by
  have h : (Real.log 2:ℂ) ≠ 0 := by
    exact_mod_cast (show Real.log 2 ≠ 0 by linarith [log_two_lb])
  unfold time turn slope
  push_cast
  constructor <;> congr 1 <;> field_simp

def low (F : Wave) (d : ℕ) (B : ℝ) (j : ℕ) (z w : ℂ) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ‖F z w ((x:ℂ)+I*j)‖ ≤ Real.exp (-B*d)

lemma quiet_low {F : Wave} {d : ℕ} {B t : ℝ} {z w : ℂ}
    (hf : Packet d F) (ht : 0 ≤ t)
    (hq : (z * turn t,w * turn (t*slope)) ∈ quiet F d B) :
    low F d B (idx t) z w := by
  intro x hx
  let s : ℂ := (x:ℂ) + I * ((idx t:ℂ) - time t)
  have he : ‖s‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    have hj : (idx t:ℝ) ≤ time t := Nat.floor_le (time_nonneg ht)
    have hj' : time t < (idx t:ℝ)+1 := Nat.lt_floor_add_one _
    rw [norm_mul,norm_I,one_mul,← ofReal_natCast,← ofReal_sub,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1,abs_of_nonpos (sub_nonpos.mpr hj)]
    linarith [hx.2]
  rw [show (x:ℂ)+I*idx t = s + I*(time t:ℂ) by unfold s;ring,
    hf.move,(time_turn t).1,(time_turn t).2]
  exact (hq s he).le

lemma low.pow {F : Wave} {d j : ℕ} {B : ℝ} {z w : ℂ}
    (h : low F d B j z w) (m : ℕ) :
    low (fun z w s => F z w s ^ m) (d*m) B j z w := by
  intro x hx
  dsimp only
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h x hx) m).trans_eq ?_
  rw [← Real.exp_nat_mul,Nat.cast_mul]
  congr 1
  ring

section
variable {d e : ℕ} {F G : Wave} {z w : ℂ} {A : ℝ}

def blend (d e : ℕ) (F G : Wave) : Wave := fun z w s => F z w s ^ e * G z w s ^ d

lemma packet_blend (hf : Packet d F) (hg : Packet e G) :
    Packet (2*(d*e)) (blend d e F G) := by
  rw [two_mul,show d*e+d*e=d*e+e*d by ring]
  exact (hf.pow e).mul (hg.pow d)

lemma quiet_blend (hg : Packet e G) (he : 0 < e)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hq : (z,w) ∈ quiet F d (2*A+8)) :
    (z,w) ∈ quiet (blend d e F G) (2*(d*e)) A := by
  intro s hs
  change ‖F z w s ^ e * G z w s ^ d‖ < _
  have hx : ‖F z w s‖ < Real.exp (-(2*A+8)*d) := hq s hs
  have hy := hg.bound hz hw (by norm_num : (0:ℝ) ≤ 4) ((Complex.re_le_norm s).trans hs)
  rw [norm_mul,norm_pow,norm_pow]
  calc
    _ ≤ ‖F z w s‖ ^ e * Real.exp (4*(2*e)) ^ d := by gcongr
    _ < Real.exp (-(2*A+8)*d) ^ e * Real.exp (4*(2*e)) ^ d :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hx (norm_nonneg _) he.ne') (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
      push_cast
      congr 1
      ring

lemma quiet_blend' (hf : Packet d F) (hd : 0 < d)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hq : (z,w) ∈ quiet G e (2*A+8)) :
    (z,w) ∈ quiet (blend d e F G) (2*(d*e)) A := by
  rw [show blend d e F G = blend e d G F by funext a b s;exact mul_comm _ _,Nat.mul_comm d e]
  exact quiet_blend hf hd hz hw hq
end

/- A fixed open set and a fine grid of phase pairs -/

section
variable {ε B : ℝ} {k d b : ℕ} {F : Wave}

lemma box_aux {V : Set (ℝ × ℝ)} (ho : IsOpen V) (he : ((0:ℝ), (0:ℝ)) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r s : ℝ, |r| < ε → |s| < ε → (r,s) ∈ V := by
  obtain ⟨ε,hε,hr⟩ := Metric.isOpen_iff.mp ho (0,0) he
  refine ⟨ε,hε,fun r s h1 h2 => hr ?_⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  simpa only [Real.dist_eq,sub_zero] using And.intro h1 h2

lemma open_box {U : Set (ℂ × ℂ)} (ho : IsOpen U) {y : ℝ} (he : (turn 0,turn y) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r s : ℝ, |r| < ε → |s| < ε → (turn r,turn (y+s)) ∈ U := by
  have hc : Continuous (fun p : ℝ × ℝ => (turn p.1, turn (y+p.2))) :=
    (turn_cont.comp continuous_fst).prodMk (turn_cont.comp (continuous_const.add continuous_snd))
  have hm : (turn 0,turn (y+0)) ∈ U := by rw [add_zero];exact he
  exact box_aux (ho.preimage hc) hm

lemma first_box (B : ℝ) :
    ∃ (d : ℕ) (F : Wave) (y ε : ℝ), 0 < d ∧ Packet d F ∧ 0 < ε ∧
      ∀ r s : ℝ, |r| < ε → |s| < ε → (turn r,turn (y+s)) ∈ quiet F d B := by
  obtain ⟨d,b,F,hd,hb,hf,hq⟩ := grid_packet B (by decide : 0 < 1)
  let y := (1/2:ℝ)/b
  have hw : turn y ^ (1*b) = -1 := by
    unfold y
    rw [one_mul,turn_pow,mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0),turn_half]
  have he := hq (turn 0) (turn y) (turn_norm _) (turn_norm _) (by rw [pow_one,turn_zero]) hw
  obtain ⟨ε,hε,hr⟩ := open_box (y := y) (hf.quiet_open B) he
  exact ⟨d,F,y,ε,hd,hf,hε,hr⟩

lemma aim {z v : ℂ} (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (hε : 0 < ε) (hk : 1 < (k:ℝ)*ε) (y t : ℝ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (v*a)^k = turn t ∧
      ∃ r : ℝ, |r| < ε ∧ z*a = turn (y+r) := by
  obtain ⟨p,rfl⟩ := turn_surj hz
  obtain ⟨q,rfl⟩ := turn_surj hv
  obtain ⟨r,hr,he⟩ := near_turn hε hk (q+(y-p)) t
  refine ⟨turn (y-p+r),turn_norm _,?_,r,hr,?_⟩
  · rw [← turn_add,← add_assoc,he]
  · rw [← turn_add,show p+(y-p+r) = y+r by ring]

def Twice (P Q : Set (ℂ × ℂ)) :=
  ∀ z w v r : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖v‖ = 1 → ‖r‖ = 1 →
    ∃ a c : ℂ, ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ (z*a,w*c) ∈ P ∧ (v*a,r*c) ∈ Q

lemma two_packets (B : ℝ) :
    ∃ (d e : ℕ) (F G : Wave), 0 < d ∧ 0 < e ∧ Packet d F ∧ Packet e G ∧
      Twice (quiet F d B) (quiet G e B) := by
  obtain ⟨d,F,y,ε,hd,hf,hε,hq⟩ := first_box B
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  rw [div_lt_iff₀ hε] at hk
  have hk0 : 0 < k := by exact_mod_cast pos_of_mul_pos_left (zero_lt_one.trans hk) hε.le
  obtain ⟨e,b,G,he,hb,hg,hq'⟩ := grid_packet B hk0
  have hb' : (1:ℝ) < ((k*b:ℕ):ℝ)*ε := by
    exact hk.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_right k hb) hε.le)
  refine ⟨d,e,F,G,hd,he,hf,hg,?_⟩
  intro z w v r hz hw hv hr
  obtain ⟨a,ha,ha',x,hx,hza⟩ := aim hz hv hε hk 0 0
  obtain ⟨c,hc,hc',t,ht,hwc⟩ := aim hw hr hε hb' y (1/2)
  rw [turn_zero] at ha'
  rw [turn_half] at hc'
  rw [zero_add] at hza
  refine ⟨a,c,ha,hc,?_,hq' _ _ (by rw [norm_mul,hv,ha,one_mul])
    (by rw [norm_mul,hr,hc,one_mul]) ha' hc'⟩
  rw [hza,hwc]
  exact hq _ _ hx ht
end

/- A common finite bound on the hitting times -/

section
variable {d : ℕ} {F : Wave} {B : ℝ}

def cover (F : Wave) (d : ℕ) (B : ℝ) (t : ℝ) : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
  (fun p => ((p.1.1 * turn t, p.1.2 * turn (t*slope)),
             (p.2.1 * turn t, p.2.2 * turn (t*slope)))) ⁻¹'
    (quiet F d B ×ˢ quiet F d B)

lemma Packet.cover_open (hf : Packet d F) (B t : ℝ) : IsOpen (cover F d B t) :=
  ((hf.quiet_open B).prod (hf.quiet_open B)).preimage (by fun_prop)

lemma double_reach (hf : Packet d F) (hh : Twice (quiet F d B) (quiet F d B))
    {z w v r : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (hr : ‖r‖ = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ ((z,w),(v,r)) ∈ cover F d B t := by
  obtain ⟨a,c,ha,hc,h1,h2⟩ := hh _ _ _ _ hz hw hv hr
  let V := (fun x : ℂ × ℂ => ((z*x.1,w*x.2),(v*x.1,r*x.2))) ⁻¹'
    (quiet F d B ×ˢ quiet F d B)
  have ho : IsOpen V := ((hf.quiet_open B).prod (hf.quiet_open B)).preimage (by fun_prop)
  exact open_reach ho ha hc ⟨h1,h2⟩

lemma uniform_low (hf : Packet d F) (hh : Twice (quiet F d B) (quiet F d B)) :
    ∃ J : ℕ, ∀ z w v r : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖v‖ = 1 → ‖r‖ = 1 →
      ∃ j ≤ J, low F d B j z w ∧ low F d B j v r := by
  let C := sphere (0:ℂ) 1
  have hc : IsCompact C := isCompact_sphere _ _
  let U := fun t : Set.Ici (0:ℝ) => cover F d B t
  have hsub : (C ×ˢ C) ×ˢ (C ×ˢ C) ⊆ ⋃ t, U t := by
    rintro ⟨⟨z,w⟩,⟨v,r⟩⟩ ⟨⟨hz,hw⟩,⟨hv,hr⟩⟩
    obtain ⟨t,ht,hu⟩ := double_reach (z := z) (w := w) (v := v) (r := r) hf hh
      (by simpa [C] using hz) (by simpa [C] using hw) (by simpa [C] using hv) (by simpa [C] using hr)
    exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hu⟩
  obtain ⟨s,hs⟩ := ((hc.prod hc).prod (hc.prod hc)).elim_finite_subcover U
    (fun t => hf.cover_open B t) hsub
  refine ⟨s.sup (fun t => idx t),?_⟩
  intro z w v r hz hw hv hr
  have hmem : ((z,w),(v,r)) ∈ (C ×ˢ C) ×ˢ (C ×ˢ C) := by simp [C,hz,hw,hv,hr]
  obtain ⟨t,ht,ht'⟩ := Set.mem_iUnion₂.mp (hs hmem)
  exact ⟨idx t,le_sup (f := fun t : Set.Ici (0:ℝ) => idx t) ht,
    quiet_low hf t.property ht'.1,quiet_low hf t.property ht'.2⟩
end

/- The power construction and the supremum bound -/

def reading (N : ℕ) (u : ℕ × ℕ → ℝ) (j : ℕ) (z w : ℂ) : ℝ :=
  sSup ((fun x : ℝ => ‖signal N u z w ((x:ℂ)+I*j)‖) '' Set.Icc 0 1)

lemma below {D j : ℕ} {u : ℕ × ℕ → ℝ} {F : Wave} {z w : ℂ} {A : ℝ}
    (hd : 0 < D) (hs : ∀ a b t, signal (4^D) u a b t = F a b t)
    (hl : low F D (A*Real.log 4+1) j z w) :
    reading (4^D) u j z w < ((4^D:ℕ):ℝ)^(-A) := by
  refine lt_of_le_of_lt (b := Real.exp (-(A*Real.log 4+1)*D)) ?_ ?_
  · apply csSup_le
    · exact (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)).image _
    · rintro _ ⟨x,hx,rfl⟩
      dsimp only
      rw [hs]
      exact hl x hx
  · rw [Nat.cast_pow,Nat.cast_ofNat,Real.rpow_def_of_pos (by positivity),Real.log_pow,
      Real.exp_lt_exp]
    have : (0:ℝ) < D := by positivity
    linarith

lemma refute_aux (A : ℝ) {d J : ℕ} {F : Wave} (hd : 0 < d) (hf : Packet d F)
    (hu : ∀ z w v r : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖v‖ = 1 → ‖r‖ = 1 →
      ∃ j ≤ J, low F d (A*Real.log 4+1) j z w ∧ low F d (A*Real.log 4+1) j v r) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ u, prob N u ∧
      ∀ z w v r : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖v‖ = 1 → ‖r‖ = 1 →
      ∃ j ≤ N^3, max (reading N u j z w) (reading N u j v r) < (N:ℝ)^(-A) := by
  let m := J+1
  let D := d*m
  have hm : J+1 ≤ D := Nat.le_mul_of_pos_left m hd
  have hd' : 0 < D := by omega
  have hn : D < 4^D := Nat.lt_pow_self (by decide)
  have hj : J ≤ (4^D)^3 := by
    exact (by omega : J ≤ 4^D).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  obtain ⟨u,hp,hs⟩ := (hf.pow m).table
  refine ⟨4^D,by omega,u,hp,?_⟩
  intro z w v r hz hw hv hr
  obtain ⟨j,hj',h1,h2⟩ := hu z w v r hz hw hv hr
  exact ⟨j,hj'.trans hj,max_lt (below hd' hs (h1.pow m)) (below hd' hs (h2.pow m))⟩

theorem obstruction (A : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ u, prob N u ∧
      ∀ z w v r : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖v‖ = 1 → ‖r‖ = 1 →
      ∃ j ≤ N^3, max (reading N u j z w) (reading N u j v r) < (N:ℝ)^(-A) := by
  let B := A*Real.log 4+1
  obtain ⟨d,e,F,G,hd,he,hf,hg,hh⟩ := two_packets (2*B+8)
  let H := blend d e F G
  have hp : Packet (2*(d*e)) H := packet_blend hf hg
  have hu : Twice (quiet H (2*(d*e)) B) (quiet H (2*(d*e)) B) := by
    intro z w v r hz hw hv hr
    obtain ⟨a,c,ha,hc,h1,h2⟩ := hh _ _ _ _ hz hw hv hr
    refine ⟨a,c,ha,hc,?_,?_⟩
    · exact quiet_blend hg he (by rw [norm_mul,hz,ha,one_mul]) (by rw [norm_mul,hw,hc,one_mul]) h1
    · exact quiet_blend' hf hd (by rw [norm_mul,hv,ha,one_mul]) (by rw [norm_mul,hr,hc,one_mul]) h2
  obtain ⟨J,hJ⟩ := uniform_low hp hu
  exact refute_aux A (by positivity) hp hJ

end Conjectures.Cuts.UH09
end

theorem Conjectures.Cuts.Refute8d5065d45f90c74fe0b81865 : ¬ (open scoped Classical in
let S := fun N : ℕ => (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
 (fun t => 2^t.1 * 3^t.2 ≤ N)
let prob := fun (N : ℕ) (u : ℕ × ℕ → ℝ) => (∀ t ∈ S N, 0 ≤ u t) ∧
 (∑ t ∈ S N, u t) = 1
let R := fun (N : ℕ) (u : ℕ × ℕ → ℝ) (j : ℕ) (z w : ℂ) =>
 sSup ((fun x : ℝ => ‖∑ t ∈ S N, (u t : ℂ)*z^t.1*w^t.2 *
 Complex.exp (((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1*3^t.2))‖) '' Set.Icc 0 1)
∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N → ∀ u, prob N u →
∃ z w v r : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ ‖v‖ = 1 ∧ ‖r‖ = 1 ∧
∀ j : ℕ, j ≤ N^3 → (N:ℝ)^(-A) ≤ max (R N u j z w) (R N u j v r)) := by
  rintro ⟨A,_,hA⟩
  obtain ⟨N,hN,u,hu,h⟩ := Conjectures.Cuts.UH09.obstruction A
  obtain ⟨z,w,v,r,hz,hw,hv,hr,hl⟩ := hA N hN u hu
  obtain ⟨j,hj,hlt⟩ := h z w v r hz hw hv hr
  exact (not_le_of_gt hlt) (hl j hj)
