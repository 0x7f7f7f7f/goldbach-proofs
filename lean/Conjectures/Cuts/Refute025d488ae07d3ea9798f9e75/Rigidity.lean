import Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75.Rows
import Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75.Moment

/- Three-bit rigidity by spectral testing and a variance bound on the seven lines. -/

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

namespace Seven
open Trio

def cubeLoss (a b c x y z t : Profile n) : ℝ :=
  gap 0 a x b + gap 0 b y c + gap 0 c z a +
    gap 0 a t y + gap 0 b t z + gap 0 c t x

def cubeSize (a b c x y z t : Profile n) : ℝ :=
  normSq a + normSq b + normSq c + normSq x + normSq y + normSq z + normSq t

def lineLoss (a b c s : Profile n) : ℝ :=
  gap 0 a s b + gap 0 a s c + gap 0 c s b

def proper {Ω : Type} (f : Ω → Profile n) : Prop :=
  ∀ i, admissible (f i) ∧ nested (f i)

structure Sample {Ω : Type} (Y : Trio → Ω → Profile n) (N M : ℝ) : Prop where
  large : 10^12 ≤ N
  pos : 0 < M
  good (f) : proper (Y f)
  separate : M / 2 ≤ ∑' i, distSq (Y first i) (Y second i)
  lines (f g) (h : (f,g) ∈ pairs) :
    ∃ S : Ω → Profile n, proper S ∧
      (∑' i, lineLoss (Y f i) (Y g i) (Y (Trio.add f g) i) (S i)) ≤ M / N^6
  cubes (f g h) (ok : Independent f g h) :
    ∃ x y z t : Ω → Profile n, proper x ∧ proper y ∧ proper z ∧ proper t ∧
      (∑' i, cubeLoss (Y f i) (Y g i) (Y h i) (x i) (y i) (z i) (t i)) ≤ M / N^6 ∧
      (∑' i, cubeSize (Y f i) (Y g i) (Y h i) (x i) (y i) (z i) (t i)) ≤ M * N^2

end Seven

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

namespace Seven
variable {Ω : Type}
structure Near (N M : ℝ) (a b : Ω → Profile n) : Prop where
  left : proper a
  right : proper b
  bound_left : (∑' i, normSq (a i)) ≤ M * N^2 / 10000
  bound_right : (∑' i, normSq (b i)) ≤ M * N^2 / 10000
  move : (∑' i, distSq (a i) (b i)) ≤ M / N^20

end Seven

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

namespace Seven
open Trio

def allowance (r : ℝ) (a b c x y z t : Profile n) : ℝ :=
  500 * r * cubeLoss a b c x y z t + 500 * r⁻¹ * cubeSize a b c x y z t

def mainTerm (a b c : Profile n) :=
  (7/3 : ℝ) * (normSq a + normSq b + normSq c +
    2 * (pairing a b + pairing b c + pairing c a))

theorem size_nonneg (a : Profile n) (na : nested a) : 0 ≤ normSq a := by
  have hh := PairGeom.dist_nonneg_nested a 0 na nested_zero
  simpa [distSq] using hh

private theorem share_le (r : ℝ) (hr : 100 ≤ r) :
    2 * r⁻¹ + (7/3 + 100 * r⁻¹)⁻¹ ≤ 3/7 := by
  have hp : 0 < r := by linarith
  field_simp
  linarith

/- Test a three-coordinate sum against an arbitrary flag. -/
set_option maxHeartbeats 1500000 in
theorem trial (a b c x y z t H : Profile n)
    (ha : admissible a ∧ nested a) (hb : admissible b ∧ nested b)
    (hc : admissible c ∧ nested c) (hx : admissible x ∧ nested x)
    (hy : admissible y ∧ nested y) (hz : admissible z ∧ nested z)
    (ht : admissible t ∧ nested t) (hH : admissible H) (nH : nested H)
    (r : ℝ) (hr : 100 ≤ r) :
    2 * (pairing a H + pairing b H + pairing c H) ≤
      mainTerm a b c + 3/7 * normSq H + allowance r a b c x y z t := by
  have hp : 0 < r := by linarith
  have h₁ := add_pair_bound a b x H ha.1 ha.2 hb.1 hb.2 hx.1 hx.2 hH nH r hp
  have h₂ := add_pair_bound c x t H hc.1 hc.2 hx.1 hx.2 ht.1 ht.2 hH nH r hp
  have h₃ := pair_move_bound t 0 H ht.1 ht.2 admissible_zero nested_zero hH nH
    (7/3 + 100*r⁻¹) (by positivity)
  simp only [pairing_zero_left,distSq,normSq_zero,
    pairing_zero_right,add_zero,mul_zero,sub_zero] at h₃
  have up := triple_energy_upper a b c x y z t ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 hx.1 hx.2
    hy.1 hy.2 hz.1 hz.2 ht.1 ht.2 r (by linarith)
  have hshare := mul_le_mul_of_nonneg_right (share_le r hr) (size_nonneg H nH)
  have fix : 0 ≤ 500 * cubeSize a b c x y z t - 7/3*100*cubeSize a b c x y z t -
      100 * normSq t := by
    unfold cubeSize
    linarith only [size_nonneg a ha.2, size_nonneg b hb.2,size_nonneg c hc.2,
      size_nonneg x hx.2,size_nonneg y hy.2,size_nonneg z hz.2,size_nonneg t ht.2]
  have fix' : 0 ≤ 500 * cubeLoss a b c x y z t - 7/3*100*cubeLoss a b c x y z t -
      gap 0 a x b - gap 0 c t x := by
    unfold cubeLoss
    linarith only [gap_nonneg_origin a b x ha.1 ha.2 hb.1 hb.2 hx.1 hx.2,
      gap_nonneg_origin b c y hb.1 hb.2 hc.1 hc.2 hy.1 hy.2,
      gap_nonneg_origin c a z hc.1 hc.2 ha.1 ha.2 hz.1 hz.2,
      gap_nonneg_origin a y t ha.1 ha.2 hy.1 hy.2 ht.1 ht.2,
      gap_nonneg_origin b z t hb.1 hb.2 hz.1 hz.2 ht.1 ht.2,
      gap_nonneg_origin c x t hc.1 hc.2 hx.1 hx.2 ht.1 ht.2]
  have budget := mul_nonneg (inv_nonneg.mpr hp.le) fix
  have loss := mul_nonneg hp.le fix'
  unfold mainTerm allowance
  unfold cubeSize at budget
  unfold cubeLoss at loss
  unfold cubeSize cubeLoss
  linarith only [h₁,h₂,h₃,up,hshare,budget,loss]

end Seven

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical
open Module

namespace Seven
open Trio

variable {n : ℕ}

/-- Sum a biadditive form on ordered distinct pairs by removing its diagonal. -/
theorem sum_off_diagonal (B : Profile n → Profile n → ℝ)
    (hl : ∀ u v w, B (u + v) w = B u w + B v w)
    (hr : ∀ u v w, B u (v + w) = B u v + B u w)
    (x : Trio → Profile n) :
    ∑ p ∈ pairs, B (x p.1) (x p.2) =
      B (total x) (total x) - ∑ i ∈ points, B (x i) (x i) := by
  let L (w : Profile n) : Profile n →+ ℝ :=
    ⟨⟨fun u => B u w, by
        have h := hl 0 0 w
        rw [zero_add] at h
        linarith⟩, fun u v => hl u v w⟩
  let R (u : Profile n) : Profile n →+ ℝ :=
    ⟨⟨fun w => B u w, by
        have h := hr u 0 0
        rw [zero_add] at h
        linarith⟩, hr u⟩
  have hL : B (total x) (total x) = ∑ i ∈ points, B (x i) (total x) :=
    map_sum (L (total x)) x points
  rw [sum_pairs (fun i j => B (x i) (x j)), hL, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hR : B (x i) (total x) = ∑ j ∈ points, B (x i) (x j) :=
    map_sum (R (x i)) x points
  rw [hR, eq_sub_iff_add_eq]
  exact Finset.sum_erase_add _ _ hi

theorem energy_spread (x : Trio → Profile n) :
    spread x = 14 * power x - 2 * normSq (total x) := by
  unfold spread distSq
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_pairs_swap (fun i _ => normSq (x i)), sum_pairs_first (fun i => normSq (x i)),
    sum_off_diagonal pairing pairing_add_left pairing_add_right x]
  simp only [power, normSq, nsmul_eq_mul]
  push_cast
  ring

end Seven
end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical
open Module

namespace Seven
open Trio

variable {n : ℕ}

def surplus (g : Frame n) (x y : Profile n) :=
  dot (op g x) (op g y) - pairing x y

private theorem dot_swap (A B : Operator n) : dot A B = dot B A :=
  LinearMap.trace_mul_comm ℝ A B

private theorem dot_add_first (A B C : Operator n) :
    dot (A+B) C = dot A C + dot B C := by rw [dot, tr, add_mul, map_add]; rfl

private theorem dot_add_last (A B C : Operator n) :
    dot A (B+C) = dot A B + dot A C := by rw [dot, tr, mul_add, map_add]; rfl

private theorem dot_scale_first (A B : Operator n) (t : ℝ) :
    dot (t • A) B = t * dot A B := by rw [dot, tr, smul_mul_assoc, map_smul, smul_eq_mul]; rfl

private theorem dot_scale_last (A B : Operator n) (t : ℝ) :
    dot A (t • B) = t * dot A B := by rw [dot, tr, mul_smul_comm, map_smul, smul_eq_mul]; rfl

/-- The correction on ordered pairs is the difference of the two total energies. -/
theorem sum_surplus (g : Frame n) (x : Trio → Profile n) (hx : Valid x) :
    ∑ p ∈ pairs, surplus g (x p.1) (x p.2) = sq (op g (total x)) - normSq (total x) := by
  have l (a b c : Profile n) : surplus g (a+b) c = surplus g a c + surplus g b c := by
    rw [surplus, op_add, dot_add_first, pairing_add_left, surplus, surplus]
    ring
  have r (a b c : Profile n) : surplus g a (b+c) = surplus g a b + surplus g a c := by
    rw [surplus, op_add, dot_add_last, pairing_add_right, surplus, surplus]
    ring
  have d (i : Trio) : surplus g (x i) (x i) = 0 := sub_eq_zero.mpr (op_sq g (hx i).2)
  rw [sum_off_diagonal (surplus g) l r x, Finset.sum_eq_zero (fun i _ => d i), sub_zero]
  rfl

/-- The three residuals on a line have sum twice the sum of the three
operators minus three times the common measurement. -/
private theorem variance (g : Frame n) (a b c s : Profile n) :
    0 ≤ 4 * (sq (op g a) + sq (op g b) + sq (op g c)) + 9 * sq (op g s) +
      8 * (dot (op g a) (op g b) + dot (op g a) (op g c) + dot (op g c) (op g b)) -
      12 * (dot (op g a) (op g s) + dot (op g b) (op g s) + dot (op g c) (op g s)) := by
  have h := operator_sq_nonneg (op_symmetric g ((2 : ℝ) • (a+b+c) + (-3 : ℝ) • s))
  simp only [op_add, op_smul, sq, dot_add_first, dot_add_last, dot_scale_first,
    dot_scale_last] at h
  rw [dot_swap (op g b) (op g a), dot_swap (op g c) (op g a),
    dot_swap (op g b) (op g c), dot_swap (op g s) (op g a),
    dot_swap (op g s) (op g b), dot_swap (op g s) (op g c)] at h
  unfold sq
  linarith only [h]

theorem line_bound (g : Frame n) {a b c s : Profile n}
    (ha : admissible a ∧ nested a) (hb : admissible b ∧ nested b)
    (hc : admissible c ∧ nested c) (hs : admissible s ∧ nested s) :
    distSq a b + distSq a c + distSq c b ≤
      3 * (gap 0 a s b + gap 0 a s c + gap 0 c s b) +
      8 * (surplus g a b + surplus g a c + surplus g c b) := by
  have h := variance g a b c s
  rw [op_sq g ha.2, op_sq g hb.2, op_sq g hc.2, op_sq g hs.2] at h
  simp only [gap, distSq, normSq_zero, pairing_zero_left, pairing_zero_right, surplus]
  rw [pairing_comm s b, pairing_comm s c]
  linarith only [h, op_ge g ha.1 hs.1, op_ge g hb.1 hs.1, op_ge g hc.1 hs.1]

end Seven
end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical
open Module

namespace Seven
open Trio

variable {n : ℕ}

private theorem sum_three (f : Trio → Trio → ℝ) :
    ∑ p ∈ pairs, (f p.1 p.2 + f p.1 (Trio.add p.1 p.2) + f (Trio.add p.1 p.2) p.2) =
      3 * ∑ p ∈ pairs, f p.1 p.2 := by
  have h : ∑ p ∈ pairs, f (Trio.add p.1 p.2) p.2 = ∑ p ∈ pairs, f p.1 p.2 := by
    rw [← sum_pairs_swap (fun i j => f (Trio.add i j) j)]
    rw [show (fun p : Trio × Trio => f (Trio.add p.2 p.1) p.1) =
      (fun p => f (Trio.add p.1 p.2) p.1) from funext fun p => by rw [Trio.add_comm]]
    exact (sum_pairs_shear (fun i j => f j i)).trans (sum_pairs_swap f)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_pairs_shear f, h]
  ring

theorem lower (x : Trio → Profile n) (s : Trio → Trio → Profile n) (hx : Valid x)
    (hs : ∀ i j, admissible (s i j) ∧ nested (s i j)) (g : Frame n) :
    56 * power x ≤ 8 * sq (op g (total x)) + 3 * spread x + errors x s := by
  have h := Finset.sum_le_sum (s := pairs) fun p _ =>
    line_bound g (hx p.1) (hx p.2) (hx (Trio.add p.1 p.2)) (hs p.1 p.2)
  rw [sum_three (fun i j => distSq (x i) (x j)), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_three (fun i j => surplus g (x i) (x j)),
    sum_surplus g x hx] at h
  change 3 * spread x ≤ 3 * errors x s + 8 * (3 * (sq (op g (total x)) - normSq (total x))) at h
  linarith only [h, energy_spread x]

end Seven
end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}
open Finset

namespace Seven
open Trio

variable (x : Trio → Profile n)

theorem admissible_total (hx : Valid x) : admissible (total x) := by
  intro U hU
  rw [total,Finsupp.finsetSum_apply]
  exact sum_nonneg fun f _ => (hx f).1 U hU

theorem test_total (H : Profile n) :
    pairing (total x) H = ∑ f ∈ points, pairing (x f) H := by
  unfold total
  induction points using Finset.induction_on with
  | empty => simp
  | @insert f s h ih => rw [sum_insert h, sum_insert h, pairing_add_left, ih]

theorem sum_three_distances :
    ∑ q ∈ bases, (distSq (x q.1) (x q.2.1) + distSq (x q.2.1) (x q.2.2) +
      distSq (x q.2.2) (x q.1)) = 12 * spread x := by
  let d (a b : Trio) := distSq (x a) (x b)
  rw [sum_add_distrib, sum_add_distrib, sum_bases_rotate (fun _ g h => d g h),
    sum_bases_rotate (fun f g _ => d f g), sum_bases_pair d]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, spread,d]
  ring

theorem total_main :
    ∑ q ∈ bases, mainTerm (x q.1) (x q.2.1) (x q.2.2) =
      504 * power x - 28 * spread x := by
  have e (f g h : Trio) : mainTerm (x f) (x g) (x h) =
      7/3 * (3 * (normSq (x f) + normSq (x g) + normSq (x h)) -
        (distSq (x f) (x g) + distSq (x g) (x h) + distSq (x h) (x f))) := by
    unfold mainTerm distSq
    ring
  simp_rw [e]
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_three_distances,
    sum_bases_columns (fun f => normSq (x f)), nsmul_eq_mul]
  norm_num [power]
  ring

/-- Summing independent triples produces the angular bound for the common frame. -/
theorem trial_all {H : Profile n} {b : Trio × Trio × Trio → ℝ}
    (h : ∀ f g k, Independent f g k →
      2 * (pairing (x f) H + pairing (x g) H + pairing (x k) H) ≤
        mainTerm (x f) (x g) (x k) + 3/7 * normSq H + b (f,g,k)) :
    2 * pairing (total x) H ≤
      (7 * power x - 7/18 * spread x + (∑ p ∈ bases, b p)/72) + normSq H := by
  have q := sum_le_sum (s := bases) fun p hp => h p.1 p.2.1 p.2.2 (mem_bases.mp hp)
  rw [← mul_sum, sum_bases_columns (fun f => pairing (x f) H), nsmul_eq_mul,
      sum_add_distrib, sum_add_distrib, total_main, sum_const, bases_card,nsmul_eq_mul] at q
  rw [test_total]
  push_cast at q
  linarith only [q]

theorem point_bound (hx : Valid x) (s : Trio → Trio → Profile n)
    (hs : ∀ f g, admissible (s f g) ∧ nested (s f g))
    (b : Trio × Trio × Trio → ℝ)
    (h : ∀ H : Profile n, admissible H → nested H →
      ∀ f g k, Independent f g k →
      2 * (pairing (x f) H + pairing (x g) H + pairing (x k) H) ≤
        mainTerm (x f) (x g) (x k) + 3/7 * normSq H + b (f,g,k)) :
    spread x ≤ (∑ p ∈ bases, b p) + 9 * errors x s := by
  have bal := balance_of_positioned (positioned n)
  by_contra! lt
  let ε := (spread x - ((∑ p ∈ bases, b p) + 9 * errors x s)) / 144
  have pos : 0 < ε := div_pos (sub_pos.mpr lt) (by norm_num)
  obtain ⟨g,hg⟩ := bal (total x) (admissible_total x hx) _
    (fun H ha hn => trial_all x (b := b) (h H ha hn)) ε pos
  have k := lower x s hx hs g
  unfold ε at hg
  linarith only [hg,k,lt]

end Seven

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

open Finset

namespace Seven
open Trio

variable {Ω : Type} [Finite Ω] {Y : Trio → Ω → Profile n} {N M : ℝ}
namespace Sample

variable (h : Sample Y N M)
include h

omit [Finite Ω] in
theorem error_budget :
    500 * N^4 * (M / N^6) + 500 * (N^4)⁻¹ * (M * N^2) ≤ M / 10^6 := by
  have hn : 10^12 ≤ N := h.large
  have hp : 0 < N := by linarith
  have eq : 500 * N^4 * (M / N^6) + 500 * (N^4)⁻¹ * (M * N^2) = 1000 * M / N^2 := by
    field_simp
    ring
  have b : (1000000000 : ℝ) ≤ N^2 := by
    have ht := pow_le_pow_left₀ (show (0 : ℝ) ≤ 10^12 by norm_num) hn 2
    norm_num at ht
    linarith
  rw [eq,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left b h.pos.le]

omit [Finite Ω] in
theorem line_budget : M / N^6 ≤ M / 10^6 := by
  apply div_le_div_of_nonneg_left h.pos.le (by norm_num)
  exact pow_le_pow_left₀ (by norm_num) (show (10 : ℝ) ≤ N by linarith [h.large]) 6

theorem certificate (p : Trio × Trio × Trio) :
    ∃ b : Ω → ℝ, (∑' i, b i) ≤ M / 10^6 ∧
      ∀ i (H : Profile n), admissible H → nested H → p ∈ bases →
        2 * (pairing (Y p.1 i) H + pairing (Y p.2.1 i) H + pairing (Y p.2.2 i) H) ≤
          mainTerm (Y p.1 i) (Y p.2.1 i) (Y p.2.2 i) + 3/7 * normSq H + b i := by
  obtain ⟨f,g,k⟩ := p
  by_cases hp : (f,g,k) ∈ bases
  · obtain ⟨x,y,z,t,gx,gy,gz,gt,hl,he⟩ := h.cubes f g k (mem_bases.mp hp)
    have hn : 100 ≤ N^4 := by
      exact (show (100:ℝ) ≤ 100^4 by norm_num).trans (pow_le_pow_left₀
        (by norm_num) (by linarith [h.large]) _)
    refine ⟨fun i => allowance (N^4) (Y f i) (Y g i) (Y k i) (x i) (y i) (z i) (t i), ?_,
      fun i _ ha nh _ => trial _ _ _ _ _ _ _ _ (h.good f i) (h.good g i)
        (h.good k i) (gx i) (gy i) (gz i) (gt i) ha nh _ hn⟩
    let _ := Fintype.ofFinite Ω
    rw [tsum_fintype] at hl he ⊢
    simp only [allowance,sum_add_distrib, ← mul_sum]
    refine le_trans ?_ h.error_budget
    exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
      (mul_le_mul_of_nonneg_left he (by positivity))
  · refine ⟨fun _ => 0,?_,fun _ _ _ _ h' => (hp h').elim⟩
    rw [tsum_zero]
    exact div_nonneg h.pos.le (by norm_num)

omit [Finite Ω] in
theorem representatives (f g : Trio) :
    ∃ s : Ω → Profile n, proper s ∧ ((f,g) ∈ pairs →
      (∑' i, lineLoss (Y f i) (Y g i) (Y (Trio.add f g) i) (s i)) ≤ M / 10^6) := by
  by_cases hh : (f,g) ∈ pairs
  · obtain ⟨s,hs,b⟩ := h.lines f g hh
    exact ⟨s,hs,fun _ => b.trans h.line_budget⟩
  · exact ⟨Y f,h.good f,fun hp => (hh hp).elim⟩

theorem impossible : False := by
  let _ := Fintype.ofFinite Ω
  choose b cb tb using h.certificate
  choose s gs cs using h.representatives
  have point (i : Ω) :
      distSq (Y first i) (Y second i) ≤
        (∑ p ∈ bases, b p i) + 9 * errors (fun f => Y f i) (fun f g => s f g i) := by
    let x (f : Trio) := Y f i
    have lb : distSq (Y first i) (Y second i) ≤ spread x := by
      refine single_le_sum (f := fun p : Trio × Trio => distSq (x p.1) (x p.2))
        (fun p _ => PairGeom.dist_nonneg_nested _ _ (h.good p.1 i).2 (h.good p.2 i).2)
        (a := (first,second)) ?_
      exact mem_pairs.mpr (by decide)
    apply lb.trans
    exact point_bound x (fun f => h.good f i) (fun f g => s f g i)
      (fun f g => gs f g i) (fun p => b p i)
      (fun H ha nh f g k ok => tb (f,g,k) i H ha nh (mem_bases.mpr ok))
  have top : (∑ i, ∑ p ∈ bases, b p i) ≤ 168 * (M / 10^6) := by
    rw [sum_comm]
    have q := sum_le_sum (s := bases) fun p _ => cb p
    simpa only [tsum_fintype,sum_const,bases_card,nsmul_eq_mul,Nat.cast_ofNat] using q
  have bot : (∑ i, errors (fun f => Y f i) (fun f g => s f g i)) ≤ 42 * (M / 10^6) := by
    unfold errors
    rw [sum_comm]
    have q := sum_le_sum (s := pairs) fun p hp => cs p.1 p.2 hp
    simpa only [tsum_fintype,lineLoss,sum_const,pairs_card,nsmul_eq_mul,Nat.cast_ofNat] using q
  have hi := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_add_distrib,← mul_sum] at hi
  have sep := h.separate
  rw [tsum_fintype] at sep
  linarith only [h.pos,top,bot,hi,sep]

end Sample
end Seven

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module

variable {n : ℕ}

namespace Seven

variable {Ω : Type} [Finite Ω] {N M : ℝ}
variable {a b x a' b' x' : Ω → Profile n}

omit [Finite Ω] in
private theorem reverse_near (ha : Near N M a a') : Near N M a' a where
  left := ha.right
  right := ha.left
  bound_left := ha.bound_right
  bound_right := ha.bound_left
  move := by
    simpa only [distSq_comm (a' _) (a _)] using ha.move

/-- The Young parameter leaves a common scale for all the mixed terms. -/
private theorem move_one (ha : Near N M a a') (hb : proper b)
    (size : (∑' i, normSq (b i)) ≤ M * N^2 / 10000)
    (hn : 10^12 ≤ N) (hm : 0 < M) :
    (∑' i, pairing (a i) (b i)) - (∑' i, pairing (a' i) (b i)) ≤ M / N^8 := by
  let _ := Fintype.ofFinite Ω
  have h1 : 1 ≤ N := by linarith only [hn]
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one h1
  have hr : 0 < N^10 := by positivity
  have est := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pair_move_bound (a i) (a' i) (b i) (ha.left i).1 (ha.left i).2
      (ha.right i).1 (ha.right i).2 (hb i).1 (hb i).2 (N^10) hr
  have mv := ha.move
  simp only [tsum_fintype] at size mv ⊢
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at est
  have total := est.trans (add_le_add (mul_le_mul_of_nonneg_left mv hr.le)
    (mul_le_mul_of_nonneg_left size (inv_nonneg.mpr hr.le)))
  have e₁ : N^10 * (M / N^20) = M / N^10 := by field_simp
  have e₂ : (N^10)⁻¹ * (M * N^2 / 10000) = M / N^8 / 10000 := by field_simp
  rw [e₁, e₂] at total
  have cost : M / N^10 ≤ M / N^8 :=
    div_le_div_of_nonneg_left hm.le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  linarith only [total, cost, show 0 ≤ M / N^8 by positivity]

private theorem move_both (ha : Near N M a a') (hb : Near N M b b')
    (hn : 10^12 ≤ N) (hm : 0 < M) :
    (∑' i, pairing (a i) (b i)) - (∑' i, pairing (a' i) (b' i)) ≤ 2 * (M / N^8) := by
  have l := move_one ha hb.left hb.bound_left hn hm
  have r := move_one hb ha.right ha.bound_right hn hm
  simp only [pairing_comm (b _) (a' _), pairing_comm (b' _) (a' _)] at r
  linarith only [l, r]

theorem Near.gap (ha : Near N M a a') (hb : Near N M b b') (hx : Near N M x x')
    (hn : 10^12 ≤ N) (hm : 0 < M)
    (g : (∑' i, ReefObstruction.gap 0 (a i) (x i) (b i)) ≤ M / N^20) :
    (∑' i, ReefObstruction.gap 0 (a' i) (x' i) (b' i)) ≤ M / N^6 / 10 := by
  let _ := Fintype.ofFinite Ω
  have h1 : 1 ≤ N := by linarith only [hn]
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one h1
  have init : M / N^20 ≤ M / N^8 :=
    div_le_div_of_nonneg_left hm.le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have room : 1000 * (M / N^8) ≤ M / N^6 := by
    have h2 : 1000 ≤ N^2 := by
      exact le_trans (by linarith only [hn] : (1000 : ℝ) ≤ N) (le_self_pow₀ h1 (by decide))
    exact (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ M / N^8)).trans_eq
      (by field_simp)
  have aa := move_both (reverse_near ha) (reverse_near ha) hn hm
  have bb := move_both (reverse_near hb) (reverse_near hb) hn hm
  have xx := move_both (reverse_near hx) (reverse_near hx) hn hm
  have ab := move_both (reverse_near ha) (reverse_near hb) hn hm
  have ax := move_both ha hx hn hm
  have bx := move_both hb hx hn hm
  simp only [tsum_fintype, gap_eq_formal_dist, distSq, normSq, pairing_add_left,
    pairing_add_right, pairing_comm (b _) (a _), pairing_comm (b' _) (a' _),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at g ⊢
  simp only [tsum_fintype] at aa bb xx ab ax bx
  linarith only [aa, bb, xx, ab, ax, bx, g, init, room, show 0 ≤ M / N^8 by positivity]

theorem Near.apart (ha : Near N M a a') (hb : Near N M b b') (hn : 10^12 ≤ N)
    (hm : 0 < M) (g : M ≤ ∑' i, distSq (a i) (b i)) :
    M / 2 ≤ ∑' i, distSq (a' i) (b' i) := by
  let _ := Fintype.ofFinite Ω
  have h1 : 1 ≤ N := by linarith only [hn]
  have h8 : 1000 ≤ N^8 :=
    le_trans (by linarith only [hn] : (1000 : ℝ) ≤ N) (le_self_pow₀ h1 (by decide))
  have cost := div_le_div_of_nonneg_left hm.le (by norm_num : (0 : ℝ) < 1000) h8
  have aa := move_both ha ha hn hm
  have bb := move_both hb hb hn hm
  have ab := move_both (reverse_near ha) (reverse_near hb) hn hm
  simp only [tsum_fintype, distSq, normSq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at aa bb ab g ⊢
  linarith only [aa, bb, ab, g, cost, hm]

end Seven

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

namespace NormalBoard.Spread

variable {I R : Type} [Fintype I] [Fintype R] {s : Slots I}
  {X : Finset I → BitRows I R → Profile n} {N M : ℝ}

/-- The pairing with the first singleton, summed over all samples. -/
def test (s : Slots I) (X : Finset I → BitRows I R → Profile n) (A : Finset I) : ℝ :=
  ∑ x, pairing (X A x) (X {s.a} x)

theorem signal_sum (h : NormalBoard s X N M) :
    ∑ x, normSq (X {s.a} x) = M := by
  simpa only [tsum_fintype, distSq, normSq_zero, pairing_zero_right, add_zero, mul_zero,
    sub_zero] using h.1.signal

omit [Fintype I] [Fintype R] in
theorem young_cost (h : NormalBoard s X N M) :
    N^8 * (M / N^20) + (N^8)⁻¹ * M ≤ M / N^3 := by
  have hn : 2 ≤ N := by linarith only [h.1.large]
  have hp : 0 < N := by linarith only [hn]
  have hf : 1 + N^4 ≤ N^9 := by
    have hone : 1 ≤ N^4 := one_le_pow₀ (by linarith only [hn])
    have htwo : 2 ≤ N^5 := hn.trans (le_self_pow₀ (by linarith only [hn]) (by decide))
    rw [show 9 = 4 + 5 from rfl, pow_add]
    linarith only [hone, mul_le_mul_of_nonneg_left htwo (show 0 ≤ N^4 by positivity)]
  have he : N^8 * (M / N^20) + (N^8)⁻¹ * M = M * (1 + N^4) / N^12 := by
    field_simp
  rw [he]
  calc
    _ ≤ M * N^9 / N^12 := by gcongr; exact h.1.pos.le
    _ = M / N^3 := by field_simp

omit [Fintype I] [Fintype R] in
theorem tol_small (h : NormalBoard s X N M) : M / N^3 ≤ M / 100 := by
  have hn : 100 ≤ N := by linarith only [h.1.large]
  exact div_le_div_of_nonneg_left h.1.pos.le (by norm_num)
    (hn.trans (le_self_pow₀ (by linarith only [hn]) (by decide)))

/-- A single renaming changes a test pairing by at most the Young budget. -/
theorem rename_test (h : NormalBoard s X N M) (i : I) (q : Equiv.Perm I) :
    2 * (test s X {i} - ∑ x, pairing (X {q i} (permute q x)) (X {s.a} x)) ≤ M / N^3 := by
  have hn : 0 < N := by linarith only [h.1.large]
  have hr := h.1.rename i q
  rw [tsum_fintype] at hr
  have hp (x : BitRows I R) := pair_move_bound (X {i} x) (X {q i} (permute q x))
    (X {s.a} x) (h.2 _ _).1 (h.2 _ _).2 (h.2 _ _).1 (h.2 _ _).2
    (h.2 _ _).1 (h.2 _ _).2 (N^8) (by positivity)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, signal_sum h] at ht
  exact ht.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hr (show 0 ≤ N^8 by positivity)) le_rfl).trans (young_cost h))

theorem test_column (h : NormalBoard s X N M) (i : I) (hi : i ≠ s.a) :
    2 * (test s X {s.b} - test s X {i}) ≤ M / N^3 := by
  let q := Equiv.swap s.b i
  have hqa : q s.a = s.a := Equiv.swap_apply_of_ne_of_ne s.ab hi.symm
  have hqb : q s.b = i := Equiv.swap_apply_left _ _
  have fixed (x : BitRows I R) : X {s.a} x = X {s.a} (permute q x) := by
    apply h.1.read
    intro r
    change x r s.a = x r (q.symm s.a)
    rw [q.symm_apply_eq.mpr hqa.symm]
  have eq : (∑ x, pairing (X {q s.b} (permute q x)) (X {s.a} x)) = test s X {i} := by
    rw [hqb]
    refine Eq.trans (Finset.sum_congr rfl (fun x _ => congrArg
      (pairing (X {i} (permute q x))) (fixed x))) ?_
    exact Equiv.sum_comp (permute q) (fun x => pairing (X {i} x) (X {s.a} x))
  rw [← eq]
  exact rename_test h s.b q

theorem energy_column (h : NormalBoard s X N M) (i : I) :
    M - M / N^3 ≤ ∑ x, normSq (X {i} x) := by
  let q := Equiv.swap s.a i
  have hq : q s.a = i := Equiv.swap_apply_left _ _
  have hm := rename_test h s.a q
  have he : test s X {s.a} = M := signal_sum h
  rw [hq, he] at hm
  have hd := Finset.sum_nonneg (s := Finset.univ) (fun x _ =>
    PairGeom.dist_nonneg_nested (X {i} (permute q x)) (X {s.a} x)
      (h.2 _ _).2 (h.2 _ _).2)
  unfold distSq at hd
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    signal_sum h, Equiv.sum_comp (permute q) (fun x => normSq (X {i} x))] at hd
  linarith only [hd,hm]

end NormalBoard.Spread

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

namespace NormalBoard.Spread

variable {I R : Type} [Fintype I] [Fintype R] {s : Slots I}
  {X : Finset I → BitRows I R → Profile n} {N M : ℝ}

theorem test_union (h : NormalBoard s X N M) (A B : Finset I) (hd : Disjoint A B) :
    2 * (test s X A + test s X B - test s X (A ∪ B)) ≤ M / N^3 := by
  have hn : 0 < N := by linarith only [h.1.large]
  have hq : ∑ x, gap 0 (X A x) (X (A ∪ B) x) (X B x) ≤ M / N^20 := by
    simpa only [tsum_fintype, gap] using h.1.rect A B hd
  have hp (x : BitRows I R) := add_pair_bound (X A x) (X B x) (X (A ∪ B) x)
    (X {s.a} x) (h.2 _ _).1 (h.2 _ _).2 (h.2 _ _).1 (h.2 _ _).2
    (h.2 _ _).1 (h.2 _ _).2 (h.2 _ _).1 (h.2 _ _).2 (N^8) (by positivity)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, signal_sum h] at ht
  exact ht.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hq (show 0 ≤ N^8 by positivity)) le_rfl).trans (young_cost h))

/-- Successive joins charge a fixed error per column. -/
theorem test_accumulate (h : NormalBoard s X N M) (A : Finset I) (hA : A.Nonempty) :
    2 * (∑ i ∈ A, test s X {i}) ≤ 2 * test s X A + (A.card : ℝ) * (M / N^3) := by
  induction A using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hA).elim
  | @insert i A hi ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have hm := h.1.pos
      have hn : 0 < N := by linarith only [h.1.large]
      rw [show insert i (∅ : Finset I) = {i} from rfl, Finset.sum_singleton, Finset.card_singleton,
        Nat.cast_one, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    have hu := test_union h {i} A (Finset.disjoint_singleton_left.mpr hi)
    rw [Finset.singleton_union] at hu
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith only [hu, ih hne]

theorem test_upper (h : NormalBoard s X N M) (A : Finset I) :
    2 * test s X A ≤ N * M / 50 := by
  have hn : 0 < N := by linarith only [h.1.large]
  have hu : ∑ x, normSq (X A x) ≤ M * N^2 / 10000 := by
    simpa only [tsum_fintype, distSq, normSq_zero, pairing_zero_right, add_zero, mul_zero,
      sub_zero] using h.1.upper A
  have hp (x : BitRows I R) := pair_move_bound (X A x) 0 (X {s.a} x)
    (h.2 _ _).1 (h.2 _ _).2 admissible_zero nested_zero (h.2 _ _).1 (h.2 _ _).2
    ((N/100)⁻¹) (by positivity)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  simp only [distSq, pairing_zero_left, pairing_zero_right, normSq_zero, add_zero, mul_zero,
    sub_zero, inv_inv, Finset.sum_add_distrib, ← Finset.mul_sum, signal_sum h] at ht
  refine ht.trans ?_
  calc
    _ ≤ (N/100)⁻¹ * (M * N^2 / 10000) + N / 100 * M := add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl
    _ = N * M / 50 := by
      field_simp
      ring

theorem test_pair (h : NormalBoard s X N M) : test s X {s.b} ≤ M / 4 := by
  by_contra! hbig
  have hm := h.1.pos
  have hn : 0 < N := by linarith only [h.1.large]
  have hsmall := tol_small h
  have hl (i : I) : M / 5 ≤ test s X {i} := by
    by_cases hi : i = s.a
    · rw [hi, show test s X {s.a} = M from signal_sum h]
      linarith only [hm]
    · linarith only [test_column h i hi, hsmall, hbig, hm]
  have hcard : (Finset.univ : Finset I).card = Nat.card I := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  have hac := test_accumulate h Finset.univ ⟨s.a,Finset.mem_univ _⟩
  rw [Finset.sum_const, nsmul_eq_mul, hcard, h.1.card] at hsum
  rw [hcard, h.1.card] at hac
  linarith only [hsum, hac, test_upper h Finset.univ, mul_pos hn hm,
    mul_le_mul_of_nonneg_left hsmall hn.le]

end NormalBoard.Spread

open NormalBoard.Spread in
theorem NormalBoard.spread_lower {I R : Type} [Finite I] [Finite R] {s : Slots I}
    {X : Finset I → BitRows I R → Profile n} {N M : ℝ} (h : NormalBoard s X N M) :
    M ≤ ∑' x, distSq (X {s.a} x) (X {s.b} x) := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite R
  have hp := test_pair h
  unfold test at hp
  rw [tsum_fintype]
  simp only [distSq, pairing_comm (X {s.a} _) (X {s.b} _), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, signal_sum h]
  linarith only [hp, energy_column h s.b, tol_small h, h.1.pos]

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

namespace NormalBoard.Sampling
open Seven

variable {I R : Type} {s : Slots I} {X : Finset I → BitRows I R → Profile n} {N M : ℝ}

/-- Use the first singleton as the common reader for all seven forms. -/
def sample (s : Slots I) (X : Finset I → BitRows I R → Profile n)
    (f : Trio) (x : BitRows I R) : Profile n :=
  X {s.a} (fun r => Function.update (x r) s.a (s.column f x r))

theorem sample_proper (h : NormalBoard s X N M) (f : Trio) :
    proper (sample s X f) := fun _ => h.2 _ _

def pull (X : Finset I → BitRows I R → Profile n)
    (p : Equiv.Perm (BitRows I R)) (A : Finset I) (x : BitRows I R) : Profile n :=
  X A (p x)

theorem pull_proper (h : NormalBoard s X N M) (p : Equiv.Perm (BitRows I R)) (A : Finset I) :
    proper (pull X p A) := fun _ => h.2 _ _

theorem pull_bound (h : NormalBoard s X N M) (p : Equiv.Perm (BitRows I R)) (A : Finset I) :
    (∑' x, normSq (pull X p A x)) ≤ M * N^2 / 10000 := by
  unfold pull
  rw [Equiv.tsum_eq p (fun x => normSq (X A x))]
  simpa only [distSq, normSq_zero, pairing_zero_right, add_zero, mul_zero, sub_zero] using
    h.1.upper A

theorem near_pull (h : NormalBoard s X N M) (p : Equiv.Perm (BitRows I R)) (A : Finset I) :
    Near N M (pull X p A) (pull X p A) := by
  refine ⟨pull_proper h p A, pull_proper h p A, pull_bound h p A, pull_bound h p A, ?_⟩
  have hd (a : Profile n) : distSq a a = 0 := by unfold distSq normSq; ring
  simp only [hd, tsum_zero]
  exact div_nonneg h.1.pos.le (by positivity)

/-- Renaming the selected column to the first slot gives the same
    observation as overwriting that slot with the selected form. -/
theorem near_column (h : NormalBoard s X N M) (p : Equiv.Perm (BitRows I R))
    (i : I) (f : Trio) (hc : ∀ x r, p x r i = s.column f x r) :
    Near N M (pull X p {i}) (sample s X f) := by
  let q := Equiv.swap i s.a
  have hq : q i = s.a := Equiv.swap_apply_left _ _
  have he : sample s X f = pull X (p.trans (permute q)) {q i} := by
    funext x
    rw [hq]
    apply h.1.read
    intro r
    change Function.update (x r) s.a (s.column f x r) s.a = p x r (q.symm s.a)
    rw [Function.update_self, q.symm_apply_eq.mpr hq.symm, hc]
  rw [he]
  refine ⟨pull_proper h _ _, pull_proper h _ _, pull_bound h _ _, pull_bound h _ _, ?_⟩
  unfold pull
  simp only [Equiv.trans_apply]
  rw [Equiv.tsum_eq p (fun x => distSq (X {i} x) (X {q i} (permute q x)))]
  exact h.1.rename i q

theorem near_shear (h : NormalBoard s X N M) (p : Equiv.Perm (BitRows I R))
    (q : Equiv.Perm Trio) (hq : Trio.OnPair q) :
    Near N M (pull X (p.trans (s.onTape q)) s.pair) (pull X p s.pair) := by
  refine ⟨pull_proper h _ _, pull_proper h _ _, pull_bound h _ _, pull_bound h _ _, ?_⟩
  unfold pull
  simp only [Equiv.trans_apply]
  rw [Equiv.tsum_eq p (fun x => distSq (X s.pair (s.onTape q x)) (X s.pair x))]
  simp_rw [distSq_comm (X s.pair (s.onTape q _))]
  exact h.1.shear q hq

theorem pull_rect (h : NormalBoard s X N M) (p : Equiv.Perm (BitRows I R))
    (A B C : Finset I) (hd : Disjoint A B) (he : A ∪ B = C) :
    (∑' x, gap 0 (pull X p A x) (pull X p C x) (pull X p B x)) ≤ M / N^20 := by
  subst C
  unfold pull
  rw [Equiv.tsum_eq p (fun x => gap 0 (X A x) (X (A ∪ B) x) (X B x))]
  exact h.1.rect A B hd

end NormalBoard.Sampling

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

namespace NormalBoard.Sampling
open Seven

variable {I R : Type} {s : Slots I} {X : Finset I → BitRows I R → Profile n} {N M : ℝ}

variable [Finite I] [Finite R]

theorem pair_face (h : NormalBoard s X N M) (p : Equiv.Perm (BitRows I R))
    (f g : Trio) (hf : ∀ x r, p x r s.a = s.column f x r)
    (hg : ∀ x r, p x r s.b = s.column g x r) {S : BitRows I R → Profile n}
    (hs : Near N M (pull X p s.pair) S) :
    (∑' x, gap 0 (sample s X f x) (S x) (sample s X g x)) ≤ M / N^6 / 10 := by
  exact (near_column h p s.a f hf).gap (near_column h p s.b g hg) hs h.1.large h.1.pos
    (pull_rect h p {s.a} {s.b} s.pair (by simp [s.ab]) (by simp [Slots.pair]))

/-- All three sides of the line use the same witness. The left and right
    shears transport the two remaining rectangles back to it. -/
theorem sample_lines (h : NormalBoard s X N M) (f g : Trio) (fg : (f,g) ∈ Trio.pairs) :
    ∃ S : BitRows I R → Profile n, proper S ∧
      (∑' x, lineLoss (sample s X f x) (sample s X g x)
        (sample s X (Trio.add f g) x) (S x)) ≤ M / N^6 := by
  obtain ⟨hf,hg,hfg⟩ := Trio.mem_pairs.mp fg
  obtain ⟨k,ok⟩ := Trio.complete hf hg hfg
  let p : Equiv.Perm (BitRows I R) := s.changeBasis ok
  refine ⟨pull X p s.pair, pull_proper h _ _, ?_⟩
  have hab := pair_face h p f g (s.changeBasis_a ok) (s.changeBasis_b ok) (near_pull h p s.pair)
  have hac := pair_face h (p.trans (s.onTape Trio.xorRight)) f (Trio.add f g)
    (fun x r => congrArg Prod.fst (s.xorRight_changeBasis ok x r))
    (fun x r => congrArg (fun y : Trio => y.2.1) (s.xorRight_changeBasis ok x r))
    (near_shear h p Trio.xorRight Trio.xorRight_pair)
  have hcb := pair_face h (p.trans (s.onTape Trio.xorLeft)) (Trio.add f g) g
    (fun x r => congrArg Prod.fst (s.xorLeft_changeBasis ok x r))
    (fun x r => congrArg (fun y : Trio => y.2.1) (s.xorLeft_changeBasis ok x r))
    (near_shear h p Trio.xorLeft Trio.xorLeft_pair)
  let _ := Fintype.ofFinite (BitRows I R)
  simp only [lineLoss, tsum_fintype, Finset.sum_add_distrib] at hab hac hcb ⊢
  have hm := h.1.pos
  linarith only [hab, hac, hcb, show 0 ≤ M / N^6 by positivity]

theorem sample_separate (h : NormalBoard s X N M) :
    M / 2 ≤ ∑' x, distSq (sample s X Trio.first x) (sample s X Trio.second x) := by
  let p := Equiv.refl (BitRows I R)
  have ha := near_column h p s.a Trio.first (fun x r => congrFun (s.column_first x).symm r)
  have hb := near_column h p s.b Trio.second (fun x r => congrFun (s.column_second x).symm r)
  exact ha.apart hb h.1.large h.1.pos h.spread_lower

end NormalBoard.Sampling

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

namespace NormalBoard.Sampling
open Seven

variable {I R : Type} {s : Slots I} {X : Finset I → BitRows I R → Profile n} {N M : ℝ}

/-- A single change of basis supplies all four nonsingleton vertices.
    Only the three singleton functions need to move. -/
theorem sample_cubes [Finite I] [Finite R] (h : NormalBoard s X N M)
    (f g k : Trio) (ok : Trio.Independent f g k) :
    ∃ u v w t : BitRows I R → Profile n, proper u ∧ proper v ∧ proper w ∧ proper t ∧
      (∑' x, cubeLoss (sample s X f x) (sample s X g x) (sample s X k x)
        (u x) (v x) (w x) (t x)) ≤ M / N^6 ∧
      (∑' x, cubeSize (sample s X f x) (sample s X g x) (sample s X k x)
        (u x) (v x) (w x) (t x)) ≤ M * N^2 := by
  let p : Equiv.Perm (BitRows I R) := s.changeBasis ok
  have a := near_column h p s.a f (s.changeBasis_a ok)
  have b := near_column h p s.b g (s.changeBasis_b ok)
  have c := near_column h p s.c k (s.changeBasis_c ok)
  have u := near_pull h p s.pair
  have v := near_pull h p {s.b,s.c}
  have w := near_pull h p {s.c,s.a}
  have t := near_pull h p s.triple
  refine ⟨_, _, _, _, u.right, v.right, w.right, t.right, ?_, ?_⟩
  · have g1 := a.gap b u h.1.large h.1.pos (pull_rect h p {s.a} {s.b} s.pair
      (by simp [s.ab]) (by simp [Slots.pair]))
    have g2 := b.gap c v h.1.large h.1.pos (pull_rect h p {s.b} {s.c} {s.b,s.c}
      (by simp [s.bc]) (by simp))
    have g3 := c.gap a w h.1.large h.1.pos (pull_rect h p {s.c} {s.a} {s.c,s.a}
      (by simp [s.ac.symm]) (by simp))
    have g4 := a.gap v t h.1.large h.1.pos (pull_rect h p {s.a} {s.b,s.c} s.triple
      (by simp [s.ab,s.ac]) (by ext i; simp [Slots.triple]; tauto))
    have g5 := b.gap w t h.1.large h.1.pos (pull_rect h p {s.b} {s.c,s.a} s.triple
      (by simp [s.bc,s.ab.symm]) (by ext i; simp [Slots.triple]; tauto))
    have g6 := c.gap u t h.1.large h.1.pos (pull_rect h p {s.c} s.pair s.triple
      (by simp [Slots.pair,s.ac.symm,s.bc.symm]) (by ext i; simp [Slots.pair,Slots.triple]; tauto))
    let _ := Fintype.ofFinite (BitRows I R)
    simp only [cubeLoss, tsum_fintype, Finset.sum_add_distrib] at g1 g2 g3 g4 g5 g6 ⊢
    have hm := h.1.pos
    linarith only [g1,g2,g3,g4,g5,g6, show 0 ≤ M / N^6 by positivity]
  · have ha := a.bound_right
    have hb := b.bound_right
    have hc := c.bound_right
    have hu := u.bound_right
    have hv := v.bound_right
    have hw := w.bound_right
    have ht := t.bound_right
    let _ := Fintype.ofFinite (BitRows I R)
    simp only [cubeSize, tsum_fintype, Finset.sum_add_distrib] at ha hb hc hu hv hw ht ⊢
    linarith only [ha,hb,hc,hu,hv,hw,ht,mul_nonneg h.1.pos.le (sq_nonneg N)]

end NormalBoard.Sampling

open NormalBoard.Sampling in
theorem NormalBoard.seven {I R : Type} [Finite I] [Finite R] {s : Slots I}
    {X : Finset I → BitRows I R → Profile n} {N M : ℝ} (h : NormalBoard s X N M) :
    ∃ Y : Trio → BitRows I R → Profile n, Seven.Sample Y N M :=
  ⟨sample s X, h.1.large, h.1.pos, sample_proper h, sample_separate h,
    sample_lines h, sample_cubes h⟩

end ReefObstruction
end
