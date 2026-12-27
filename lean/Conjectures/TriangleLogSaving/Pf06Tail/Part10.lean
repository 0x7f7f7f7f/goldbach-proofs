import Conjectures.TriangleLogSaving.Pf06Tail.Part09
import Conjectures.TriangleLogSaving.Pf06Tail.Part08

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

structure Primitive (P H : ℝ → ℝ) : Prop where
  boundP : ∀ z, 0 ≤ z → |P z| ≤ envelope z
  boundH : ∀ z, 0 ≤ z → |H z| ≤ envelope z
  change : ∀ a b, 0 ≤ a → a ≤ b → |H b - H a| ≤ envelope a - envelope b
  deriv : ∀ c x, HasDerivAt (fun t => t * P (c*t^4)) (H (c*x^4)) x

theorem first_primitive : Primitive (fun z => exp (-z)) psi :=
  ⟨fun _ => envelope_zero,fun _ => envelope_first,
    fun _ _ a b => (envelope_change a b).1,scaled_deriv⟩

theorem second_primitive : Primitive psi bend :=
  ⟨fun _ => envelope_first,fun _ => envelope_second,
    fun _ _ a b => (envelope_change a b).2,bend_deriv⟩

variable {P H : ℝ → ℝ}

theorem Primitive.step (h : Primitive P H) {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    |H (c*(x+1)^4) - ((x+1)*P (c*(x+1)^4) - x*P (c*x^4))| ≤
      envelope (c*x^4) - envelope (c*(x+1)^4) := by
  let F (t : ℝ) := t * P (c*t^4)
  have f : Continuous F :=
    continuous_iff_continuousAt.mpr fun t => (h.deriv c t).continuousAt
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope F (fun t => H (c*t^4))
    (show x < x+1 by linarith) f.continuousOn (fun t _ => h.deriv c t)
  rw [show x+1-x=1 by ring,div_one] at e
  unfold F at e
  rw [← e]
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hz.1.le 4) hc
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.trans hz.1.le) hz.2.le 4) hc
  exact (h.change _ _ (by positivity) b).trans
    (sub_le_sub (envelope_anti (by positivity) a) le_rfl)

theorem Primitive.sum (h : Primitive P H) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    |∑ i ∈ range (m+1), H (c*((i:ℝ)+1)^4)| ≤
      3*envelope c + (m+1:ℝ)*envelope (c*((m:ℝ)+1)^4) := by
  let a (i : ℕ) := ((i:ℝ)+1) * P (c*((i:ℝ)+1)^4)
  let b (i : ℕ) := envelope (c*((i:ℝ)+1)^4)
  let g (i : ℕ) := H (c*((i:ℝ)+1)^4)
  have z : |∑ i ∈ range m, (g (i+1) - (a (i+1)-a i))| ≤
      ∑ i ∈ range m, (b i - b (i+1)) := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    refine sum_le_sum fun i _ => ?_
    simp only [g,a,b,Nat.cast_add,Nat.cast_one]
    exact h.step hc (by positivity)
  rw [sum_sub_distrib,sum_range_sub,sum_range_sub'] at z
  have u : |a m| ≤ ((m:ℝ)+1)*envelope (c*((m:ℝ)+1)^4) := by
    rw [show a m = _ from rfl,abs_mul,abs_of_pos (by positivity : (0:ℝ) < m+1)]
    exact mul_le_mul_of_nonneg_left (h.boundP _ (by positivity)) (by positivity)
  have v : |a 0| ≤ envelope c := by simpa [a] using h.boundP c hc
  have w : |g 0| ≤ envelope c := by simpa [g] using h.boundH c hc
  have e : b 0 = envelope c := by simp [b]
  have r : 0 ≤ b m := (envelope_pos (by positivity)).le
  change |∑ i ∈ range (m+1), g i| ≤ _
  rw [sum_range_succ']
  rw [abs_le] at u v w z ⊢
  constructor <;> linarith

theorem Primitive.total (h : Primitive P H) {c t : ℝ} {n : ℕ}
    (hc : 0 < c) (ht : 2 ≤ t) (hn : 1 ≤ n) (hcn : 1 ≤ c*n) :
    |∑ i ∈ range n, H (c*t^4*((i:ℝ)+1)^4)| ≤ 2000 * exp (-c) := by
  cases n with
  | zero => omega
  | succ m =>
    have a : (1:ℝ) ≤ (m:ℝ)+1 := by simp
    rw [Nat.cast_succ] at hcn
    apply (h.sum (show 0 ≤ c*t^4 by positivity) m).trans
    linarith [envelope_initial hc ht,envelope_final hc ht a hcn]

def acceleration (c : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ range n, bend (c*t^4*((i:ℝ)+1)^4)

theorem slope_scaled_deriv (c : ℝ) (n : ℕ) (a t : ℝ) :
    HasDerivAt (fun v => v * slope c n (a*v)) (acceleration c n (a*t)) t := by
  unfold slope acceleration
  simp only [mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have e := bend_deriv (c*a^4*((i:ℝ)+1)^4) t
  convert e using 1
  · funext x
    ring_nf
  · ring_nf

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

def zone := Set.Icc (1:ℝ) 2

theorem in_zone : (2:ℝ) ∈ zone := ⟨by norm_num,le_rfl⟩

theorem interval_bound (f g : ℝ → ℝ) {x y C : ℝ} (hx : x ∈ zone) (hy : y ∈ zone)
    (h : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t ∈ zone, |g t| ≤ C) :
    |f y - f x| ≤ C * |y-x| := by
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := g) (C := C)
    (fun t _ => (h t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hg t ht) (convex_Icc _ _) hx hy
  simpa only [Real.norm_eq_abs] using e

variable {x y u v c : ℝ} {n : ℕ}

theorem zone_bound (a : x ∈ zone) (b : y ∈ zone) : 2 ≤ 4*x*y := by
  nlinarith [show 1 ≤ x from a.1,show 1 ≤ y from b.1]

theorem section_deriv (c : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => portion c n (4*t*y)) (4*(y*slope c n (4*x*y))) x := by
  have h := (portion_deriv c n (4*x*y)).comp x
    (((hasDerivAt_id' x).const_mul 4).mul_const y)
  convert h using 1
  · rfl
  · ring

theorem section_bound (hc : 0 < c) (hn : 1 ≤ n) (hcn : 1 ≤ c*n)
    (a : x ∈ zone) (b : y ∈ zone) (d : u ∈ zone) :
    |portion c n (4*u*y) - portion c n (4*x*y)| ≤
      16000 * exp (-c) * |u-x| := by
  refine interval_bound (fun t => portion c n (4*t*y)) (fun t => 4*(y*slope c n (4*t*y)))
    a d (fun t => section_deriv _ _ _ _) ?_
  intro t ht
  have v : |slope c n (4*t*y)| ≤ 2000 * exp (-c) :=
    first_primitive.total hc (zone_bound ht b) hn hcn
  have w : |y| ≤ 2 := by rw [abs_of_pos (zero_lt_one.trans_le b.1)]; exact b.2
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul w v (abs_nonneg _) (by norm_num))
    (by norm_num : (0:ℝ) ≤ 4)) (by linarith)

theorem section_mixed (hc : 0 < c) (hn : 1 ≤ n) (hcn : 1 ≤ c*n)
    (a : x ∈ zone) (b : y ∈ zone) (d : u ∈ zone) (e : v ∈ zone) :
    |(portion c n (4*u*v) - portion c n (4*u*y)) -
      (portion c n (4*x*v) - portion c n (4*x*y))| ≤
      8000 * exp (-c) * |v-y| * |u-x| := by
  let f (t : ℝ) := portion c n (4*t*v) - portion c n (4*t*y)
  let g (t : ℝ) := 4*(v*slope c n (4*t*v)) - 4*(y*slope c n (4*t*y))
  refine interval_bound f g a d (fun t => (section_deriv _ _ _ _).sub (section_deriv _ _ _ _)) ?_
  intro t ht
  have w := interval_bound (fun s => s * slope c n (4*t*s))
    (fun s => acceleration c n (4*t*s)) (C := 2000 * exp (-c)) b e
    (fun s => slope_scaled_deriv _ _ _ _)
    (fun s hs => second_primitive.total hc (zone_bound ht hs) hn hcn)
  dsimp only [g]
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith

theorem big_index (hc : 0 < c) : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 1 ≤ c*m := by
  have h : Tendsto (fun n : ℕ => c*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  exact (eventually_ge_atTop 1).and (h.eventually (eventually_ge_atTop 1))

def surface (c x y : ℝ) := kernel c (4*x*y)

theorem surface_comm (c x y : ℝ) : surface c x y = surface c y x := by
  unfold surface
  rw [mul_right_comm]

theorem surface_tends (hc : 0 < c) (a : x ∈ zone) (b : y ∈ zone) :
    Tendsto (fun n => portion c n (4*x*y)) atTop (𝓝 (surface c x y)) :=
  portion_tends hc (by linarith [zone_bound a b])

theorem surface_bound (hc : 0 < c) (a : x ∈ zone) (b : y ∈ zone) (d : u ∈ zone) :
    |surface c u y - surface c x y| ≤ 16000 * exp (-c) * |u-x| := by
  apply le_of_tendsto (((surface_tends hc d b).sub (surface_tends hc a b)).abs)
  filter_upwards [big_index hc] with n h
  exact section_bound hc h.1 h.2 a b d

theorem surface_mixed (hc : 0 < c) (a : x ∈ zone) (b : y ∈ zone) (d : u ∈ zone)
    (e : v ∈ zone) :
    |(surface c u v - surface c u y) - (surface c x v - surface c x y)| ≤
      8000 * exp (-c) * |v-y| * |u-x| := by
  apply le_of_tendsto ((((surface_tends hc d e).sub (surface_tends hc d b)).sub
    ((surface_tends hc a e).sub (surface_tends hc a b))).abs)
  filter_upwards [big_index hc] with n h
  exact section_mixed hc h.1 h.2 a b d e

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

def step (x : ℕ → ℝ) (i : ℕ) := |x (i+1)-x i|
def variation (D : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range D, step x i
def grid (x : ℕ → ℝ) (M : ℝ) (b i j : ℕ) := surface (factor M b) (x i) (x j)

def edge (S : Finset ℕ) (A D : ℕ) (M : ℝ) (x : ℕ → ℝ) (b : ℕ) :=
  ∑ i ∈ range D, response (suffix S A i) b * response S b *
    (grid x M b (i+1) 0 - grid x M b i 0)

def interiorSum (S : Finset ℕ) (A D : ℕ) (M : ℝ) (x : ℕ → ℝ) (b : ℕ) :=
  ∑ i ∈ range D, ∑ j ∈ range D,
    response (suffix S A i) b * response (suffix S A j) b * across (grid x M b) i j

variable {S : Finset ℕ} {N A D : ℕ} {B M : ℝ} {x : ℕ → ℝ}

theorem grid_expansion (a : ∀ q ∈ S, q-A ≤ D) (z : x 0 = 2) (M : ℝ) (b : ℕ) :
    quadratic S b (fun q r => grid x M b (q-A) (r-A)) =
      response S b ^ 2 * kernel (factor M b) 16 +
      edge S A D M x b + edge S A D M x b + interiorSum S A D M x b := by
  have w : grid x M b 0 0 = kernel (factor M b) 16 := by
    unfold grid surface
    rw [z]
    norm_num
  have e : (∑ j ∈ range D, response S b * response (suffix S A j) b *
      (grid x M b 0 (j+1)-grid x M b 0 j)) = edge S A D M x b := by
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm (response S b),grid,grid,grid,grid,surface_comm _ (x 0),
      surface_comm _ (x 0)]
  rw [double_abel a,w,e]
  rfl

theorem step_pos (x : ℕ → ℝ) (i : ℕ) : 0 ≤ step x i := abs_nonneg _

theorem variation_pos (D : ℕ) (x : ℕ → ℝ) : 0 ≤ variation D x :=
  sum_nonneg fun i _ => step_pos _ i

theorem Dominates.edge_le (h : Dominates N M S B) (p : 0 < M) (A : ℕ)
    (r : ∀ i ≤ D, x i ∈ zone) :
    ∑ b ∈ basis (N^2), edge S A D M x b ≤ 16000 * variation D x * B := by
  unfold edge variation
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have u := mem_range.mp hi
  refine h.cross (suffix_sub S A i) (Subset.refl _) (mul_nonneg (by norm_num)
    (step_pos _ _)) (fun b => grid x M b (i+1) 0 - grid x M b i 0) ?_
  intro b hb
  have g := factor_pos p (show 0 < b from (mem_Icc.mp (mem_filter.mp hb).1).1)
  rw [mul_right_comm]
  exact surface_bound g (r i u.le) (r 0 (Nat.zero_le _)) (r _ u)

theorem Dominates.interior_le (h : Dominates N M S B) (p : 0 < M) (A : ℕ)
    (r : ∀ i ≤ D, x i ∈ zone) :
    ∑ b ∈ basis (N^2), interiorSum S A D M x b ≤ 8000 * (variation D x)^2 * B := by
  unfold interiorSum variation
  rw [sum_comm,sq (∑ i ∈ range D, step x i),sum_mul_sum,mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_le_sum fun j hj => ?_
  have u := mem_range.mp hi
  have v := mem_range.mp hj
  refine h.cross (suffix_sub S A i) (suffix_sub S A j) (mul_nonneg (by norm_num)
    (mul_nonneg (step_pos _ _) (step_pos _ _))) (fun b => across (grid x M b) i j) ?_
  intro b hb
  have g := factor_pos p (show 0 < b from (mem_Icc.mp (mem_filter.mp hb).1).1)
  refine (surface_mixed g (r i u.le) (r j v.le) (r _ u) (r _ v)).trans_eq ?_
  unfold step
  ring

theorem Dominates.variation_le (h : Dominates N M S B) (p : 0 < M)
    (a : ∀ q ∈ S, q-A ≤ D) (z : x 0 = 2) (r : ∀ i ≤ D, x i ∈ zone) :
    measure (N^2) S M (fun q r => 4*x (q-A)*x (r-A)) ≤
      measure (N^2) S M (fun _ _ => 16) +
        (32000 * variation D x + 8000 * (variation D x)^2) * B := by
  change (∑ b ∈ basis (N^2), quadratic S b (fun q r => grid x M b (q-A) (r-A))) ≤ _
  simp_rw [grid_expansion a z M,sum_add_distrib]
  rw [measure_constant]
  linarith only [h.edge_le p A r,h.interior_le p A r]

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

def node (A i : ℕ) := 2 * √(A:ℝ) / √((A:ℝ)+i)

variable {A D i q r N : ℕ}

theorem node_zero (hA : 0 < A) : node A 0 = 2 := by
  rw [node,Nat.cast_zero,add_zero]
  field_simp

theorem node_anti (hA : 0 < A) : Antitone (node A) := by
  intro i j e
  unfold node
  gcongr

theorem node_lower (hA : 0 < A) (i : ℕ) :
    2*(A:ℝ)/((A:ℝ)+i) ≤ node A i := by
  have v : √(A:ℝ) ≤ √((A:ℝ)+i) := sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have w := mul_le_mul_of_nonneg_right v (show 0 ≤ √(A:ℝ)*√((A:ℝ)+i) by positivity)
  rw [node,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [congrArg (fun y : ℝ => y * √((A:ℝ)+i)) (sq_sqrt (Nat.cast_nonneg A)),
    congrArg (fun y : ℝ => y * √(A:ℝ)) (sq_sqrt (show 0 ≤ (A:ℝ)+i by positivity))]

theorem node_mem (hA : 0 < A) (e : i ≤ A) : node A i ∈ zone := by
  have v : (i:ℝ) ≤ A := by exact_mod_cast e
  refine ⟨le_trans ?_ (node_lower hA i),(node_anti hA (Nat.zero_le i)).trans_eq (node_zero hA)⟩
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem node_scale (hA : 0 < A) (u : A ≤ q) (v : A ≤ r) :
    scale (16*A) q r = 4*node A (q-A)*node A (r-A) := by
  have m : 0 < q := hA.trans_le u
  have n : 0 < r := hA.trans_le v
  rw [node,node,Nat.cast_sub u,Nat.cast_sub v,add_sub_cancel,add_sub_cancel,
    scale,Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp
  nlinarith [sq_sqrt (Nat.cast_nonneg A)]

theorem node_variation (hA : 0 < A) (D : ℕ) :
    variation D (node A) ≤ 2*(D:ℝ)/A := by
  have s (i : ℕ) : step (node A) i = node A i - node A (i+1) := by
    rw [step,abs_of_nonpos (sub_nonpos.mpr (node_anti hA (Nat.le_succ _))),neg_sub]
  simp only [variation,s,sum_range_sub',node_zero hA]
  apply le_trans (sub_le_sub le_rfl (node_lower hA D))
  field_simp
  nlinarith [sq_nonneg (D:ℝ)]

structure Panel (N A D : ℕ) : Prop where
  start : N ≤ A
  stop : A ≤ 4*N
  small : 1000000*(D:ℝ) ≤ clearance*N

theorem Panel.sized (h : Panel N A D) (n : 2 ≤ N) : Sized N (16*A) :=
  ⟨n,by gcongr; exact h.start⟩

theorem Panel.width (h : Panel N A D) : D ≤ A := by
  have a : (D:ℝ) ≤ N := by
    linarith [h.small,mul_le_mul_of_nonneg_right clearance_le (Nat.cast_nonneg N),
      Nat.cast_nonneg (α := ℝ) D]
  exact (show D ≤ N by exact_mod_cast a).trans h.start

theorem Panel.saving (h : Panel N A D) (hA : 0 < A) :
    32000 * variation D (node A) + 8000 * variation D (node A)^2 ≤ clearance / 2 := by
  have v := variation_pos D (node A)
  have w := node_variation hA D
  have u : 500000 * variation D (node A) ≤ clearance := by
    apply le_trans (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 500000))
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [h.small,mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ A by exact_mod_cast h.start)
      clearance_pos.le]
  have e : variation D (node A) ≤ 1 := by linarith [clearance_le]
  linarith [mul_le_mul_of_nonneg_left e v]

theorem measure_congr (N : ℕ) (S : Finset ℕ) (M : ℝ) (u v : ℕ → ℕ → ℝ)
    (h : ∀ q ∈ S, ∀ r ∈ S, u q r = v q r) :
    measure N S M u = measure N S M v := by
  exact sum_congr rfl fun _ _ => sum_congr rfl fun q hq => sum_congr rfl fun r hr => by
    simp only [h q hq r hr]

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

variable {A D N : ℕ} {S U : Finset ℕ}

def InPanel (A D : ℕ) (S : Finset ℕ) := ∀ q ∈ S, A ≤ q ∧ q-A ≤ D

theorem absorb (hp : Reciprocity) (h : Panel N A D) (n : 2 ≤ N)
    (f : Family N S) (a : Aligned S) (w : InPanel A D S)
    (u : Dominates N (16*A) S (weightScore N (16*A) S)) :
    clearance * weightScore N (16*A) S ≤ 222 * (16*A) * S.card := by
  have s := h.sized n
  have p : 0 < A := s.initial.trans_le h.start
  have b : ∀ i ≤ D, node A i ∈ zone := fun i hi => node_mem p (hi.trans h.width)
  have e := u.variation_le s.pos (fun q hq => (w q hq).2) (node_zero p) b
  have g := comparison hp s f a
  rw [measure_congr (N^2) S (16*A) (scale (16*A))
    (fun q r => 4*node A (q-A)*node A (r-A)) (fun q hq r hr =>
      node_scale p (w q hq).1 (w r hr).1)] at g
  have v := mul_le_mul_of_nonneg_right (h.saving p) (weightScore_nonneg N (16*A) S)
  linarith only [e,g,v,measure_gap N s.pos S]

theorem panel_score (hp : Reciprocity) (h : Panel N A D) (n : 2 ≤ N)
    (f : Family N S) (a : Aligned S) (w : InPanel A D S) :
    clearance * score N S ≤ 42624 * N * S.card := by
  obtain ⟨U,u,m⟩ := extremizer N (16*A) S
  have v := absorb hp h n (f.restrict u)
    (fun _ hq _ hr => a _ (u hq) _ (u hr)) (fun _ hq => w _ (u hq))
    (fun _ hv => m _ (hv.trans u))
  have t : 222 * (16*(A:ℝ)) * U.card ≤ 222 * (16*(4*(N:ℝ))) * S.card := by
    have s : (A:ℝ) ≤ 4*N := by exact_mod_cast h.stop
    gcongr
  have x := (score_le (h.sized n) S).trans
    (mul_le_mul_of_nonneg_left (m _ (Subset.refl S)) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left x clearance_pos.le,v,t]

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

def segments := ⌈1000000 / clearance⌉₊

theorem segments_pos : 0 < segments :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) clearance_pos)

def labels := (range 4) ×ˢ (range (4*segments))
def tag (N q : ℕ) := (q % 4, q/(N/segments+1))
def part (N : ℕ) (S : Finset ℕ) (k : ℕ × ℕ) := S.filter fun q => tag N q = k

def constant : ℝ := (labels.card:ℝ) * 42624 / clearance

theorem constant_pos : 0 < constant := by
  have s := segments_pos
  have z := clearance_pos
  rw [constant,labels,card_product,card_range,card_range]
  positivity

variable {N : ℕ} {S : Finset ℕ}

theorem tag_mem (f : Family N S) (q : ℕ) (hq : q ∈ S) : tag N q ∈ labels := by
  refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mem_range.mpr ?_⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
  rw [mul_assoc]
  exact lt_of_le_of_lt (f.member _ hq).upper (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_mul_div_succ N segments_pos) (by decide))

theorem width_le (N : ℕ) : 1000000*((N/segments:ℕ):ℝ) ≤ clearance*N := by
  have z := clearance_pos
  have h := (div_le_iff₀ z).mp (Nat.le_ceil (1000000/clearance))
  have w : (segments:ℝ)*(N/segments:ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N segments
  calc
    _ ≤ (segments*clearance)*((N/segments:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_comm _ clearance,mul_assoc]; exact mul_le_mul_of_nonneg_left w z.le

theorem part_score (hp : Reciprocity) (n : 2 ≤ N) (f : Family N S) (k : ℕ × ℕ) :
    clearance * score N (part N S k) ≤ 42624 * N * (part N S k).card := by
  let D := N/segments
  let A := max N (k.2*(D+1))
  have sub : part N S k ⊆ S := filter_subset _ _
  have loc (q : ℕ) (hq : q ∈ part N S k) : q % 4 = k.1 ∧ q/(D+1) = k.2 :=
    Prod.mk.inj (mem_filter.mp hq).2
  have u : InPanel A D (part N S k) := by
    intro q hq
    have w := (loc q hq).2
    have l := Nat.div_mul_le_self q (D+1)
    have r := Nat.lt_div_mul_add (a := q) (Nat.succ_pos D)
    rw [w] at l r
    change q < k.2*(D+1)+(D+1) at r
    have t : k.2*(D+1) ≤ A := le_max_right _ _
    refine ⟨max_le (f.member q (sub hq)).lower l,?_⟩
    exact (Nat.sub_le_sub_left t q).trans (by omega)
  rcases (part N S k).eq_empty_or_nonempty with e|⟨q,hq⟩
  · simp [e,score,response]
  have h : Panel N A D := ⟨le_max_left _ _,(u q hq).1.trans (f.member q (sub hq)).upper,
    width_le N⟩
  exact panel_score hp h n (f.restrict sub)
    (fun v hv w hw => (loc v hv).1.trans (loc w hw).1.symm) u

theorem merge_score (f : Family N S) :
    score N S ≤ (labels.card:ℝ) * ∑ k ∈ labels, score N (part N S k) := by
  unfold score
  rw [sum_comm (s := labels),mul_sum]
  refine sum_le_sum fun b _ => ?_
  have h := sum_mul_sq_le_sq_mul_sq labels (fun _ => (1:ℝ)) (fun k => response (part N S k) b)
  have v : (∑ k ∈ labels, response (part N S k) b) = response S b :=
    sum_fiberwise_of_maps_to (tag_mem f) (fun q => jac q b)
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,v] using h

theorem uniform_score (hp : Reciprocity) (n : 2 ≤ N) (f : Family N S) :
    score N S ≤ constant * N * S.card := by
  have h : (∑ k ∈ labels, ((part N S k).card:ℝ)) = S.card := by
    have e := card_eq_sum_card_fiberwise (f := tag N) (s := S) (t := labels)
      (fun q hq => tag_mem f q hq)
    exact_mod_cast e.symm
  have v := sum_le_sum (s := labels) fun k _ => part_score hp n f k
  rw [← mul_sum,← mul_sum,h] at v
  apply (merge_score f).trans
  have z := clearance_pos
  have e := (le_div_iff₀ z).mpr ((mul_comm _ _).le.trans v)
  exact le_trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg labels.card)) (by rw [constant]; right;ring)

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

theorem rough_moduli {X k : ℕ} (hx : 2 ≤ X) (ok : Valid X k) :
    ∃ S : Finset ℕ, Family (X^2) S ∧ S.card = capacity X k ∧ ∀ d ∈ S, passes k d := by
  obtain ⟨z,A,r,ca,inj,ha⟩ := max_match X k ok
  let f (q : ℕ) := q*r q
  have h (q : ℕ) (hq : q ∈ A) : Modulus (X^2) (f q) := by
    obtain ⟨a,b,l,u,_⟩ := ha q hq
    obtain ⟨i,p⟩ := mem_filter.mp a
    obtain ⟨j,t⟩ := mem_filter.mp b
    obtain ⟨v,w⟩ := mem_Ioc.mp i
    obtain ⟨v',w'⟩ := mem_Ioc.mp j
    exact ⟨by rw [sq];exact Nat.mul_le_mul v.le v'.le,
      (Nat.mul_le_mul w w').trans (by ring_nf;exact le_rfl),
      (p.odd_of_ne_two (by omega)).mul (t.odd_of_ne_two (by omega)),
      (Nat.squarefree_mul ((Nat.coprime_primes p t).mpr (by omega))).mpr
        ⟨p.squarefree,t.squarefree⟩,
      q,r q,p,t,Nat.pow_le_pow_left v.le _,Nat.pow_le_pow_left v'.le _,rfl⟩
  have c (i : ℕ) (hi : i ∈ A) (j : ℕ) (hj : j ∈ A) (ne : i ≠ j) :
      (f i).Coprime (f j) := by
    obtain ⟨s,t,l,u,_⟩ := ha i hi
    obtain ⟨s',t',l',u',_⟩ := ha j hj
    have nr : r i ≠ r j := fun e => ne (inj hi hj e)
    unfold f
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    exact ⟨⟨(Nat.coprime_primes (mem_filter.mp s).2 (mem_filter.mp s').2).mpr ne,
      (Nat.coprime_primes (mem_filter.mp s).2 (mem_filter.mp t').2).mpr (by omega)⟩,
      ⟨(Nat.coprime_primes (mem_filter.mp t).2 (mem_filter.mp s').2).mpr (by omega),
      (Nat.coprime_primes (mem_filter.mp t).2 (mem_filter.mp t').2).mpr nr⟩⟩
  have one : Set.InjOn f A := by
    intro i hi j hj e
    by_contra ne
    have d := c i hi j hj ne
    rw [← e,Nat.coprime_self] at d
    have w := (h i hi).lower
    have v := Nat.pow_le_pow_left hx 2
    omega
  refine ⟨A.image f,⟨?_,?_⟩,(card_image_of_injOn one).trans ca,?_⟩
  · intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact h q hq
  · intro d hd e he ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact c i hi j hj (fun e => ne (congrArg f e))
  · intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact (ha q hq).2.2.2.2

theorem uniform_rectangle (hp : Reciprocity) {N : ℕ} {S H : Finset ℕ} (n : 2 ≤ N)
    (f : Family N S) (h : H ⊆ basis N) (e : ∀ d ∈ S, ∀ b ∈ H, jac d b = 1) :
    (S.card : ℝ)*H.card ≤ constant*N := by
  by_cases s : 0 < S.card
  · have a (b : ℕ) (hb : b ∈ H) : response S b = S.card := by
      calc
        _ = ∑ _d ∈ S, (1:ℝ) := sum_congr rfl fun d hd => e d hd b hb
        _ = _ := by simp
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr s)
    calc
      _ = ∑ _b ∈ H, (S.card:ℝ)^2 := by rw [sum_const,nsmul_eq_mul]; ring
      _ = ∑ b ∈ H, response S b ^ 2 := sum_congr rfl fun b hb => by rw [a b hb]
      _ ≤ score N S := sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _
      _ ≤ _ := uniform_score hp n f
  · rw [show S.card = 0 by omega,Nat.cast_zero,zero_mul]
    exact mul_nonneg constant_pos.le (Nat.cast_nonneg _)

theorem uniform_pairs (hp : Reciprocity) {X k j r y : ℕ} (hx : 2 ≤ X) (hy : y ≤ X)
    (h : j+1 ≤ k) (hc : j+1 ≤ y.primeCounting) (ht : y^r ≤ X^2) :
    (capacity X k : ℝ) * (j.choose r : ℝ) ≤ constant * (X:ℝ)^2 := by
  have ok : Valid X (j+1) := fun i hi => (valid_count hc i hi).trans hy
  obtain ⟨H,hh,nh,p⟩ := odd_products hc ht
  obtain ⟨S,hs,ns,a⟩ := rough_moduli hx ok
  have v : H ⊆ basis (X^2) := by
    intro b hb
    obtain ⟨e,_,w⟩ := mem_filter.mp (hh hb)
    exact mem_filter.mpr ⟨e,w⟩
  have z := uniform_rectangle hp (by nlinarith) hs v (fun d hd b hb => by
    rw [jac,p d (a d hd) b hb,Int.cast_one])
  rw [ns,nh,Nat.cast_pow] at z
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (capacity_antitone X h))
    (Nat.cast_nonneg _)).trans z

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

def Density (δ : ℝ) := ∀ᶠ y : ℕ in atTop, δ*y ≤ y.primeCounting * log y

theorem chebyshev_density : Density (log 2) := by
  filter_upwards [eventually_ge_atTop 7] with y h
  rw [mul_comm]
  exact (Chebyshev.psi_ge_of_seven_le h).trans (Chebyshev.psi_le_primeCounting_mul_log _)

theorem offset_eq (a l j : ℕ) :
    2 * offset a l j + a*(a+1)*l = (a+j)*(a+j+1)*l := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    rw [offset_next,index]
    linarith

theorem offset_le {a j : ℕ} (w : a+j ≤ a^2) (l : ℕ) :
    2 * offset a l j ≤ (a+j)^2 * l := by
  have v := Nat.mul_le_mul_right l w
  linarith [offset_eq a l j,Nat.zero_le (a*l)]

theorem prime_room {δ : ℝ} {a h l i J : ℕ} (w : a+J ≤ a^2) (u : i < J) (p : 2 ≤ h)
    (t : (l:ℝ) * log ((a+J:ℕ)*h) ≤ δ*(h:ℝ)^2)
    (e : δ*((index a i*h:ℕ)^2:ℕ) ≤ ((index a i*h)^2).primeCounting *
      log (((index a i*h:ℕ)^2:ℕ):ℝ)) :
    offset a l (i+1) ≤ ((index a i*h)^2).primeCounting := by
  have m : index a i ≤ a+J := by unfold index; omega
  have y : 2 ≤ index a i*h := p.trans (Nat.le_mul_of_pos_left h (Nat.succ_pos _))
  have z : 1 < ((index a i*h:ℕ):ℝ) := by exact_mod_cast y
  have b := offset_le (show a+(i+1) ≤ a^2 by omega) l
  have d : 2*(offset a l (i+1):ℝ) ≤ (index a i:ℝ)^2*l := by
    rw [index,add_assoc]
    exact_mod_cast b
  have g := Real.log_pos z
  have v : log ((index a i*h:ℕ):ℝ) ≤ log ((a+J:ℕ)*h) := by
    apply Real.log_le_log (by linarith)
    exact_mod_cast Nat.mul_le_mul_right h m
  have f : 0 < log (((index a i*h:ℕ)^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,log_pow]
    positivity
  suffices s : (offset a l (i+1):ℝ) * log (((index a i*h:ℕ)^2:ℕ):ℝ) ≤
      δ*((index a i*h:ℕ)^2:ℕ) from by
    exact_mod_cast le_of_mul_le_mul_right (s.trans e) f
  rw [Nat.cast_pow,log_pow]
  have r := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left v (Nat.cast_nonneg l)).trans t) (sq_nonneg (index a i:ℝ))
  have k := mul_le_mul_of_nonneg_right d g.le
  rw [Nat.cast_mul] at k r ⊢
  push_cast
  linarith only [r,k]

def Enough (a h l J : ℕ) :=
  ∀ i < J, offset a l (i+1) ≤ ((index a i*h)^2).primeCounting

theorem enough_of_prime {δ : ℝ} {a h l J : ℕ} (w : a+J ≤ a^2) (p : 2 ≤ h)
    (t : (l:ℝ)*log ((a+J:ℕ)*h) ≤ δ*(h:ℝ)^2)
    (e : ∀ y : ℕ, h ≤ y → δ*y ≤ y.primeCounting * log y) : Enough a h l J := by
  intro i hi
  refine prime_room w hi p t (e _ ?_)
  exact le_trans (Nat.le_mul_of_pos_left h (Nat.succ_pos _)) (Nat.le_self_pow (by decide) _)

theorem Enough.valid {X a h l J : ℕ} (hc : Enough a h l J) (hp : 0 < J)
    (hy : ((a+J)*h)^2 ≤ X) : Valid X (offset a l J) := by
  cases J with
  | zero => omega
  | succ j =>
    intro i hi
    rw [← add_assoc] at hy
    exact (valid_count (hc j (Nat.lt_succ_self _)) i hi).trans hy

theorem family_bound (hp : Gaussian.Reciprocity) {X k m : ℕ} (hx : 2 ≤ X)
    (hm : m ≤ k) (v : Valid X m) {P : Finset (Finset ℕ)}
    (hc : ∀ u ∈ P, u ⊆ range m ∧ atom u ≤ X^2) :
    (capacity X k:ℝ)*P.card ≤ Gaussian.constant * (X:ℝ)^2 := by
  obtain ⟨S,f,z,a⟩ := Gaussian.rough_moduli hx v
  have h : P.image atom ⊆ Gaussian.basis (X^2) := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have p : 0 < atom u := Nat.pos_of_ne_zero (atom_squarefree u).ne_zero
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p,(hc _ hu).2⟩,atom_squarefree u⟩
  have e := Gaussian.uniform_rectangle hp (by nlinarith) f h (by
    intro d hd b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    exact atom_jac (a d hd) (hc u hu).1)
  rw [z,card_image_of_injective _ atom_inj,Nat.cast_pow] at e
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (capacity_antitone X hm))
    (Nat.cast_nonneg _)).trans e

theorem strata_bound (hp : Gaussian.Reciprocity) {X k a h l r J : ℕ} {q α : ℝ}
    (hx : 2 ≤ X) (hj : 0 < J) (hy : ((a+J)*h)^2 ≤ X) (hm : offset a l J ≤ k)
    (hv : Enough a h l J) (hr : 0 < r) (hh : reach a h J ^ r ≤ X)
    (hf : (r.factorial:ℝ) ≤ ((r:ℝ)/exp α)^r) (hq : 0 < q)
    (hl : (q*h+1)*r ≤ (l:ℝ)) :
    (capacity X k:ℝ)*((reach a h J:ℝ)^r * (q*exp α)^(r*J)) ≤ Gaussian.constant*(X:ℝ)^2 := by
  obtain ⟨P,hP,cP⟩ := strata_products (r := r) (show 0 < q*exp α by positivity) hv
    (fun i _ => select_lower hq (show 1 ≤ index a i from Nat.succ_pos _) hr hf hl)
  apply (mul_le_mul_of_nonneg_left cP (Nat.cast_nonneg (capacity X k))).trans
  exact family_bound hp hx hm (hv.valid hj hy) fun u hu =>
    ⟨(hP u hu).1,(hP u hu).2.trans (Nat.pow_le_pow_left hh _)⟩

end
end GoldbachResearchTail.PF06.Strata
