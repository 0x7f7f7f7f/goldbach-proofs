import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup013FlatChart
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup011Wave
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup003Join
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup005Row
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zChargeWindow

/-! Absorb the cell subdivision cost for deg H ≤ C + 2 δ d, δ < ε. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {d k h : ℕ} {ε δ C₀ : ℝ}

lemma charge_loss (ho : Odd (Fintype.card K)) (hδ : δ < ε) (N : ℝ) (hc : 0 < C₀) :
    ∃ A : ℝ, 0 < A ∧ ∀ d k h : ℕ, k ≤ d → (h:ℝ) ≤ N + 2*δ*d →
      ((Fintype.card K:ℝ)^k)^2 * (Plane.charge K h * (((k:ℝ)+1)*C₀))^2 ≤
      A * (Fintype.card K:ℝ)^(2*((k:ℝ)+ε*d)) := by
  obtain ⟨B,hB,hb⟩ := polynomial_loss ho (sub_pos.mpr hδ) hc
  have hq := zero_lt_one.trans_le (q_ge_one K)
  let q := (Fintype.card K:ℝ)
  refine ⟨B * (4*q^((N+1)/2))^2,by unfold q; positivity,?_⟩
  intro d k h hk hh
  have ht : Plane.charge K h ≤ 4*q^((N+1)/2)*q^(δ*d) := by
    have hn : (↑((h+1)/2) : ℝ)*2 ≤ h+1 := by exact_mod_cast (show (h+1)/2*2 ≤ h+1 by omega)
    rw [mul_assoc,← Real.rpow_add hq,Plane.charge,← Real.rpow_natCast]
    exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 3)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (q_ge_one K)
        (by linarith)) (by norm_num))
  rw [mul_pow, mul_left_comm]
  apply (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (Plane.charge_one K h)) ht 2)
    (hb d k hk) (by positivity) (sq_nonneg _)).trans_eq
  have he : (q^(δ*d))^2 = q^(2*(δ*d)) := by
    rw [mul_comm (2:ℝ)]
    simpa using (Real.rpow_mul_natCast hq.le (δ*d) 2).symm
  rw [mul_pow,he, show 2*((k:ℝ)+ε*d) = 2*(δ*d) + 2*(k+(ε-δ)*d) by ring, Real.rpow_add hq]
  unfold q
  ring

lemma charge_loss_off (K : Type) [Field K] [Fintype K] (N : ℝ) (ε : ℝ)
    (k : ℕ) (hh : (h:ℝ) ≤ N + 2*ε*d) :
    ((Fintype.card K:ℝ)^k)^2 * (Plane.charge K h * Real.sqrt (Fintype.card K))^2 ≤
    (16 * (Fintype.card K:ℝ)^(N+2)) * (Fintype.card K:ℝ)^(2*((k:ℝ)+ε*d)) := by
  let q := (Fintype.card K:ℝ)
  have hq := zero_lt_one.trans_le (q_ge_one K)
  have hm : Plane.charge K h ≤ 4*q^((h+1)/2) := sub_le_self _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (Plane.charge_one K h)) hm 2) hq.le) (sq_nonneg _)).trans
  calc
    _ = 16 * q^((k:ℝ)*2+(↑((h+1)/2):ℝ)*2+1) := by
      rw [Real.rpow_add hq,Real.rpow_one,Real.rpow_add hq]
      norm_cast
      push_cast
      unfold q
      ring
    _ ≤ _ := by
      have hn : (↑((h+1)/2) : ℝ)*2 ≤ h+1 := by exact_mod_cast (show (h+1)/2*2 ≤ h+1 by omega)
      rw [mul_assoc,← Real.rpow_add hq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (q_ge_one K)
        (by linarith)) (by norm_num)

end DSWBlock

end

end zChargeWindow

section zTwistResult

/-! Short-block estimates over bounded and slowly growing nonconstant twists. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {i j d : ℕ}
variable {ψ : K → ℂ} {f : K[X] → ℂ} {ε δ N : ℝ}

theorem block_off_twist (hψ : Good ψ) (hQ : Q.Monic) (hH : IsCoprime Q H)
    (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d)
    (hh : (H.natDegree:ℝ) ≤ N + 2*ε*d) (hf : off (V K j) f) :
    mass (V K i) (block ψ Q H j d f) ≤
      (16 * (Fintype.card K:ℝ)^(N+2)) * (Fintype.card K:ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  apply transfer_weight hψ hQ hH hi hj hd
  exact (Plane.walk_off_weight hQ.ne_zero hH _ (ft_off ψ hj hf)).trans
    (mul_le_mul_of_nonneg_right (charge_loss_off K N ε _ hh) (mass_nonneg _ _))

theorem quadratic_twist (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε)
    (hδ : δ < ε) (N : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → Q.natDegree = 2 →
      H ≠ 0 → IsCoprime Q H → i ≤ 2 → j ≤ 2 → 2 ≤ d → i+H.natDegree ≤ 2*d →
      (H.natDegree:ℝ) ≤ N + 2*δ*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K:ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := charge_loss ho hδ N (C₀ := 3 * Plane.cost K)
    (by linarith [Plane.cost_one K])
  obtain ⟨B,hB,hb⟩ := zero_col hψ ho hε
  refine ⟨2*(A+B),by positivity,?_⟩
  intro Q H i j d hQ hr hn hH hi hj hd ht hh f
  have hz := hb Q H _ i d hQ hr hn hH hi hd ht
  refine combine_zero hA.le (by positivity) hz ?_ f
  intro g hg
  apply le_trans (b := mass (V K i) (block ψ Q H j d g))
  · exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)
  apply transfer_weight hψ hQ hH (by omega) (by omega) (by omega)
  exact (Plane.walk_quad_weight hQ hr hH _ (ft_mean (i := j) hψ hQ.ne_zero g hg)).trans
    (mul_le_mul_of_nonneg_right (ha _ _ _ (Nat.sub_le d Q.natDegree) hh) (mass_nonneg _ _))

end DSWBlock

end

end zTwistResult

section zGapTransfer

/-! A finite inequality at each level is sufficient for the full family
of constant and slowly growing determinants at those levels. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ} {ε δ : ℝ}

def LevelGap (Q : K[X]) : Prop :=
  ∀ [Fintype (AdjoinRoot Q)], Plane.FiniteGap (mk Q) (Q.natDegree-2)

lemma level_gap_two (hQ : Q.Monic) (hr : Q.natDegree = 2) : LevelGap Q := by
  intro h
  have := Plane.nontriv_residue hQ (by omega)
  intro X hx
  simpa [Plane.limitWindow,Plane.window,hr] using hx.top (mk Q) (s := 2) (by omega)
    (Plane.flat_quad hQ.ne_zero hr)

lemma gap_of_level [Fintype (AdjoinRoot Q)] (hQ : Q ≠ 0) (hg : LevelGap Q) :
    Plane.Gap (mk Q) := by
  apply Plane.FiniteGap.gap (mk Q) (m := Q.natDegree-2) hg
  intro F
  rw [← Plane.PP_le (mk Q) (show Q.natDegree ≤ Q.natDegree-2+2 by omega) F,
    Plane.P_complete hQ,Plane.AP]

lemma walk_gap (hQ : Q ≠ 0) (hg : LevelGap Q) (hH : IsCoprime Q H)
    (k : ℕ) {F : K[X] → ℂ} (ht : (∑ t ∈ V K Q.natDegree, F t) = 0) :
    mass (V K Q.natDegree) (walk Q H k F) ≤ ((Fintype.card K:ℝ)^k)^2 *
      (Plane.charge K H.natDegree * (((k:ℝ)+1) * (14*Plane.amplitude K)))^2 *
        mass (V K Q.natDegree) F := by
  let := Plane.fin hQ
  have hc := (Nat.cast_nonneg (α := ℝ) _).trans (Plane.amplitude_q K)
  apply Plane.walk_weight hQ hH
  intro t ht'
  apply (Plane.U_energy_bound (mk Q) ((gap_of_level hQ hg).energy (mk Q))
    (Plane.chart_regular Q F) (Plane.chart_total hQ ht) _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr ht') le_rfl) (by positivity)

theorem block_gap (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε)
    (hδ : δ < ε) (N : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → LevelGap Q →
      H ≠ 0 → IsCoprime Q H → i ≤ Q.natDegree → j ≤ Q.natDegree → Q.natDegree ≤ d →
      i+H.natDegree ≤ 2*d → (H.natDegree:ℝ) ≤ N + 2*δ*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K:ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := charge_loss ho hδ N (C₀ := 14 * Plane.amplitude K)
    (by linarith [Plane.amplitude_q K,Plane.q_two K])
  obtain ⟨B,hB,hb⟩ := zero_col hψ ho hε
  refine ⟨2*(A+B),by positivity,?_⟩
  intro Q H i j d hQ hg hn hH hi hj hd ht hh f
  have hz := hb Q H _ i d hQ rfl hn hH hi hd ht
  refine combine_zero hA.le (by positivity) hz ?_ f
  intro g hz'
  apply le_trans (b := mass (V K i) (block ψ Q H j d g))
  · exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)
  apply transfer_weight hψ hQ hH hi hj hd
  exact (walk_gap hQ.ne_zero hg hH _ (ft_mean (i := j) hψ hQ.ne_zero g hz')).trans
    (mul_le_mul_of_nonneg_right (ha _ _ _ (Nat.sub_le d Q.natDegree) hh) (mass_nonneg _ _))

end DSWBlock

end

end zGapTransfer

section zAction

/-! Matrix sums on the finite plane, with the exact factorization by type
and by leading matrix. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
open Arr
variable {K R : Type} [Field K] [CommRing R]
variable (π : K[X] →+* R) {M : Arr K[X]} {F : Vec R}

def op (M : Arr K[X]) : Op R := pull (M.map π).act

lemma op_eval (M : Arr K[X]) (F : Vec R) (z : R × R) :
    op π M F z = F (π M.a*z.1+π M.b*z.2,π M.c*z.1+π M.d*z.2) := rfl

lemma op_mul (N B : Arr K[X]) (F : Vec R) : op π (N*B) F = op π B (op π N F) := by
  refine PiLp.ext fun z => ?_
  rw [op,Arr.map_mul,pull_eval,Arr.act_mul]
  rfl

@[simp] lemma op_upper (a : K[X]) (F : Vec R) : op π (upper a) F = T (π a) F := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  simp [op_eval,upper]

@[simp] lemma op_turn (F : Vec R) : op π turn F = W F := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  simp [op_eval,Arr.turn]

lemma Regular.op (hF : Regular F) (M : Arr K[X]) : Regular (op π M F) where
  scale := by
    intro u x y
    simp only [op_eval]
    rw [mul_left_comm _ (u:R),mul_left_comm (π M.b) (u:R),
      mul_left_comm (π M.c) (u:R),mul_left_comm (π M.d) (u:R),← mul_add,← mul_add,hF.scale u]
  vanish := by
    intro x y hn
    rw [op_eval]
    refine hF.vanish _ _ (fun h => hn ?_)
    obtain ⟨a,b,h⟩ := h
    refine ⟨a*π M.a + b*π M.c, a*π M.b + b*π M.d, ?_⟩
    linear_combination h

variable [Fintype R]

lemma op_norm (h : IsUnit (π M.det)) (F : Vec R) : ‖op π M F‖ = ‖F‖ :=
  pull_norm ((M.map π).perm (by rwa [det_map])) F

lemma total_op (h : IsUnit (π M.det)) (F : Vec R) : total (op π M F) = total F :=
  total_pull ((M.map π).perm (by rwa [det_map])) F

variable [Fintype K] {s t u v i j : ℕ} {H : K[X]}

def piece (u v s t : ℕ) (H : K[X]) (P : Arr K → Prop) (F : Vec R) :=
  ∑ M ∈ packet u v s t H P, op π M F

def hecke (u v s t : ℕ) (H : K[X]) (D : Arr K) (F : Vec R) :=
  ∑ B ∈ framed u v s t H D, op π B F

omit [Fintype R] in
lemma piece_regular (hF : Regular F) (u v s t : ℕ) (H : K[X]) (P : Arr K → Prop) :
    Regular (piece π u v s t H P F) := Regular.sum fun M _ => hF.op π M

lemma piece_total (ht : total F=0) (u v s t : ℕ) (P : Arr K → Prop) :
    total (piece π u v s t 1 P F) = 0 := by
  rw [piece,map_sum]
  refine sum_eq_zero fun M hM => ?_
  rw [total_op π (M := M) (by rw [(mem_packet.mp hM).1,dswRoot_map_one]; exact isUnit_one),ht]

omit [Fintype R] in
lemma decompose_piece (hv : v ≤ u) (hh : H ≠ 0) (s t : ℕ) (P : Arr K → Prop) (F : Vec R) :
    piece π u v s t H P F =
      ∑ p ∈ types u v, invAut K p • ∑ D : Arr K, hecke π p.1 p.2 s t H D
        (piece π u v p.1 p.2 1 (fun A => P (A*D)) F) := by
  rw [piece,sum_packet hv hh]
  simp only [hecke,piece,op_mul,map_sum]

end DSWBlock.Plane

end

end zAction

section zLinks

/-! Normalize a pair of weights by translation, leaving a nonnegative
height. This identifies the shift on a tight map and on its adjugate. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] {A B : Arr K[X]} {s t u v i j n : ℕ}

lemma Shape.shift (h : Shape u v i j A) (n : ℕ) :
    Shape (u+n) (v+n) (i+n) (j+n) A :=
  ⟨h.a.mono (by omega),h.b.mono (by omega),h.c.mono (by omega),h.d.mono (by omega)⟩

lemma edge_shift (A : Arr K[X]) (u v i j n : ℕ) :
    edge (u+n) (v+n) (i+n) (j+n) A = edge u v i j A := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [edge] <;> exact rim_shift _ (by omega)

lemma Tight.shift (h : Tight u v i j A) (n : ℕ) :
    Tight (u+n) (v+n) (i+n) (j+n) A :=
  ⟨h.toShape.shift n,by rw [edge_shift]; exact h.full⟩

lemma Shape.bounds (h : Shape u v i j A) (hn : A.det ≠ 0) (hv : v ≤ u) (hj : j ≤ i) :
    i ≤ u ∧ j ≤ v := by
  constructor
  · by_contra hh
    have ha := h.a.resolve_right (by omega)
    have hc := h.c.resolve_right (by omega)
    simp [Arr.det,ha,hc] at hn
  by_contra hh
  have hc := h.c.resolve_right (by omega)
  have hd := h.d.resolve_right (by omega)
  simp [Arr.det,hc,hd] at hn

def drift (s t : ℕ) (H : K[X]) := (H.natDegree+s-t)/2
def links [Fintype K] (s t : ℕ) (H : K[X]) :=
  bases (t+drift s t H) (drift s t H) s 0 H
def face (s t : ℕ) (H : K[X]) (B : Arr K[X]) :=
  edge (t+drift s t H) (drift s t H) s 0 B

variable [Fintype K] {H G : K[X]}

lemma mem_links : B ∈ links s t H ↔ B.det = H ∧ Tight (t+drift s t H) (drift s t H) s 0 B :=
  mem_bases

lemma link_det (h : B ∈ links s t H) : B.det=H := (mem_links.mp h).1
lemma link_tight (h : B ∈ links s t H) : Tight (t+drift s t H) (drift s t H) s 0 B :=
  (mem_links.mp h).2

omit [Fintype K] in
lemma Tight.drift (h : Tight (t+n) n s 0 B) (hd : B.det=H) : drift s t H = n := by
  have e := h.deg.2
  rw [hd] at e
  unfold DSWBlock.drift
  omega

lemma Tight.link (h : Tight (t+n) n s 0 B) (hd : B.det=H) : B ∈ links s t H := by
  rw [mem_links,h.drift hd]
  exact ⟨hd,h⟩

lemma link_deg (h : B ∈ links s t H) :
    H.natDegree+s=t+2*drift s t H ∧ drift s t H ≤ H.natDegree ∧
    t ≤ s+H.natDegree ∧ s ≤ t+H.natDegree := by
  have hh := link_tight h
  have he := hh.deg.2
  rw [link_det h] at he
  have hu := (hh.toShape.bounds hh.deg.1 (by omega) (by omega)).1
  omega

lemma face_det (h : B ∈ links s t H) : (face s t H B).det=H.leadingCoeff := by
  rw [face,edge_det (link_tight h).toShape,rim_eq (link_tight h).deg.2,link_det h]

lemma Arr.adj_adj {R : Type} [CommRing R] (M : Arr R) : M.adj.adj=M := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj]

lemma link_adj (h : B ∈ links s t H) : B.adj ∈ links t s H := by
  obtain ⟨he,hv,_⟩ := link_deg h
  have hn := link_tight h
  have hd := link_det h
  have ha : drift t s H + drift s t H = H.natDegree := by
    unfold drift at *
    omega
  rw [mem_links]
  refine ⟨by rw [det_adj,hd],Tight.of_deg ?_ (by rw [det_adj]; exact hn.deg.1)
    (by rw [det_adj,hd]; omega)⟩
  exact ⟨hn.d.mono (by omega),hn.b.neg.mono (by omega),
    hn.c.neg.mono (by omega),hn.a.mono (by omega)⟩

lemma face_adj (h : B ∈ links s t H) :
    face t s H B.adj = (face s t H B).adj := by
  obtain ⟨he,hv,_⟩ := link_deg h
  have ht := (link_deg (link_adj h)).1
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [face,edge,adj,rim_neg] <;>
    first | exact rim_shift _ (by omega) | exact congrArg Neg.neg (rim_shift _ (by omega))

end DSWBlock

end

end zLinks

section zLinkMul

/-! Composition, division, and changes of basis in the height description. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K]
variable {A B N : Arr K[X]} {s t u : ℕ} {H P : K[X]}

lemma link_mul (ha : A ∈ links u t H) (hb : B ∈ links s u P) :
    A*B ∈ links s t (H*P) ∧ face s t (H*P) (A*B) = face u t H A * face s u P B := by
  have hd : (A*B).det=H*P := by rw [det_mul,link_det ha,link_det hb]
  have h := (link_tight ha).shift (drift s u P)
  rw [zero_add,add_assoc] at h
  have g := h.mul (link_tight hb)
  refine ⟨g.link hd,?_⟩
  rw [face,g.drift hd,edge_mul h.toShape (link_tight hb).toShape]
  have he := edge_shift A (t+drift u t H) (drift u t H) u 0 (drift s u P)
  rw [zero_add,add_assoc] at he
  rw [he]
  rfl

lemma link_div (hb : B ∈ links s u P) (hm : A*B ∈ links s t (H*P)) :
    A ∈ links u t H := by
  have hn := (link_tight hm).deg.1
  have hA : A.det ≠ 0 := left_ne_zero_of_mul (by rwa [← det_mul])
  have hB := (link_tight hb).deg.1
  have he := link_det hm
  rw [det_mul,← link_det hb] at he
  have hd := mul_right_cancel₀ hB he
  have h := (link_tight hm).toShape.reflect (link_tight hb)
  have hv := (h.bounds hA (by omega) (by omega)).2
  have he₁ := (link_tight hm).deg.2
  rw [det_mul,natDegree_mul hA hB] at he₁
  have he₂ := (link_tight hb).deg.2
  have ht : Shape (t+drift u t H) (drift u t H) u 0 A := by
    unfold drift
    rw [← hd]
    exact ⟨h.a.mono (by omega),h.b.mono (by omega),h.c.mono (by omega),h.d.mono (by omega)⟩
  rw [mem_links]
  exact ⟨hd,Tight.of_deg ht hA (by unfold drift; rw [← hd]; omega)⟩

lemma link_unique (ha : A ∈ links s t P) (hb : B ∈ links s u P)
    (hn : N.det = 1) (he : N*B=A) : t=u ∧ N ∈ autos K u 0 := by
  obtain ⟨hi,hj,h⟩ := Tight.unique he hn (link_tight hb) (link_tight ha) (by omega) (by omega)
  exact ⟨by omega,mem_autos.mpr ⟨hn,h.a.mono (by omega),h.b.mono (by omega),
    h.c.mono (by omega),h.d.mono (by omega)⟩⟩

lemma link_auto (ha : A ∈ autos K u 0) : A ∈ links u u 1 := by
  have h := tight_auto ha
  exact Tight.link (n := 0) (by rwa [add_zero]) (mem_autos.mp ha).1

lemma link_left (ha : A ∈ autos K u 0) (hb : B ∈ links s u P) :
    A*B ∈ links s u P := by
  simpa using (link_mul (link_auto ha) hb).1

lemma link_right (ha : A ∈ autos K u 0) (hb : B ∈ links u t P) :
    B*A ∈ links u t P := by
  simpa using (link_mul hb (link_auto ha)).1

lemma link_one (h : B ∈ links s u (1:K[X])) : s=u ∧ B ∈ autos K u 0 := by
  have he := link_deg h
  rw [natDegree_one] at he
  have hsu : s=u := by omega
  subst s
  have ht := (link_tight h).toShape
  simp only [drift,natDegree_one,zero_add,tsub_self,Nat.zero_div,add_zero] at ht
  exact ⟨rfl,mem_autos.mpr ⟨link_det h,ht⟩⟩

end DSWBlock

end

end zLinkMul

section zSlope

/-! Counting the projective kernel lines of a 2 by 2 matrix. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Arr
variable {R : Type} [CommRing R] {A B : Arr R} {x : Option R}

def Blank (M : Arr R) : Prop := M.a=0 ∧ M.b=0 ∧ M.c=0 ∧ M.d=0

def slope (x : Option R) : R × R :=
  match x with
  | none => (1,0)
  | some y => (y,1)

def Kills (M : Arr R) (x : Option R) : Prop := M.act (slope x) = (0,0)

lemma Kills.left (h : B.Kills x) (A : Arr R) : (A*B).Kills x := by
  unfold Kills at *
  rw [act_mul,h]
  simp [act]

lemma Blank.kills (h : A.Blank) (x : Option R) : A.Kills x := by
  simp [Kills,act,h.1,h.2.1,h.2.2.1,h.2.2.2]

lemma kills_none : A.Kills none ↔ A.a=0 ∧ A.c=0 := by simp [Kills,act,slope]

lemma kills_some {b : R} : A.Kills (some b) ↔ A.a*b+A.b=0 ∧ A.c*b+A.d=0 := by
  simp [Kills,act,slope]

section
variable {k : Type} [Field k] {M : Arr k}

lemma projective_root (h : M.det = 0) : ∃ x, M.Kills x := by
  simp only [det,sub_eq_zero] at h
  by_cases ha : M.a=0
  · by_cases hc : M.c=0
    · exact ⟨none,kills_none.mpr ⟨ha,hc⟩⟩
    have hb := (mul_eq_zero.mp (h.symm.trans (by rw [ha,zero_mul]))).resolve_right hc
    exact ⟨some (-M.d/M.c),kills_some.mpr ⟨by simp [ha,hb],by field_simp; ring⟩⟩
  refine ⟨some (-M.b/M.a),kills_some.mpr ⟨by field_simp; ring,?_⟩⟩
  field_simp
  linear_combination h

lemma kill_unique {x y : Option k} (hn : ¬ M.Blank) (hx : M.Kills x) (hy : M.Kills y) :
    x=y := by
  have hneq {u : k} (h₁ : M.Kills none) (h₂ : M.Kills (some u)) : False := by
    obtain ⟨ha,hc⟩ := kills_none.mp h₁
    obtain ⟨hb,hd⟩ := kills_some.mp h₂
    exact hn ⟨ha,by simpa [ha] using hb,hc,by simpa [hc] using hd⟩
  cases x with
  | none => cases y with
    | none => rfl
    | some _ => exact (hneq hx hy).elim
  | some u => cases y with
    | none => exact (hneq hy hx).elim
    | some v =>
      by_contra h
      have huv : u-v ≠ 0 := sub_ne_zero.mpr fun he => h (congrArg some he)
      obtain ⟨h₁,h₂⟩ := kills_some.mp hx
      obtain ⟨g₁,g₂⟩ := kills_some.mp hy
      have ha : M.a=0 := (mul_eq_zero.mp (show M.a*(u-v)=0 by linear_combination h₁-g₁)).resolve_right huv
      have hc : M.c=0 := (mul_eq_zero.mp (show M.c*(u-v)=0 by linear_combination h₂-g₂)).resolve_right huv
      exact hneq (kills_none.mpr ⟨ha,hc⟩) hx

lemma kernel_card [Fintype k] (h : M.det = 0) :
    (univ.filter M.Kills).card = 1 + if M.Blank then Fintype.card k else 0 := by
  split
  next hb =>
    rw [filter_true_of_mem (fun x _ => hb.kills x),card_univ,Fintype.card_option,add_comm]
  next hn =>
    obtain ⟨x,hx⟩ := projective_root h
    rw [add_zero,card_eq_one]
    refine ⟨x,?_⟩
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hy => kill_unique hn hy hx,by rintro rfl; exact hx⟩

end
end DSWBlock.Arr

end

end zSlope

section zKernelBasis

/-! A line in the residue field determines an index-prime row module.
Every matrix of that determinant killing the line is a basis. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] {P H : K[X]} {B M : Arr K[X]} {x : Option (AdjoinRoot P)}

def Hits (P : K[X]) (x : Option (AdjoinRoot P)) (M : Arr K[X]) : Prop :=
  (M.map (mk P)).Kills x

lemma Hits.left (h : Hits P x B) (N : Arr K[X]) : Hits P x (N*B) := by
  unfold Hits
  rw [Arr.map_mul]
  exact Kills.left h _

lemma row_module (x : Option (AdjoinRoot P)) : ∃ B : Arr K[X], B.det=P ∧ Hits P x B ∧
    ∀ M, Hits P x M → ∃ N, N*B=M := by
  cases x with
  | none =>
    refine ⟨dil P,det_dil P,kills_none.mpr (by simp [Arr.map,dil]),?_⟩
    intro M h
    have ha : P ∣ M.a := mk_eq_zero.mp (kills_none.mp h).1
    have hc : P ∣ M.c := mk_eq_zero.mp (kills_none.mp h).2
    obtain ⟨a,ha⟩ := ha
    obtain ⟨c,hc⟩ := hc
    exact ⟨⟨a,M.b,c,M.d⟩,by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [dil,ha,hc,mul_comm]⟩
  | some z =>
    obtain ⟨t,rfl⟩ := mk_surjective z
    refine ⟨⟨1,-t,0,P⟩,by simp [det],kills_some.mpr (by simp [Arr.map]),?_⟩
    intro M h
    have hb : P ∣ M.a*t+M.b := mk_eq_zero.mp (by rw [map_add,dswRoot_map_mul]; exact (kills_some.mp h).1)
    have hd : P ∣ M.c*t+M.d := mk_eq_zero.mp (by rw [map_add,dswRoot_map_mul]; exact (kills_some.mp h).2)
    obtain ⟨b,hb⟩ := hb
    obtain ⟨d,hd⟩ := hd
    refine ⟨⟨M.a,b,M.c,d⟩,?_⟩
    apply Arr.ext <;> simp
    · linear_combination -hb
    linear_combination -hd

lemma Hits.factor (hp : P ≠ 0) (hb : B.det=P) (h : Hits P x B) (g : Hits P x M) :
    ∃ N, N*B=M := by
  obtain ⟨E,he,_,f⟩ := row_module x
  obtain ⟨T,ht⟩ := f B h
  obtain ⟨D,hd⟩ := f M g
  have h₁ : T.det=1 := by
    apply mul_right_cancel₀ hp
    rw [one_mul,← he,← det_mul,ht,hb,he]
  exact ⟨D*T.adj,by rw [← ht,mul_assoc,← mul_assoc T.adj,adj_mul,h₁,scalar_one,one_mul,hd]⟩

lemma scalar_det (P : K[X]) : (scalar P).det=P*P := by simp [scalar,det]

lemma blank_iff (P : K[X]) (M : Arr K[X]) :
    (M.map (mk P)).Blank ↔ ∃ D, scalar P*D=M := by
  simp only [Blank,Arr.map,mk_eq_zero]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,d,hd⟩
    exact ⟨⟨a,b,c,d⟩,by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,ha,hb,hc,hd]⟩
  rintro ⟨D,rfl⟩
  simp [scalar]

lemma blank_dvd (hp : P ≠ 0) (hm : M.det=H*P) (h : (M.map (mk P)).Blank) : P ∣ H := by
  obtain ⟨D,rfl⟩ := (blank_iff _ _).mp h
  rw [det_mul,scalar_det] at hm
  exact ⟨D.det,mul_right_cancel₀ hp (by rw [← hm]; ring)⟩

lemma prime_nonblank (hp : Irreducible P) (hb : B.det=P) : ¬(B.map (mk P)).Blank :=
  fun h => hp.not_isUnit (isUnit_of_dvd_one (blank_dvd hp.ne_zero (hb.trans (one_mul P).symm) h))

end DSWBlock

end

end zKernelBasis

section zCoverFactor

/-! Taking a right divisor of a polynomial matrix with any prescribed nonzero factor of its determinant. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable {F : Type} [Field F] {H : F[X]}

lemma factor_exists (hH : H≠0) (M : Arr F[X]) (hd : H ∣ M.det) :
    ∃ B N : Arr F[X], B.det=H ∧ N*B=M := by
  induction H using WfDvdMonoid.induction_on_irreducible generalizing M with
  | zero => contradiction
  | unit u hu =>
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    exact ⟨dil u,M*dil v,det_dil _,by rw [mul_assoc,show dil v*dil u=1 by
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [dil,mul_comm v,hv],mul_one]⟩
  | mul a i ha hi ih =>
    let _ : Fact (Irreducible i) := ⟨hi⟩
    have he : (M.map (AdjoinRoot.mk i)).det=0 := by
      rw [det_map,AdjoinRoot.mk_eq_zero]
      exact dvd_of_mul_right_dvd hd
    obtain ⟨x,hx⟩ := projective_root he
    obtain ⟨B,hB,_,hb⟩ := row_module x
    obtain ⟨T,ht⟩ := hb M hx
    rw [← ht,det_mul,hB,mul_comm T.det,mul_dvd_mul_iff_left hi.ne_zero] at hd
    obtain ⟨A,N,hA,hn⟩ := ih ha T hd
    exact ⟨A*B,N,by rw [det_mul,hB,hA,mul_comm],by rw [← mul_assoc,hn,ht]⟩

lemma tight_factor (hH : H≠0) (M : Arr F[X]) (hd : H ∣ M.det) (s : ℕ) :
    ∃ t r, ∃ B N : Arr F[X], B.det=H ∧ Tight (t+r) r s 0 B ∧ N*B=M := by
  obtain ⟨A,T,ha,ht⟩ := factor_exists hH M hd
  obtain ⟨u,v,hv,B,hb,hb',N,_,hn⟩ := reduce (ha ▸ hH : A.det≠0) s 0
  exact ⟨u-v,v,B,T*N,hb.trans ha,by rwa [Nat.sub_add_cancel hv],by rw [mul_assoc,hn,ht]⟩

end DSWBlock.Cover

end

end zCoverFactor
