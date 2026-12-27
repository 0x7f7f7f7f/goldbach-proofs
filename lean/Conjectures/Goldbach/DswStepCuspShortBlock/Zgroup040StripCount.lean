import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup039SteinbergMoment
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup007Bruhat
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup014ChargeWindow
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup033DoubleMove

section zStripCount

/-! Size and translation symmetry of the intervals occurring in the
column sieve. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {u v s : ℕ} {a : K} {p r : K[X]} {D : Arr K}

lemma strip_diff (hp : p ∈ strip u s a) (hr : r ∈ strip u s a) :
    p-r ∈ V K (u-s) := by
  have ht := (mem_strip.mp hp).sub (mem_strip.mp hr)
  have he := ht.1.low (ht.2.trans (sub_self _))
  exact mem_iff.mpr (he.imp_right fun _ => by omega)

lemma strip_card (u s : ℕ) (a : K) :
    (strip u s a).card ≤ Fintype.card K ^ (u-s) := by
  by_cases h : (strip u s a).Nonempty
  · obtain ⟨r,hr⟩ := h
    rw [← CuspWindow.count]
    exact card_le_card_of_injOn (· - r) (fun _ hp => strip_diff hp hr)
      (fun _ _ _ _ h => sub_left_injective h)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

lemma cols_card (u v s : ℕ) (D : Arr K) :
    (cols u v s D).card ≤ Fintype.card K ^ ((u-s)+(v-s)) := by
  rw [cols,card_product,pow_add]
  exact Nat.mul_le_mul (strip_card _ _ _) (strip_card _ _ _)

lemma cols_empty (hv : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0) (hs : u < s) :
    cols u v s D = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨hp,hr⟩ := mem_product.mp hz
  rcases hn with h|h
  · have := (mem_strip.mp hp).nonzero h
    omega
  have := (mem_strip.mp hr).nonzero h
  omega

lemma strip_translate (hp : p ∈ strip u s a) (hu : s < u) (x : K) :
    p+C x ∈ strip u s a := by
  have hn : Pin u s 0 (C x) :=
    ⟨.inr (by rw [natDegree_C,zero_add]; exact hu.le),rim_lt (by rwa [natDegree_C,zero_add])⟩
  exact mem_strip.mpr (by simpa only [add_zero] using (mem_strip.mp hp).add hn)

lemma strip_sum (hu : s < u) (a x : K) (f : K[X] → ℂ) :
    (∑ p ∈ strip u s a, f p) = ∑ p ∈ strip u s a, f (p+C x) := by
  symm
  refine sum_nbij' (· + C x) (· + C (-x)) (fun _ hp => strip_translate hp hu _)
    (fun _ hp => strip_translate hp hu _) ?_ ?_ (fun _ _ => rfl)
  · intro p _; simp
  intro p _; simp

lemma cols_sum (hv : v ≤ u) (hs : s < v) (D : Arr K) (x y : K) (f : K[X] → K[X] → ℂ) :
    (∑ z ∈ cols u v s D, f z.1 z.2) =
      ∑ z ∈ cols u v s D, f (z.1+C x) (z.2+C y) := by
  rw [cols,sum_product,sum_product,strip_sum (hs.trans_le hv) D.a x]
  exact sum_congr rfl fun _ _ => strip_sum hs _ _ _

end DSWBlock.Transfer

end

end zStripCount

section zColumnZero

/-! Exact cancellation from the two independent constant coefficients.
The estimate at the boundary uses only the length of one interval. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {u v s : ℕ} {D : Arr K}
  {f : K → K → ℂ} {B : ℝ}

def ColGround (f : K → K → ℂ) := f 0 0=0 ∧ (∑ a, ∑ c, f a c)=0

lemma ColGround.shift (hf : ColGround f) (g x y : K) :
    (∑ z : K × K, f (g*(x+z.1)) (g*(y+z.2))) = 0 := by
  by_cases hg : g=0
  · simp [hg,hf.1]
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ hf.2
  refine Fintype.sum_equiv ((Equiv.addLeft x).trans (Equiv.mulLeft₀ g hg)) _ _ fun a => ?_
  exact Fintype.sum_equiv ((Equiv.addLeft y).trans (Equiv.mulLeft₀ g hg)) _ _ fun c => rfl

def colValue (f : K → K → ℂ) (g : K) (p r : K[X]) :=
  f (g * eval 0 p) (g * eval 0 r)

lemma cols_zero (hv : v ≤ u) (hs : s < v) (D : Arr K) (hf : ColGround f) (g : K) :
    (∑ z ∈ cols u v s D, colValue f g z.1 z.2) = 0 := by
  let w := fun (t : K × K) (z : K[X] × K[X]) =>
    colValue f g (z.1+C t.1) (z.2+C t.2)
  have ht (t : K × K) : (∑ z ∈ cols u v s D, w t z) =
      ∑ z ∈ cols u v s D, colValue f g z.1 z.2 :=
    (cols_sum hv hs D t.1 t.2 (colValue f g)).symm
  have hh : (∑ t, ∑ z ∈ cols u v s D, w t z) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun z _ => ?_
    simpa only [w,colValue,eval_add,eval_C] using hf.shift g (eval 0 z.1) (eval 0 z.2)
  simp only [ht,sum_const,card_univ,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

lemma cols_bound (hv : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0) (s : ℕ)
    (hf : ColGround f) (g : K) (hb : 0 ≤ B) (hB : ∀ a c, ‖f a c‖ ≤ B) :
    (Fintype.card K:ℝ)^s * ‖∑ z ∈ cols u v s D, colValue f g z.1 z.2‖ ≤
      (Fintype.card K:ℝ)^u * B := by
  by_cases he : s < v
  · rw [cols_zero hv he _ hf,norm_zero,mul_zero]
    positivity
  by_cases hu : u < s
  · rw [cols_empty hv hn hu,sum_empty,norm_zero,mul_zero]
    positivity
  have hc : ((cols u v s D).card:ℝ) ≤ (Fintype.card K:ℝ)^(u-s) := by
    have h := cols_card u v s D
    rw [Nat.sub_eq_zero_of_le (by omega : v ≤ s),add_zero] at h
    exact_mod_cast h
  calc
    _ ≤ (Fintype.card K:ℝ)^s * ∑ _z ∈ cols u v s D, B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => hB _ _)
    _ ≤ (Fintype.card K:ℝ)^s * ((Fintype.card K:ℝ)^(u-s) * B) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hb) (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : s ≤ u)]

end DSWBlock.Transfer

end

end zColumnZero

section zSieveBound

/-! A square-root estimate at every degree of the Möbius sieve. -/
noncomputable section
open Polynomial Finset
open UniqueFactorizationMonoid (moebius)
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {u v s : ℕ} {D : Arr K}
  {f : K → K → ℂ} {B : ℝ}

omit [Fintype K] in
lemma colValue_mul (f : K → K → ℂ) (g : K) (b p r : K[X]) :
    colValue f g (b*p) (b*r) = colValue f (g*eval 0 b) p r := by
  simp only [colValue,eval_mul,mul_assoc]

lemma one_degree (hv : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0) (s k : ℕ)
    (hf : ColGround f) (g : K) (hb : 0 ≤ B) (hB : ∀ a c, ‖f a c‖ ≤ B) :
    (Fintype.card K:ℝ)^s * ‖∑ b ∈ M K k, (moebius b:ℂ) *
      ∑ z ∈ cols u v (s+k) D, colValue f g (b*z.1) (b*z.2)‖ ≤
      (Fintype.card K:ℝ)^u * B := by
  have hq : (0:ℝ) < Fintype.card K := by positivity
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos hq k)
  rw [← mul_assoc,← pow_add,add_comm k,mul_sum]
  calc
    _ ≤ ∑ _b ∈ M K k, (Fintype.card K:ℝ)^u * B := by
      refine sum_le_sum fun b _ => ?_
      simp only [colValue_mul,norm_mul]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) (moebius_norm b)) (by positivity)).trans
          (cols_bound hv hn _ hf _ hb hB)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_M,Nat.cast_pow]

lemma primitive_bound (hv : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0) (s : ℕ)
    (hf : ColGround f) (g : K) (hb : 0 ≤ B) (hB : ∀ a c, ‖f a c‖ ≤ B) :
    (Fintype.card K:ℝ)^s * ‖∑ z ∈ primCols u v s D, colValue f g z.1 z.2‖ ≤
      ((u:ℝ)+1) * ((Fintype.card K:ℝ)^u * B) := by
  rw [primitive_expand hv hn]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _k ∈ range (u-s+1), (Fintype.card K:ℝ)^u * B :=
      sum_le_sum fun k _ => one_degree hv hn s k hf g hb hB
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add_one]
      exact mul_le_mul_of_nonneg_right (by gcongr; omega) (by positivity)

end DSWBlock.Transfer

end

end zSieveBound

section zColumnBound

/-! A uniform estimate for every centred weight of the constant first
column, including the correction used for the Steinberg component. -/
noncomputable section
open Polynomial Finset
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {u v s : ℕ} {D : Arr K} {H : K[X]}
  {f : K → K → ℂ} {B : ℝ}

def sieveCost (u : ℕ) (H : K[X]) := ((divs H).card:ℝ)*((u:ℝ)+1)

theorem first_bound (hvu : v ≤ u) (s : ℕ) (D : Arr K) (H : K[X])
    (hf : ColGround f) (hb : 0 ≤ B) (hB : ∀ a c, ‖f a c‖ ≤ B) :
    ‖∑ M ∈ framed u v s 0 H D, f (eval 0 M.a) (eval 0 M.c)‖ ≤
      sieveCost u H * (Fintype.card K:ℝ)^u * B := by
  by_cases hh : Valid u v s H D
  · rw [column_formula hh (fun a c => f (eval 0 a) (eval 0 c))]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _g ∈ divs H, ((u:ℝ)+1) * ((Fintype.card K:ℝ)^u * B) := by
        refine sum_le_sum fun g _ => ?_
        simp only [norm_mul,norm_pow,Complex.norm_natCast,eval_mul]
        exact primitive_bound hvu hh.left _ hf (eval 0 g) hb hB
      _ = _ := by rw [sum_const,nsmul_eq_mul,sieveCost]; ring
  have he : framed u v s 0 H D = ∅ :=
    eq_empty_of_forall_notMem (fun _ h => hh (frame_valid h))
  rw [he,sum_empty,norm_zero,sieveCost]
  positivity

omit [Fintype K] in
lemma layer_det (H : K[X]) (A : Arr K[X]) (he : A.det=H) :
    (layer 0 A).det = eval 0 H := by
  rw [layer_zero,Arr.det_map,he]
  rfl

lemma correction_bound (u : ℕ) (H : K[X]) :
    ‖∑ M ∈ framed u u 0 0 H 1, correction (eval 0 H) (layer 0 M)‖ ≤
      sieveCost u H * (Fintype.card K:ℝ)^u := by
  have he (M) (h : M ∈ framed u u 0 0 H 1) :
      correction (eval 0 H) (layer 0 M) = columnSign (eval 0 M.a) (eval 0 M.c) := by
    rw [correction,ite_eq_left (layer_det H M (framed_iff.mp h).1),layer_zero]
    rfl
  rw [sum_congr rfl he]
  simpa only [mul_one] using first_bound (le_refl u) 0 1 H
    (show ColGround (columnSign (K := K)) from ⟨by simp [columnSign],col_zero K⟩)
    zero_le_one sign_col

end DSWBlock.Transfer

end

end zColumnBound

section zModularStrips

/-! Cancellation in two polynomial intervals over an arbitrary finite
quotient. The cover radius only enters the boundary estimate. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Transfer
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {u v s r : ℕ} {p x : K[X]} {a : K}

def Covers (π : K[X] →+* R) (r : ℕ) : Prop :=
  ∀ z : R, ∃ x ∈ V K r, π x = z

omit [Fintype R] in
lemma cover_mk {Q : K[X]} (hQ : Q ≠ 0) :
    Covers (AdjoinRoot.mk Q) Q.natDegree := by
  intro z
  obtain ⟨⟨x,hx⟩,e⟩ := (Plane.residueEquiv hQ).surjective z
  exact ⟨x,hx,e⟩

lemma pin_low (hx : x ∈ V K r) (hs : s+r ≤ u) : Pin u s 0 x := by
  rcases mem_iff.mp hx with e | h
  · subst x
    exact ⟨.inl rfl,by simp⟩
  exact ⟨.inr (by omega),rim_lt (by omega)⟩

lemma strip_free (hp : p ∈ strip u s a) (hx : x ∈ V K r) (hs : s+r ≤ u) :
    p+x ∈ strip u s a :=
  mem_strip.mpr (by simpa only [add_zero] using (mem_strip.mp hp).add (pin_low hx hs))

lemma strip_invar (hs : s+r ≤ u) (a : K) (hx : x ∈ V K r) (f : K[X] → ℂ) :
    (∑ p ∈ strip u s a, f p) = ∑ p ∈ strip u s a, f (p+x) := by
  symm
  have hnx : -x ∈ V K r := mem_iff.mpr (by simpa using mem_iff.mp hx)
  refine sum_nbij' (· + x) (· + -x) (fun _ hp => strip_free hp hx hs)
    (fun _ hp => strip_free hp hnx hs) ?_ ?_ (fun _ _ => rfl)
  · intro p _; simp
  intro p _; simp

omit [Fintype R] in
lemma residue_shift (hc : Covers π r) (hv : v ≤ u) (hs : s+r ≤ v)
    (D : Arr K) (x y : R) (f : R → R → ℂ) :
    (∑ z ∈ cols u v s D, f (π z.1 + x) (π z.2 + y)) =
      ∑ z ∈ cols u v s D, f (π z.1) (π z.2) := by
  obtain ⟨p,hp,rfl⟩ := hc x
  obtain ⟨q,hq,rfl⟩ := hc y
  rw [cols,sum_product,sum_product]
  conv_rhs => rw [strip_invar (hs.trans hv) D.a hp]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [strip_invar hs D.c hq]
  simp only [map_add]

def ResidueGround (f : R → R → ℂ) : Prop :=
  (∀ x y, ¬IsCoprime x y → f x y=0) ∧ (∑ x, ∑ y, f x y)=0

lemma ResidueGround.shift {f : R → R → ℂ} (hf : ResidueGround f) (g x y : R) :
    (∑ z : R × R, f (g*(x+z.1)) (g*(y+z.2))) = 0 := by
  by_cases hg : IsUnit g
  · obtain ⟨w,rfl⟩ := hg
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ hf.2
    refine Fintype.sum_equiv ((Equiv.addLeft x).trans (Units.mulLeft w)) _ _ fun a => ?_
    exact Fintype.sum_equiv ((Equiv.addLeft y).trans (Units.mulLeft w)) _ _ fun c => rfl
  refine sum_eq_zero fun z _ => hf.1 _ _ fun h => hg ?_
  exact h.isUnit_of_dvd' (dvd_mul_right _ _) (dvd_mul_right _ _)

lemma residue_zero (hc : Covers π r) (hv : v ≤ u) (hs : s+r ≤ v)
    (D : Arr K) {f : R → R → ℂ} (hf : ResidueGround f) (g : R) :
    (∑ z ∈ cols u v s D, f (g*π z.1) (g*π z.2)) = 0 := by
  let w := fun (t : R × R) (z : K[X] × K[X]) =>
    f (g*(π z.1+t.1)) (g*(π z.2+t.2))
  have ht (t : R × R) : (∑ z ∈ cols u v s D, w t z) =
      ∑ z ∈ cols u v s D, f (g*π z.1) (g*π z.2) :=
    residue_shift hc hv hs D t.1 t.2 (fun a c => f (g*a) (g*c))
  have hh : (∑ t, ∑ z ∈ cols u v s D, w t z) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun z _ => hf.shift g (π z.1) (π z.2)
  simp only [ht,sum_const,card_univ,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

end DSWBlock.Transfer

end

end zModularStrips

section zModularSieve

/-! A first-column estimate over a finite quotient. The constant lost
here depends only on the quotient, independently of the determinant. -/
noncomputable section
open Polynomial Finset CuspWindow
open UniqueFactorizationMonoid (moebius)
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Transfer
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {u v s r : ℕ} {D : Arr K} {f : R → R → ℂ} {B : ℝ}

lemma residue_boundary (hc : Covers π r) (hv : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0)
    (s : ℕ) (hf : ResidueGround f) (g : R) (hb : 0 ≤ B) (hB : ∀ a c, ‖f a c‖ ≤ B) :
    (Fintype.card K:ℝ)^s * ‖∑ z ∈ cols u v s D, f (g*π z.1) (g*π z.2)‖ ≤
      (Fintype.card K:ℝ)^(u+r) * B := by
  by_cases he : s+r ≤ v
  · rw [residue_zero hc hv he _ hf,norm_zero,mul_zero]
    positivity
  by_cases hu : u < s
  · rw [cols_empty hv hn hu,sum_empty,norm_zero,mul_zero]
    positivity
  have hq : (1:ℕ) ≤ Fintype.card K := Fintype.card_pos
  have hx := (cols_card u v s D).trans
    (Nat.pow_le_pow_right hq (by omega : u-s+(v-s) ≤ u-s+r))
  have h : ((cols u v s D).card:ℝ) ≤ (Fintype.card K:ℝ)^(u-s+r) := by exact_mod_cast hx
  calc
    _ ≤ (Fintype.card K:ℝ)^s * ∑ _z ∈ cols u v s D, B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => hB _ _)
    _ ≤ (Fintype.card K:ℝ)^s * ((Fintype.card K:ℝ)^(u-s+r) * B) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hb) (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,show s+(u-s+r)=u+r by omega]

lemma residue_one (hc : Covers π r) (hv : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0) (s k : ℕ)
    (hf : ResidueGround f) (g : R) (hb : 0 ≤ B) (hB : ∀ a c, ‖f a c‖ ≤ B) :
    (Fintype.card K:ℝ)^s * ‖∑ b ∈ M K k, (moebius b:ℂ) *
      ∑ z ∈ cols u v (s+k) D, f (g*π (b*z.1)) (g*π (b*z.2))‖ ≤
      (Fintype.card K:ℝ)^(u+r) * B := by
  have hq : (0:ℝ) < Fintype.card K := by positivity
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos hq k)
  rw [← mul_assoc,← pow_add,add_comm k,mul_sum]
  calc
    _ ≤ ∑ _b ∈ M K k, (Fintype.card K:ℝ)^(u+r) * B := by
      refine sum_le_sum fun b _ => ?_
      simp only [map_mul,← mul_assoc g,norm_mul]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) (moebius_norm b)) (by positivity)).trans
          (residue_boundary hc hv hn _ hf _ hb hB)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_M,Nat.cast_pow]

lemma residue_primitive (hc : Covers π r) (hv : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0)
    (s : ℕ) (hf : ResidueGround f) (g : R) (hb : 0 ≤ B) (hB : ∀ a c, ‖f a c‖ ≤ B) :
    (Fintype.card K:ℝ)^s * ‖∑ z ∈ primCols u v s D, f (g*π z.1) (g*π z.2)‖ ≤
      ((u:ℝ)+1) * ((Fintype.card K:ℝ)^(u+r) * B) := by
  rw [primitive_expand hv hn s (fun p b => f (g*π p) (g*π b))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _k ∈ range (u-s+1), (Fintype.card K:ℝ)^(u+r) * B :=
      sum_le_sum fun k _ => residue_one hc hv hn s k hf g hb hB
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add_one]
      exact mul_le_mul_of_nonneg_right (by gcongr; omega) (by positivity)

theorem residue_first (hc : Covers π r) (hvu : v ≤ u) (s : ℕ) (D : Arr K) (H : K[X])
    (hf : ResidueGround f) (hb : 0 ≤ B) (hB : ∀ a c, ‖f a c‖ ≤ B) :
    ‖∑ M ∈ framed u v s 0 H D, f (π M.a) (π M.c)‖ ≤
      sieveCost u H * (Fintype.card K:ℝ)^(u+r) * B := by
  by_cases hh : Valid u v s H D
  · rw [column_formula hh (fun a c => f (π a) (π c))]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _g ∈ divs H, ((u:ℝ)+1) * ((Fintype.card K:ℝ)^(u+r) * B) := by
        refine sum_le_sum fun g _ => ?_
        simp only [norm_mul,norm_pow,Complex.norm_natCast,map_mul]
        exact residue_primitive hc hvu hh.left _ hf (π g) hb hB
      _ = _ := by rw [sum_const,nsmul_eq_mul,sieveCost]; ring
  have he : framed u v s 0 H D = ∅ :=
    eq_empty_of_forall_notMem (fun _ h => hh (frame_valid h))
  rw [he,sum_empty,norm_zero,sieveCost]
  positivity

end DSWBlock.Transfer

end

end zModularSieve

section zModularOrbit

/-! First columns and prescribed determinant over a finite commutative ring. -/
noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Transfer
open Plane
variable {R : Type} [CommRing R] {A M : Arr R} {x y : R}

lemma regular_left {w : R × R} (hw : IsCoprime w.1 w.2) :
    ∃ U : Arr R, U.det = 1 ∧ U.act (1,0) = w := by
  obtain ⟨a,b,h⟩ := hw
  exact ⟨⟨w.1,-b,w.2,a⟩,by simp only [Arr.det]; linear_combination h,
    by simp [Arr.act]⟩

def specialPerm (A : Arr R) (ha : A.det=1) : Equiv.Perm (Arr R) where
  toFun M := A*M
  invFun M := A.adj*M
  left_inv M := by dsimp only; rw [← mul_assoc,Arr.adj_mul,ha,Arr.scalar_one,one_mul]
  right_inv M := by dsimp only; rw [← mul_assoc,Arr.mul_adj,ha,Arr.scalar_one,one_mul]

lemma second_unique (h : IsUnit A.det) (e : A*Arr.upper x=A*Arr.upper y) : x=y := by
  have he := congrArg (fun B => A.adj * B) e
  rw [← mul_assoc,← mul_assoc,A.adj_mul] at he
  exact h.mul_left_cancel (by simpa [Arr.scalar,Arr.upper] using congrArg Arr.b he)

lemma second_surj (h : IsUnit A.det) (he : M.det=A.det) (ha : M.a=A.a) (hc : M.c=A.c) :
    ∃ x, A*Arr.upper x=M := by
  let d : R := ↑h.unit⁻¹
  have hd : d * A.det = 1 := h.val_inv_mul
  have hz : A.adj * M = Arr.scalar A.det * Arr.upper (d*(A.d*M.b-A.b*M.d)) := by
    have hx : A.det * (d*(A.d*M.b-A.b*M.d)) = A.d*M.b-A.b*M.d := by
      rw [← mul_assoc,mul_comm A.det,hd,one_mul]
    rw [Arr.det,ha,hc] at he
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp only [Arr.mul_a,Arr.mul_b,Arr.mul_c,Arr.mul_d,Arr.adj,
      Arr.scalar,Arr.upper,ha,hc,hx] <;> first | linear_combination he | simp [Arr.det]; ring
  refine ⟨d*(A.d*M.b-A.b*M.d),?_⟩
  have e := congrArg (fun B => A * B) hz
  rw [← mul_assoc,A.mul_adj,← mul_assoc,← A.scalar_comm,mul_assoc] at e
  have e' := congrArg (fun B => Arr.scalar d * B) e.symm
  rwa [← mul_assoc,← mul_assoc (Arr.scalar d) _ M,Arr.scalar_mul,hd,Arr.scalar_one,one_mul,one_mul] at e'

lemma column_primitive (h : IsUnit A.det) : IsCoprime A.a A.c := by
  refine ⟨↑h.unit⁻¹ * A.d,-(↑h.unit⁻¹ * A.b),?_⟩
  calc
    _ = (↑h.unit⁻¹:R) * A.det := by simp only [Arr.det]; ring
    _ = 1 := h.val_inv_mul

variable [Fintype R]

def front (h : R) (f : Arr R → ℂ) (a c : R) : ℂ :=
  (∑ M : Arr R with M.det=h ∧ M.a=a ∧ M.c=c, f M) / (Fintype.card R : ℂ)

lemma front_eval (h : IsUnit A.det) (f : Arr R → ℂ) :
    front A.det f A.a A.c = (∑ x, f (A*Arr.upper x)) / (Fintype.card R : ℂ) := by
  rw [front]
  congr 1
  symm
  refine sum_bij (fun x _ => A*Arr.upper x) ?_ (fun _ _ _ _ e => second_unique h e)
    ?_ (fun _ _ => rfl)
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _,by simp,by simp [Arr.upper],by simp [Arr.upper]⟩
  intro M hM
  obtain ⟨_,hd,ha,hc⟩ := mem_filter.mp hM
  obtain ⟨x,hx⟩ := second_surj h hd ha hc
  exact ⟨x,mem_univ _,hx⟩

lemma front_bound {h : R} (hh : IsUnit h) {f : Arr R → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ A, A.det=h → ‖f A‖ ≤ B) (a c : R) :
    ‖front h f a c‖ ≤ B := by
  by_cases he : ∃ A : Arr R, A.det=h ∧ A.a=a ∧ A.c=c
  · obtain ⟨A,rfl,rfl,rfl⟩ := he
    rw [front_eval hh,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x : R, B := sum_le_sum fun _ _ => hf _ (by simp)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  have hz : (univ.filter (fun M : Arr R => M.det=h ∧ M.a=a ∧ M.c=c)) = ∅ :=
    eq_empty_of_forall_notMem fun M hM => he ⟨M,(mem_filter.mp hM).2⟩
  rwa [front,hz,sum_empty,zero_div,norm_zero]

lemma front_ground {h : R} (hh : IsUnit h) {f : Arr R → ℂ}
    (hf : (∑ M : Arr R with M.det=h, f M)=0) : ResidueGround (front h f) := by
  constructor
  · refine fun a c h => ?_
    rw [front,sum_eq_zero,zero_div]
    intro M hM
    obtain ⟨_,hd,rfl,rfl⟩ := mem_filter.mp hM
    exact (h (column_primitive (hd ▸ hh))).elim
  simp only [front,← sum_div,sum_filter]
  have he : (∑ a, ∑ c, ∑ M : Arr R, if M.det=h ∧ M.a=a ∧ M.c=c then f M else 0)
      = ∑ M : Arr R with M.det=h, f M := by
    rw [sum_filter]
    calc
      _ = ∑ M : Arr R, ∑ a, ∑ c, if M.det=h ∧ M.a=a ∧ M.c=c then f M else 0 := by
        conv_lhs => enter [2,a]; rw [sum_comm]
        rw [sum_comm]
      _ = _ := by
        refine sum_congr rfl fun M _ => ?_
        by_cases hd : M.det=h <;> simp [hd,ite_and]
  rw [he,hf,zero_div]

end DSWBlock.Transfer

end

end zModularOrbit

section zModularMean

/-! For centred vectors the matrix coefficients have zero mean on
each determinant fibre. Averaging on the right reads the first column. -/
noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Transfer
open Plane
variable {R : Type} [CommRing R] [Fintype R] {F : Vec R}

def imageMass (h : R) (z w : R × R) :=
  ∑ M : Arr R, if M.det=h ∧ M.act z=w then (1:ℂ) else 0

lemma imageMass_const (h : R) (z : R × R) {w : R × R} (hw : IsCoprime w.1 w.2) :
    imageMass h z (1,0) = imageMass h z w := by
  obtain ⟨U,hU,rfl⟩ := regular_left hw
  refine Fintype.sum_equiv (specialPerm U hU) _ _ fun M => ?_
  have hi := (U.perm (by rw [hU]; exact isUnit_one)).injective
  have he : U.act (M.act z)=U.act (1,0) ↔ M.act z=(1,0) := hi.eq_iff
  simp only [specialPerm,Equiv.coe_fn_mk,Arr.det_mul,hU,one_mul,Arr.act_mul,he]

lemma determinant_total (hf : Regular F) (ht : total F=0) (h : R) :
    (∑ M : Arr R with M.det=h, pull M.act F) = 0 := by
  refine PiLp.ext fun z => ?_
  rw [eval_sum,PiLp.zero_apply]
  calc
    _ = ∑ w, imageMass h z w * F w := by
      simp only [imageMass,sum_mul,sum_filter,pull_eval]
      rw [sum_comm (s:=univ) (t:=univ)]
      refine sum_congr rfl fun M _ => ?_
      rw [sum_eq_single_of_mem (M.act z) (mem_univ _)]
      · simp
      intro w _ hw
      simp [Ne.symm hw]
    _ = ∑ w, imageMass h z (1,0) * F w := by
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : IsCoprime w.1 w.2
      · rw [imageMass_const h z hw]
      rw [show F w = 0 from hf.vanish _ _ hw,mul_zero,mul_zero]
    _ = 0 := by rw [← mul_sum,← Plane.total_def,ht,mul_zero]

def matrixCoeff (F G : Vec R) (M : Arr R) := ⟪G,pull M.act F⟫_ℂ

lemma matrix_ground (hf : Regular F) (ht : total F=0) (G : Vec R) {h : R} (hh : IsUnit h) :
    ResidueGround (front h (matrixCoeff F G)) := by
  apply front_ground hh
  rw [show (∑ M : Arr R with M.det=h, matrixCoeff F G M) =
    ⟪G,∑ M : Arr R with M.det=h, pull M.act F⟫_ℂ by rw [inner_sum]; rfl,
    determinant_total hf ht,inner_zero_right]

lemma matrix_bound (F G : Vec R) {h : R} (hh : IsUnit h) (a c : R) :
    ‖front h (matrixCoeff F G) a c‖ ≤ ‖G‖ * ‖F‖ := by
  apply front_bound hh (by positivity)
  intro M he
  refine (norm_inner_le_norm _ _).trans ?_
  rw [show ‖pull M.act F‖ = ‖F‖ from pull_norm (M.perm (he ▸ hh)) F]

lemma matrix_read (F G : Vec R) {M : Arr R} (hh : IsUnit M.det) :
    ⟪G,A (pull M.act F)⟫_ℂ = front M.det (matrixCoeff F G) M.a M.c := by
  rw [front_eval hh,A_def,inner_smul_right,inner_sum,div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [matrixCoeff]
  congr 1
  refine PiLp.ext fun ⟨a,c⟩ => ?_
  rw [T_eval,pull_eval,pull_eval,Arr.act_mul]
  simp [Arr.upper,Arr.act]

end DSWBlock.Transfer

end

end zModularMean

section zMeanHecke

/-! A bound on the full-translation mean of each framed coefficient,
uniform in the source height. Above the cover radius this is the full
operator. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Transfer
open Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {u v s r : ℕ} {D : Arr K} {H x : K[X]} {F : Vec R}

lemma mean_pair (hc : Covers π r) (hv : v ≤ u) (hh : IsUnit (π H))
    (s : ℕ) (D : Arr K) (hf : Regular F) (ht : total F=0) (G : Vec R) :
    ‖⟪G, A (hecke π u v s 0 H D F)⟫_ℂ‖ ≤
      sieveCost u H * (Fintype.card K:ℝ)^(u+r) * (‖G‖ * ‖F‖) := by
  rw [hecke,map_sum,inner_sum]
  have he (M : Arr K[X]) (hm : M ∈ framed u v s 0 H D) :
      ⟪G,A (op π M F)⟫_ℂ = front (π H) (matrixCoeff F G) (π M.a) (π M.c) := by
    have hx : (M.map π).det = π H := by rw [Arr.det_map,(framed_iff.mp hm).1]
    rw [op,matrix_read F G (show IsUnit (M.map π).det from hx ▸ hh),hx]
    rfl
  rw [sum_congr rfl he]
  exact residue_first hc hv s D H (matrix_ground hf ht G hh) (by positivity)
    (matrix_bound F G hh)

theorem mean_hecke (hc : Covers π r) (hv : v ≤ u) (hh : IsUnit (π H))
    (s : ℕ) (D : Arr K) (hf : Regular F) (ht : total F=0) :
    ‖A (hecke π u v s 0 H D F)‖ ≤
      sieveCost u H * (Fintype.card K:ℝ)^(u+r) * ‖F‖ := by
  let G := A (hecke π u v s 0 H D F)
  have hx : ‖G‖^2 ≤ sieveCost u H * (Fintype.card K:ℝ)^(u+r) * (‖G‖ * ‖F‖) := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ)]
    exact (Complex.re_le_norm _).trans (mean_pair hc hv hh s D hf ht G)
  change ‖G‖ ≤ _
  rcases (norm_nonneg G).eq_or_lt with h|h
  · rw [← h,sieveCost]; positivity
  apply le_of_mul_le_mul_left _ h
  convert hx using 1 <;> ring

lemma free_mem {M : Arr K[X]} (hx : x ∈ V K s) (h : M ∈ framed u v s 0 H D) :
    M * Arr.upper x ∈ framed u v s 0 H D := by
  obtain ⟨hh,hn,hp,hq,hr,ht⟩ := framed_iff.mp h
  have ha : Pin s 0 0 x := pin_low hx (by omega)
  rw [framed_iff,Arr.det_mul,Arr.det_upper,mul_one]
  refine ⟨hh,hn,?_,?_,?_,?_⟩
  · simpa [Arr.upper] using hp
  · simpa [Arr.upper,add_comm] using hp.change hq ha
  · simpa [Arr.upper] using hr
  simpa [Arr.upper,add_comm] using hr.change ht ha

omit [Fintype R] in
lemma hecke_fixed (π : K[X] →+* R) (hx : x ∈ V K s) (u v : ℕ) (H : K[X]) (D : Arr K)
    (F : Vec R) : T (π x) (hecke π u v s 0 H D F) = hecke π u v s 0 H D F := by
  have hnx : -x ∈ V K s := mem_iff.mpr (by simpa using mem_iff.mp hx)
  rw [hecke,map_sum]
  refine sum_nbij' (· * Arr.upper x) (· * Arr.upper (-x))
    (fun _ h => free_mem hx h) (fun _ h => free_mem hnx h) ?_ ?_ ?_
  · intro M _; simp [mul_assoc]
  · intro M _; simp [mul_assoc]
  intro M _
  rw [op_mul,op_upper]

lemma hecke_full (hc : Covers π r) (hs : r ≤ s) (u v : ℕ) (H : K[X]) (D : Arr K)
    (F : Vec R) : A (hecke π u v s 0 H D F) = hecke π u v s 0 H D F := by
  apply A_fix
  intro a
  obtain ⟨x,hx,rfl⟩ := hc a
  exact hecke_fixed π (V_subset hs hx) _ _ _ _ _

theorem high_hecke (hc : Covers π r) (hv : v ≤ u) (hh : IsUnit (π H))
    (hs : r ≤ s) (D : Arr K) (hf : Regular F) (ht : total F=0) :
    ‖hecke π u v s 0 H D F‖ ≤ sieveCost u H * (Fintype.card K:ℝ)^(u+r) * ‖F‖ := by
  rw [← hecke_full hc hs]
  exact mean_hecke hc hv hh s D hf ht

end DSWBlock.Transfer

end

end zMeanHecke

section zMeanAlong

/-! Translation means of the individual height transitions. -/
noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Plane
open Transfer
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {s t r n : ℕ} {H : K[X]} {F : HeckeFamily K R}

omit [Fintype R] in
lemma along_framed (π : K[X] →+* R) (H : K[X]) (F : HeckeFamily K R)
    (s t : ℕ) (D : Arr K) :
    along π H F s t D =
      ∑ E, hecke π (t+drift s t H) (drift s t H) s 0 H E (F t (E*D)) := by
  simp only [along,hecke,framed,sum_filter,links,face]
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun M _ => by simp

lemma move_fixed (hc : Covers π r) (hs : r ≤ s) (H : K[X]) (F : HeckeFamily K R) (D : Arr K) :
    A (move π H F s D) = move π H F s D := by
  simp only [move,along_framed,map_sum,LinearMap.map_smul_of_tower,hecke_full hc hs]

def heightScale (K : Type) [Fintype K] (s : ℕ) := Real.sqrt ((Fintype.card K:ℝ)^s)

omit [Field K] in
lemma heightScale_pos (K : Type) [Fintype K] [Nonempty K] (s : ℕ) :
    0 < heightScale K s := by unfold heightScale; positivity

omit [Field K] in
lemma heightScale_sq (K : Type) [Fintype K] (s : ℕ) :
    heightScale K s ^ 2 = (Fintype.card K:ℝ)^s := Real.sq_sqrt (by positivity)

lemma cost_height (H : K[X]) (s t r : ℕ) :
    (Fintype.card K:ℝ)^(t+drift s t H+r) ≤
      (Fintype.card K:ℝ)^r * rootSize H * heightScale K s * (Fintype.card K:ℝ)^t := by
  have ha := heightScale_pos K s
  have hb := rootSize_pos H
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,heightScale_sq,rootSize_sq,← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by exact_mod_cast (Fintype.card_pos (α:=K)))
  unfold drift
  omega

def edgeMass (F : HeckeFamily K R) (t : ℕ) :=
  (Fintype.card K:ℝ)^t * ∑ E : Arr K, ∑ D : Arr K, ‖F t (E*D)‖

omit [CommRing R] in
lemma edgeMass_nonneg (F : HeckeFamily K R) (t : ℕ) : 0 ≤ edgeMass F t := by
  unfold edgeMass; positivity

def rowRate (H : K[X]) (r n : ℕ) :=
  (divs H).card * ((n:ℝ)+H.natDegree+1) * ((Fintype.card K:ℝ)^r * rootSize H)

lemma rowRate_nonneg (H : K[X]) (r n : ℕ) : 0 ≤ rowRate H r n := by
  have := rootSize_pos H
  unfold rowRate; positivity

lemma mean_along (hc : Covers π r) (hh : IsUnit (π H)) (hf : Clean F)
    (ht : t < n) (s : ℕ) (D : Arr K) :
    ‖A (along π H F s t D)‖ ≤ rowRate H r n * heightScale K s * edgeMass F t := by
  have ha := heightScale_pos K s
  have hb := rootSize_pos H
  by_cases hl : (links s t H).Nonempty
  · obtain ⟨M,hM⟩ := hl
    have hd := (link_deg hM).2.1
    have he : ((t+drift s t H:ℕ):ℝ)+1 ≤ (n:ℝ)+H.natDegree+1 := by
      exact_mod_cast (show t+drift s t H+1 ≤ n+H.natDegree+1 by omega)
    rw [along_framed,map_sum,edgeMass,← mul_assoc,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun E _ => ?_)
    refine (mean_hecke hc (Nat.le_add_left _ _) hh s E (hf t (E*D)).1 (hf t (E*D)).2).trans ?_
    unfold sieveCost rowRate
    have hx := cost_height H s t r
    have hy := single_le_sum (f:=fun D : Arr K => ‖F t (E*D)‖) (fun _ _ => norm_nonneg _)
      (mem_univ D)
    calc
      _ ≤ (divs H).card * ((n:ℝ)+H.natDegree+1) *
          ((Fintype.card K:ℝ)^r * rootSize H * heightScale K s * (Fintype.card K:ℝ)^t) *
          ∑ D : Arr K, ‖F t (E*D)‖ := by gcongr
      _ = _ := by ring
  rw [along,not_nonempty_iff_eq_empty.mp hl,sum_empty,map_zero,norm_zero]
  exact mul_nonneg (mul_nonneg (rowRate_nonneg ..) ha.le) (edgeMass_nonneg ..)

end DSWBlock.Plane

end

end zMeanAlong
