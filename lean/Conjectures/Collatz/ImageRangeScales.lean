import Mathlib
import Conjectures.Collatz.ImageJointContraction
open Finset AnchorFusion AnchorFusion.MultiJoint
noncomputable section
namespace WidthProof

def width (s : Finset Lab) := s.sup fun p => s.sup fun q => p.1 - q.1
lemma bound {s : Finset Lab} {p q : Lab} (hp : p ∈ s) (hq : q ∈ s) :
    p.1 - q.1 ≤ width s :=
  le_trans (le_sup (f := fun q : Lab => p.1 - q.1) hq)
    (le_sup (f := fun p : Lab => s.sup fun q => p.1 - q.1) hp)

lemma ins (s : Finset Lab) (p q : Lab) (hq : q ∈ s) :
    (width (insert p s) : ℝ) ≤ width s + height (encode p q) := by
  have aux (k : ℕ) (h : p.1 ≤ q.1+k) (g : q.1 ≤ p.1+k) :
      width (insert p s) ≤ width s + k := by
    apply Finset.sup_le
    intro a ha0
    apply Finset.sup_le
    intro b hb0
    rcases mem_insert.mp ha0 with ea|ha <;> rcases mem_insert.mp hb0 with eb|hb
    · subst a; subst b; omega
    · subst a
      have := bound hq hb
      omega
    · subst b
      have := bound ha hq
      omega
    · have := bound ha hb
      omega
  by_cases h : p.1 ≤ q.1
  · rw [gap p q h, ← Nat.cast_sub h]
    exact_mod_cast aux (q.1-p.1) (by omega) (by omega)
  · have g : q.1 ≤ p.1 := by omega
    rw [encode_symm,gap q p g, ← Nat.cast_sub g]
    exact_mod_cast aux (p.1-q.1) (by omega) (by omega)

def runW : ℕ → Finset Lab → ℝ
  | 0, s => (width s : ℝ)
  | n+1, s => (runW n (s.image advance) + runW n (s.image alt)) / 2

lemma singleW (n : ℕ) (p : Lab) : runW n {p} = 0 := by
  induction n generalizing p with
  | zero => simp [runW,width]
  | succ n ih => simp [runW,ih]

lemma insertW (n : ℕ) (s : Finset Lab) (p q : Lab) (hq : q ∈ s) :
    runW n (insert p s) ≤ runW n s + ev n height (encode p q) := by
  induction n generalizing s p q with
  | zero =>
    exact ins s p q hq
  | succ n ih =>
    have u := ih _ (advance p) _ (mem_image_of_mem advance hq)
    have v := ih _ (alt p) _ (mem_image_of_mem alt hq)
    have h : ev n height (encode (advance p) (advance q)) + ev n height (encode (alt p) (alt q))
        = 2 * ev (n+1) height (encode p q) := two_lifts (ev n height) p q
    rw [runW,runW,image_insert,image_insert]
    linarith only [h,u,v]

def totalW (j l : ℕ) : ℝ := ∑ x ∈ range (2^j), (width (shapes j l x) : ℝ)
lemma countW (m n l : ℕ) :
    totalW (m+n) l = 2^n * ∑ x ∈ range (2^m), runW n (shapes m l x) := by
  induction n generalizing m with
  | zero => simp [totalW,runW]
  | succ n ih =>
    rw [show m+(n+1) = m+1+n by omega,ih,pow_succ (2:ℕ),mul_two,sum_range_add,
      ← sum_add_distrib,pow_succ,mul_assoc]
    apply congrArg (fun v : ℝ => 2^n * v)
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [shapes_step,shapes_alt,runW]
    ring

def PriceW (C : ℝ) := ∀ n x, ev n height x * (1:ℝ) ≤ C * (1 + height x + size x)

variable {C : ℝ}

/-- Delete a label with minimal first coordinate, and join it to the next one.
The unused endpoint cost on the next label pays for this edge. -/
lemma chainW_aux (hC : 0 < C) (H : PriceW C) (n b : ℕ) (r : Lab) (hr : b ≤ r.1)
    (s : Finset Lab) (hb : ∀ a ∈ s, a.1 ≤ b)
    (p : Lab) (hp : p ∈ s) (low : ∀ a ∈ s, p.1 ≤ a.1) :
    runW n s * (1:ℝ) ≤ C * ((b:ℝ) - p.1 + s.card +
      2 * (∑ a ∈ s, size (encode a r)) - size (encode p r)) := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    by_cases ht : (s.erase p).Nonempty
    · obtain ⟨q,hq,hmin⟩ := exists_min_image (s.erase p) Prod.fst ht
      have sub := erase_subset p s
      have hq' := sub hq
      have hx := ih _ (erase_ssubset hp) (fun a h => hb a (sub h)) q hq hmin
      have ep := low q hq'
      have a := H n (encode p q)
      rw [gap p q ep] at a
      have d := mul_le_mul_of_nonneg_left (size_triangle p q r ep ((hb q hq').trans hr)) hC.le
      have u := mul_le_mul_of_nonneg_right (insertW n (s.erase p) p q hq) (show (0:ℝ) ≤ 1 by norm_num)
      rw [insert_erase hp,add_mul] at u
      have cs : (s.card:ℝ) = (s.erase p).card + (1:ℝ) := by
        exact_mod_cast (card_erase_add_one hp).symm
      have ss := sum_erase_add _ (fun a => size (encode a r)) hp
      rw [cs, ← ss]
      linarith only [hx,u,a,d]
    · have e : s = {p} := by
        have he := insert_erase hp
        rw [not_nonempty_iff_eq_empty.mp ht] at he
        exact he.symm
      have ep : (p.1:ℝ) ≤ b := by exact_mod_cast hb p hp
      rw [e,singleW,zero_mul,card_singleton,Nat.cast_one,sum_singleton]
      exact mul_nonneg hC.le (by linarith only [ep,size_nn (encode p r)])

lemma chainW (hC : 0 < C) (H : PriceW C) (n b : ℕ) (r : Lab) (hr : b ≤ r.1)
    (s : Finset Lab) (hs : s.Nonempty) (hb : ∀ a ∈ s, a.1 ≤ b) :
    runW n s * (1:ℝ) ≤ C * ((b:ℝ) + s.card + 2 * ∑ a ∈ s, size (encode a r)) := by
  obtain ⟨p,hp,lo⟩ := exists_min_image s Prod.fst hs
  apply (chainW_aux hC H n b r hr s hb p hp lo).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [size_nn (encode p r), Nat.cast_nonneg (α := ℝ) p.1]

lemma freshW {C : ℝ} (hC : 0 < C) (H : PriceW C) (a n b : ℕ)
    (s : Finset Lab) (hs : s.Nonempty) (hb : ∀ p ∈ s, p.1 ≤ b)
    (r : Lab) (hr : b+a ≤ r.1) :
    runW (a+n) s * (1:ℝ) ≤ C * ((b:ℝ) + a + s.card + 2 * distSum a s r) := by
  induction a generalizing b s r with
  | zero =>
    rw [Nat.zero_add,Nat.cast_zero,add_zero]
    exact chainW hC H n b r hr s hs hb
  | succ a ih =>
    have hu : ∀ p ∈ s.image advance, p.1 ≤ b+1 := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      have := hb q hq
      simp only [advance]
      omega
    have hv : ∀ p ∈ s.image alt, p.1 ≤ b+1 := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      have := hb q hq
      simp only [alt,advance,high]
      omega
    have u := ih (b+1) _ (hs.image advance) hu (advance r)
      (by simp only [advance]; omega)
    have v := ih (b+1) _ (hs.image alt) hv (alt r)
      (by simp only [alt,advance,high]; omega)
    have cu : ((s.image advance).card:ℝ) ≤ s.card := by exact_mod_cast card_image_le
    have cv : ((s.image alt).card:ℝ) ≤ s.card := by exact_mod_cast card_image_le
    have j := distSum_step a s r
    rw [show a+1+n = (a+n)+1 by omega,runW]
    push_cast at u v ⊢
    linarith only [u,v,mul_le_mul_of_nonneg_left j hC.le,
      mul_le_mul_of_nonneg_left cu hC.le,mul_le_mul_of_nonneg_left cv hC.le]

lemma prefixW {C : ℝ} (hC : 0 < C) (H : PriceW C) (m n l : ℕ)
    (hm : 0 < m) (hl : 0 < l) (hlm : l ≤ 2^m) (x : ℕ) (hx : x < 2^m) :
    runW (300*m+n) (shapes m l x) * (1:ℝ) ≤
      C * (301*(m:ℝ) + 203*(shapes m l x).card) := by
  have hs : (shapes m l x).Nonempty := (nonempty_range_iff.mpr hl.ne').image _
  have hb : ∀ a ∈ shapes m l x, a.1 ≤ m := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact Q_le _ _
  apply (freshW hC H (300*m) n m _ hs hb (pole m) le_rfl).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  push_cast
  linarith only [pole_sum m l x hm hlm hx]

lemma blockW {C : ℝ} (hC : 0 < C) (H : PriceW C) (m n l : ℕ)
    (hm : 0 < m) (hl : 0 < l) (hlm : l ≤ 2^m)
    (hw : (l:ℝ) * Real.sqrt (↑(l * scale m : ℕ)) * rho^m ≤ 1) :
    totalW (m+(300*m+n)) l * (1:ℝ) ≤
      2^(m+(300*m+n)) * (31000*C*((m:ℝ)+2)) := by
  rw [countW m _ l,mul_assoc,sum_mul,pow_add (2:ℝ) m (300*m+n)]
  have e := mean_shapes m l hl hw
  calc
    _ ≤ 2^(300*m+n) * ∑ x ∈ range (2^m), C * (301*(m:ℝ) + 203*(shapes m l x).card) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun x hx => prefixW hC H m n l hm hl hlm x (mem_range.mp hx)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
      push_cast
      have hx : (∑ x ∈ range (2^m), ((shapes m l x).card:ℝ)) ≤
          2^m * (151*((m:ℝ)+2)) := e.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hy := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^(300*m+n) * C)
      linarith only [hy,show (0:ℝ) ≤ 2^(300*m+n) * C * 2^m * m by positivity,
        show (0:ℝ) ≤ 2^(300*m+n) * C * 2^m by positivity]



lemma upper : ∃ C : ℝ, 0 < C ∧ ∀ h l : ℕ, 2 ≤ l →
    totalW h l ≤ 2^h * (C * (1 + Real.log l)) := by
  obtain ⟨C,hC,H⟩ := budget_uniform
  have price : PriceW C := by
    intro n x
    rw [mul_one]
    apply le_trans _ (H n x)
    unfold budget
    linarith only [ev_height_le n x]
  refine ⟨(301+31000*C)*1802,by positivity,?_⟩
  intro h l hl
  obtain ⟨m,hm,hlm,hw,hs⟩ := MultiJoint.choose_prefix (show 0 < l by omega)
  have aux : totalW h l ≤ 2^h * ((301+31000*C)*((m:ℝ)+2)) := by
    by_cases e : h ≤ 301*m
    · have small : (h:ℝ) ≤ 301*m := by exact_mod_cast e
      have w (x : ℕ) : width (shapes h l x) ≤ h := by
        apply Finset.sup_le
        intro p hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        apply Finset.sup_le
        intro q _
        exact (Nat.sub_le _ _).trans (Q_le _ _)
      unfold totalW
      calc
        _ ≤ ∑ _x ∈ range (2^h), (h:ℝ) := sum_le_sum fun x _ => Nat.cast_le.mpr (w x)
        _ = 2^h * (h:ℝ) := by simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) m)]
    · let n := h-(m+300*m)
      have eq : m+(300*m+n) = h := by unfold n; omega
      have v := blockW hC price m n l hm (by omega) hlm hw
      rw [eq,mul_one] at v
      exact v.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
  apply aux.trans
  rw [mul_assoc (301+31000*C)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)


def phi (t x : ℝ) := t^2 - (max (t-x) 0)^2
lemma phi_nn {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) : 0 ≤ phi t x := by
  unfold phi
  apply sub_nonneg.mpr
  have h : max (t-x) 0 ≤ t := max_le (by linarith) ht
  exact pow_le_pow_left₀ (le_max_right _ _) h _

lemma phi_step (t x y z : ℝ) (h : 2*x ≤ y+z) (hy : x-1 ≤ y) (hz : x-1 ≤ z) :
    2*phi t x ≤ phi t y + phi t z + 2 := by
  let d := min 1 (y-x)
  have dy : x+d ≤ y := by unfold d; linarith [min_le_right (1:ℝ) (y-x)]
  have dz : x-d ≤ z := by
    unfold d
    rcases le_total 1 (y-x) with a|a
    · rw [min_eq_left a]; linarith
    · rw [min_eq_right a]; linarith
  have dn : -1 ≤ d := le_min (by norm_num) (by linarith)
  have ds : d^2 ≤ 1 := by nlinarith [show d ≤ 1 from min_le_left _ _]
  let w := max (t-x) 0
  have aux (u v : ℝ) (e : x+v ≤ u) : (max (t-u) 0)^2 ≤ (w-v)^2 := by
    by_cases hu : t-u ≤ 0
    · rw [max_eq_right hu, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left (le_of_not_ge hu)]
      apply pow_le_pow_left₀ (by linarith) _ 2
      unfold w
      linarith [le_max_left (t-x) 0]
  have a := aux y d dy
  have b := aux z (-d) (by linarith)
  unfold phi
  unfold w at a b
  linarith only [a,b,ds]

lemma width_step (s : Finset Lab) :
    2 * width s ≤ width (s.image advance) + width (s.image alt) ∧
    width s ≤ width (s.image advance) + 1 ∧ width s ≤ width (s.image alt) + 1 := by
  have aux (p q : Lab) (hp : p ∈ s) (hq : q ∈ s) :
      2*(p.1-q.1) ≤ width (s.image advance) + width (s.image alt) ∧
      p.1-q.1 ≤ width (s.image advance)+1 ∧ p.1-q.1 ≤ width (s.image alt)+1 := by
    have u := bound (mem_image_of_mem advance hp) (mem_image_of_mem advance hq)
    have v := bound (mem_image_of_mem alt hp) (mem_image_of_mem alt hq)
    have ep : (3:ℕ)^p.1 % 2 = 1 := by exact_mod_cast three_rem p.1
    have eq : (3:ℕ)^q.1 % 2 = 1 := by exact_mod_cast three_rem q.1
    simp only [alt,advance,high] at v
    simp only [advance] at u
    change (p.1+p.2 % 2)-(q.1+q.2 % 2) ≤ width (s.image advance) at u
    change (p.1+(p.2+3^p.1) % 2)-(q.1+(q.2+3^q.1) % 2) ≤ width (s.image alt) at v
    omega
  have a : width s ≤ (width (s.image advance) + width (s.image alt))/2 := by
    apply Finset.sup_le
    intro p hp
    apply Finset.sup_le
    intro q hq
    have := (aux p q hp hq).1
    omega
  refine ⟨by omega,?_,?_⟩
  · exact Finset.sup_le fun p hp => Finset.sup_le fun q hq => (aux p q hp hq).2.1
  · exact Finset.sup_le fun p hp => Finset.sup_le fun q hq => (aux p q hp hq).2.2

def W (h l x : ℕ) := width (shapes h l x)
def E (t : ℝ) (h l : ℕ) := (∑ x ∈ range (2^h), phi t (W h l x)) / (2:ℝ)^h
def P (h l : ℕ) := (((range (2^h)).filter (fun x => 0 < W h l x)).card:ℝ) / (2:ℝ)^h
def J (h l : ℕ) := (((range (2^h)).filter (fun x => 1 < types h l x)).card:ℝ) / (2:ℝ)^h

lemma splitW {h l x : ℕ} (hw : 0 < W h l x) : 1 < types h l x := by
  rw [type_eq]
  by_contra! hc
  apply (not_le.mpr hw)
  unfold W width
  apply Finset.sup_le
  intro p hp
  apply Finset.sup_le
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have v := ((agrees_small h l x (by omega)).mpr hc).2
  change Q h (x+i) - Q h (x+j) ≤ 0
  rw [v i hi', v j hj', Nat.sub_self]

lemma stepE (t : ℝ) (ht : 0 ≤ t) (h l : ℕ) : E t h l ≤ E t (h+1) l + J h l := by
  have a (x : ℕ) : 2*phi t (W h l x) ≤ phi t (W (h+1) l x) +
      phi t (W (h+1) l (2^h+x)) + 2*((if 1 < types h l x then 1 else 0 : ℕ):ℝ) := by
    split
    · rw [Nat.cast_one,mul_one]
      unfold W
      rw [shapes_step,shapes_alt]
      obtain ⟨u,v,w⟩ := width_step (shapes h l x)
      apply phi_step
      · exact_mod_cast u
      · exact sub_le_iff_le_add.mpr (by exact_mod_cast v)
      · exact sub_le_iff_le_add.mpr (by exact_mod_cast w)
    · rename_i e
      have z : W h l x = 0 := Nat.eq_zero_of_not_pos (fun k => e (splitW k))
      have zz : phi t 0 = 0 := by simp [phi,max_eq_left ht]
      rw [z,Nat.cast_zero,zz,mul_zero,add_zero]
      exact add_nonneg (phi_nn ht (by positivity)) (phi_nn ht (by positivity))
  have b := sum_le_sum (s := range (2^h)) (fun x _ => a x)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib] at b
  unfold E J
  rw [pow_succ (2:ℕ),mul_two,sum_range_add,pow_succ,card_filter,Nat.cast_sum]
  field_simp
  linarith only [b]

lemma extremes (n : ℕ) : ∃ u v : ℕ, u < 2^n ∧ v < 2^n ∧ Q n u = n ∧ Q n v = 0 := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp,by simp [Q],by simp [Q]⟩
  | succ n ih =>
    obtain ⟨u,v,hu,hv,eu,evv⟩ := ih
    have lift (x k : ℕ) (hx : x < 2^n) (hk : k ≤ 1) :
        ∃ y < 2^(n+1), Q (n+1) y = Q n x + k := by
      rw [pow_succ]
      by_cases e : U n x % 2 = k
      · exact ⟨x,by omega,by rw [Q_step,e]⟩
      · refine ⟨x+2^n,by omega,?_⟩
        have d := label_shift n x 1
        simp only [mul_one] at d
        rw [Q_step,d.1,d.2]
        have ep : (3:ℕ)^Q n x % 2 = 1 := by exact_mod_cast three_rem (Q n x)
        omega
    obtain ⟨i,hi,ei⟩ := lift u 1 hu le_rfl
    obtain ⟨j,hj,ej⟩ := lift v 0 hv (by decide)
    exact ⟨i,j,hi,hj,by omega,by omega⟩

lemma initial (n l : ℕ) (hl : 2^n ≤ l) (x : ℕ) (hx : x < 2^n) : W n l x = n := by
  obtain ⟨u,v,hu,hv,eu,evv⟩ := extremes n
  have lift (y : ℕ) (hy : y < 2^n) : ∃ p ∈ shapes n l x, p.1 = Q n y := by
    by_cases h : x ≤ y
    · refine ⟨label n (x+(y-x)),mem_image_of_mem (fun i => label n (x+i)) (mem_range.mpr (show y-x < l by omega)),?_⟩
      rw [Nat.add_sub_of_le h]; rfl
    · let i := y+2^n-x
      refine ⟨label n (x+i),mem_image_of_mem (fun i => label n (x+i)) (mem_range.mpr (show i < l by unfold i; omega)),?_⟩
      rw [show x+i = y+2^n by unfold i; omega,label_high]
      rfl
  obtain ⟨p,hp,ep⟩ := lift u hu
  obtain ⟨q,hq,eq⟩ := lift v hv
  apply le_antisymm
  · unfold W width
    apply Finset.sup_le
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact Finset.sup_le fun z _ => (Nat.sub_le _ _).trans (Q_le _ _)
  · have := bound hp hq
    unfold W
    omega

lemma energy (a h l : ℕ) (ha : 0 < a) (hah : a ≤ h) (hl : 2^a ≤ l)
    (B : ℝ) (hb : 0 < B) (H : ∀ n : ℕ, J n l * Real.sqrt n ≤ B*a)
    (t : ℝ) (ht : (a:ℝ) ≤ t) :
    2*t*a - (a:ℝ)^2 ≤ E t h l + 3*B*a*Real.sqrt h := by
  induction h,hah using Nat.le_induction with
  | base =>
    have e : E t a l = phi t a := by
      unfold E
      rw [sum_congr rfl (show ∀ x ∈ range (2^a), phi t (W a l x) = phi t a from
        fun x hx => by rw [initial a l hl x (mem_range.mp hx)]),sum_const,card_range,nsmul_eq_mul]
      push_cast
      field_simp
    rw [e,phi,max_eq_left (sub_nonneg.mpr ht)]
    linarith only [show 0 ≤ 3*B*a*Real.sqrt a by positivity]
  | succ n hn ih =>
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
    have u : Real.sqrt (↑(n+1) : ℝ) ≤ 2*Real.sqrt n := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
      push_cast
      exact ⟨by positivity,by linarith⟩
    have v : Real.sqrt n ≤ Real.sqrt (↑(n+1) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have d : 1 ≤ 3*(Real.sqrt (↑(n+1) : ℝ)-Real.sqrt n)*Real.sqrt n := by
      have e := mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr u)
      have f := Real.sq_sqrt (show (0:ℝ) ≤ ↑(n+1) by positivity)
      have g := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
      have j : (↑(n+1) : ℝ) = n+1 := by simp
      linarith only [e,f,g,j]
    have j : J n l ≤ 3*B*a*(Real.sqrt (↑(n+1) : ℝ)-Real.sqrt n) := by
      apply le_of_mul_le_mul_right _ sn
      linarith only [H n,mul_le_mul_of_nonneg_left d (show 0 ≤ B*a by positivity)]
    linarith only [ih,j,stepE t ((Nat.cast_nonneg a).trans ht) n l]

lemma terminal (t : ℝ) (ht : 0 ≤ t) (h l : ℕ) :
    E t h l ≤ t^2 * P h l ∧ E t h l ≤ 2*t*(totalW h l / 2^h) := by
  constructor
  · unfold E P
    rw [← mul_div_assoc,card_filter,Nat.cast_sum,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    split
    · rw [Nat.cast_one,mul_one]
      exact sub_le_self _ (sq_nonneg _)
    · rename_i e
      rw [Nat.eq_zero_of_not_pos e,Nat.cast_zero,mul_zero,phi,sub_zero]
      rw [max_eq_left ht,sub_self]
  · unfold E totalW
    rw [← mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    change phi t (W h l x) ≤ 2*t*(W h l x)
    unfold phi
    rcases le_total 0 (t-(W h l x:ℝ)) with e|e
    · rw [max_eq_left e]
      linarith only [sq_nonneg (W h l x:ℝ)]
    · rw [max_eq_right e]
      nlinarith [mul_nonneg (show 0 ≤ t by assumption) (neg_nonneg.mpr e)]

lemma basic (a h l : ℕ) (ha : 0 < a) (hah : a ≤ h) (hl : 2^a ≤ l)
    (B : ℝ) (hb : 0 < B) (H : ∀ n : ℕ, J n l * Real.sqrt n ≤ B*a) :
    (a:ℝ) ≤ 2*(totalW h l / 2^h) ∧ (a:ℝ) ≤ (a+3*B*Real.sqrt h)*P h l := by
  let t : ℝ := a+3*B*Real.sqrt h
  have ht : (a:ℝ) ≤ t := le_add_of_nonneg_right (by positivity)
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have e := energy a h l ha hah hl B hb H t ht
  have f : t*a ≤ E t h l := by unfold t at e ⊢; linarith only [e]
  obtain ⟨u,v⟩ := terminal t tp.le h l
  constructor
  · apply le_of_mul_le_mul_left _ tp
    linarith only [f,v]
  · change (a:ℝ) ≤ t*P h l
    apply le_of_mul_le_mul_left _ tp
    linarith only [f,u]

lemma compareW (A B a b m p : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hm : a ≤ 2*m) (hu : m ≤ A*a) (hp : a ≤ (a+3*B*b)*p)
    (ho : p ≤ 1) (hj : p*b ≤ B*a) :
    let C := 10*A*B
    0 < p ∧ a ≤ C*m ∧ m ≤ C*a ∧ min 1 (a/b) ≤ C*p ∧ p ≤ C*min 1 (a/b) ∧
      a+b ≤ C*(m/p) ∧ m/p ≤ C*(a+b) := by
  intro C
  have ap : 0 < A := by linarith
  have bp : 0 < B := by linarith
  have pp : 0 < p := pos_of_mul_pos_right (ha.trans_le hp) (by positivity)
  have mp : 0 < m := by linarith
  have c1 : 10*B ≤ C := by unfold C; nlinarith
  have c2 : A ≤ C := by unfold C; nlinarith
  have l : a ≤ 3*B*(a+b)*p := by
    apply hp.trans
    apply mul_le_mul_of_nonneg_right _ pp.le
    nlinarith
  have r : (a+b)*p ≤ 2*B*a := by
    nlinarith [mul_le_mul_of_nonneg_left ho ha.le]
  have s : a ≤ (a+b)*min 1 (a/b) ∧ (a+b)*min 1 (a/b) ≤ 2*a := by
    by_cases h : b ≤ a
    · rw [min_eq_left ((one_le_div hb).mpr h), mul_one]
      constructor <;> linarith
    · rw [min_eq_right ((div_le_one hb).mpr (le_of_not_ge h)), ← mul_div_assoc]
      constructor
      · apply (le_div_iff₀ hb).mpr
        nlinarith [sq_nonneg a]
      · apply (div_le_iff₀ hb).mpr
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) ha.le]
  refine ⟨pp,hm.trans (mul_le_mul_of_nonneg_right (by linarith) mp.le),
    hu.trans (mul_le_mul_of_nonneg_right c2 ha.le),?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < a+b by positivity)
    have e := mul_le_mul_of_nonneg_right c1 (show 0 ≤ (a+b)*p by positivity)
    linarith only [e,l,s.2,ha]
  · apply le_of_mul_le_mul_left _ (show 0 < a+b by positivity)
    have e := mul_le_mul_of_nonneg_left s.1 (show 0 ≤ C by linarith)
    linarith only [e,r,mul_le_mul_of_nonneg_right c1 ha.le, mul_pos bp ha]
  · rw [← mul_div_assoc,le_div_iff₀ pp]
    linarith only [r,mul_le_mul_of_nonneg_left hm bp.le,mul_le_mul_of_nonneg_right c1 mp.le,mul_pos bp mp]
  · rw [div_le_iff₀ pp]
    unfold C
    linarith only [hu,mul_le_mul_of_nonneg_left l ap.le,mul_pos ap ha]

lemma main : ∃ C : ℝ, 0 < C ∧ ∀ h l : ℕ, 0 < h → 2 ≤ l →
    let a : ℝ := (min h (Nat.log 2 l) : ℕ)
    let b := Real.sqrt h
    let m := totalW h l / 2^h
    let p := P h l
    0 < p ∧ a ≤ C*m ∧ m ≤ C*a ∧ min 1 (a/b) ≤ C*p ∧ p ≤ C*min 1 (a/b) ∧
      a+b ≤ C*(m/p) ∧ m/p ≤ C*(a+b) := by
  obtain ⟨U0,up,H⟩ := upper
  obtain ⟨_,V,_,vp,G⟩ := MultiJoint.direct
  let A := 1+3*U0
  let B := 1+3*V
  have hA : 1 ≤ A := by unfold A; linarith
  have hB : 1 ≤ B := by unfold B; linarith
  have ap : 0 < A := by linarith
  have bp : 0 < B := by linarith
  refine ⟨10*A*B,by positivity,?_⟩
  intro h l hh hl
  let k := min h (Nat.log 2 l)
  have kp : 0 < k := by
    have g : 1 ≤ Nat.log 2 l := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : l ≠ 0)).2 (by simpa using hl)
    exact lt_min hh g
  have kl : 2^k ≤ l := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : l ≠ 0)).1 (min_le_right _ _)
  have kh : k ≤ h := min_le_left _ _
  have ka : (1:ℝ) ≤ k := by exact_mod_cast kp
  have bh : 0 < Real.sqrt h := by positivity
  have prob : P h l ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^h)).mpr
    rw [one_mul]
    exact_mod_cast (card_filter_le (range (2^h)) (fun x => 0 < W h l x)).trans_eq (card_range _)
  have pc : P h l ≤ J h l := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,splitW hx'⟩
  suffices e : (k:ℝ) ≤ 2*(totalW h l / 2^h) ∧ totalW h l / 2^h ≤ A*k ∧
      (k:ℝ) ≤ (k+3*B*Real.sqrt h)*P h l ∧ P h l*Real.sqrt h ≤ B*k by
    exact compareW A B k (Real.sqrt h) _ _ hA hB (by positivity) bh e.1 e.2.1 e.2.2.1 prob e.2.2.2
  ·
    by_cases eq : k = h
    · have w : ∀ x ∈ range (2^h), W h l x = h := fun x hx => initial h l (by rw [← eq]; exact kl) x (mem_range.mp hx)
      have m : totalW h l / 2^h = (h:ℝ) := by
        change (∑ x ∈ range (2^h), (W h l x:ℝ)) / 2^h = _
        rw [sum_congr rfl (show ∀ x ∈ range (2^h), (W h l x:ℝ) = h from fun x hx => by rw [w x hx]),sum_const,card_range,nsmul_eq_mul]
        push_cast
        field_simp
      have p : P h l = 1 := by
        unfold P
        rw [filter_eq_self.mpr (show ∀ x ∈ range (2^h), 0 < W h l x from fun x hx => by rw [w x hx]; exact hh),card_range]
        push_cast
        exact div_self (by positivity)
      have sh : Real.sqrt h ≤ h := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity,by nlinarith [show (1:ℝ) ≤ h by exact_mod_cast hh]⟩
      simp only [m,p,eq,one_mul,mul_one]
      refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [show 0 ≤ 3*B*Real.sqrt h by positivity]
    · have ke : k = Nat.log 2 l := by unfold k at eq ⊢; omega
      have log : 1 + Real.log l ≤ 3*(k:ℝ) := by
        have e : (l:ℝ) ≤ 2^(k+1) := by
          rw [ke]
          exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) l).le
        have u := Real.log_le_log (by positivity) e
        rw [Real.log_pow] at u
        push_cast at u
        nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      have j (n : ℕ) : J n l * Real.sqrt n ≤ B*k := by
        unfold J
        rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
        apply (G n l hl).1.trans
        unfold B
        linarith only [mul_le_mul_of_nonneg_left log (show 0 ≤ V*2^n by positivity),
          show (0:ℝ) ≤ k*2^n by positivity]
      have z := basic k h l kp kh kl B (by linarith) j
      refine ⟨z.1,?_,z.2,(mul_le_mul_of_nonneg_right pc bh.le).trans (j h)⟩
      rw [div_le_iff₀ (by positivity)]
      apply (H h l hl).trans
      unfold A
      linarith only [mul_le_mul_of_nonneg_left log (show 0 ≤ U0*2^h by positivity),
        show (0:ℝ) ≤ k*2^h by positivity]

lemma bridge (h x : ℕ) : T^[h] x = U h x := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply',ih,U_step]

lemma oddsQ (h x : ℕ) : ((range h).filter (fun i => T^[i] x % 2 = 1)).card = Q h x := by
  simp only [bridge]
  exact congrArg Prod.snd (swap h x)

lemma widthQ (h l x : ℕ) :
    (range l).sup (fun i => (range l).sup (fun j => Q h (x+i) - Q h (x+j))) = W h l x := by
  simp only [W,width,shapes,sup_image,Function.comp_def,label]

end WidthProof
open WidthProof

theorem Conjectures.Collatz.ImageRangeScales : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card;
    let R : ℕ → ℕ → ℕ → ℕ := fun h D x =>
      (Finset.range D).sup (fun i => (Finset.range D).sup (fun j => K h (x+i) - K h (x+j)));
    ∃ C : ℝ, 0 < C ∧ ∀ h D : ℕ, 0 < h → 2 ≤ D →
      let S := Finset.range (2^h);
      let a : ℝ := (min h (Nat.log 2 D) : ℕ);
      let b := Real.sqrt h;
      let m : ℝ := (∑ x ∈ S, (R h D x : ℝ)) / (S.card : ℝ);
      let p : ℝ := (((S.filter (fun x => 0 < R h D x)).card : ℝ) / (S.card : ℝ));
      0 < p ∧ a ≤ C*m ∧ m ≤ C*a ∧ min 1 (a/b) ≤ C*p ∧ p ≤ C*min 1 (a/b) ∧
      a+b ≤ C*(m/p) ∧ m/p ≤ C*(a+b))) := by
  classical
  intro T0 K R
  have e : R = W := by
    funext h l x
    change (range l).sup (fun i => (range l).sup (fun j => K h (x+i) - K h (x+j))) = _
    have k : K = Q := by
      funext n y
      exact oddsQ n y
    rw [k]
    exact widthQ h l x
  rw [e]
  simpa only [totalW,P,W,card_range,Nat.cast_pow,Nat.cast_ofNat] using WidthProof.main
