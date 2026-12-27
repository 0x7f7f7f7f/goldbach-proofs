import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup001Basic

section zReciprocity

/-! Inverting the order of the two polynomial moduli by Bézout reciprocity. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock

variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q c a x y b t : K[X]}

def unitChar (ψ : K → ℂ) (c a y : K[X]) : ℂ :=
  ∑ x ∈ V K c.natDegree, if c ∣ x*y-1 then E ψ c (a*x) else 0

lemma kl_unit (hψ : Good ψ) (c a l : K[X]) :
    Kl ψ c a l =
    ∑ y ∈ V K c.natDegree, unitChar ψ c a y * E ψ c (l*y) := by
  rw [Kl, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [unitChar, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : c ∣ x*y-1 <;> simp [h,hψ.E_add]

lemma kl_unit_zero (c a : K[X]) (ψ : K → ℂ) :
    Kl ψ c a 0 = ∑ y ∈ V K c.natDegree, unitChar ψ c a y := by
  simp only [Kl, unitChar, zero_mul, add_zero]
  rw [sum_comm]

lemma unit_zero (ψ : K → ℂ) (a : K[X]) (hn : ¬IsCoprime y c) :
    unitChar ψ c a y = 0 := by
  exact sum_eq_zero fun _ _ => ite_eq_right (fun h => hn (coprime_of_inv (by rwa [mul_comm])))

lemma unit_eval (ψ : K → ℂ) (a : K[X]) (hc : c ≠ 0) (he : c ∣ x*y-1) :
    unitChar ψ c a y = E ψ c (a*x) := by
  have hd : c ∣ x % c * y-1 := by
    convert dvd_add (dvd_mul_of_dvd_left (mod_dvd_sub x c) y) he using 1
    ring
  rw [unitChar, sum_eq_single_of_mem _ (mod_mem hc x), ite_eq_left hd]
  · exact E_congr ψ (by rw [← mul_sub]; exact dvd_mul_of_dvd_right (mod_dvd_sub x c) a)
  · intro z hz hn
    exact ite_eq_right (fun h => hn
      (det_unique hc (coprime_of_inv (by rwa [mul_comm])) hz (mod_mem hc x) h hd))

lemma unit_mod (ψ : K → ℂ) (c a y : K[X]) :
    unitChar ψ c a (y % c) = unitChar ψ c a y := by
  refine sum_congr rfl fun x _ => ?_
  have he : c ∣ x*(y % c)-1 ↔ c ∣ x*y-1 := by
    rw [← EuclideanDomain.mod_eq_zero, ← EuclideanDomain.mod_eq_zero,
      Polynomial.sub_mod, Polynomial.sub_mod (x*y), Polynomial.mul_mod x (y % c),
      Polynomial.mul_mod x y c]
    by_cases hc : c = 0
    · simp [hc]
    · rw [CuspFiber.lower hc (mod_mem hc y)]
  simp only [he]

lemma unit_recip (hψ : Good ψ) (hc : c.Monic) (hy : y.Monic) (a : K[X]) :
    unitChar ψ c a y = E ψ (c*y) a * unitChar ψ y (-a) c := by
  by_cases h : IsCoprime y c
  · obtain ⟨u,v,he⟩ := h
    have hu : c ∣ u*y-1 := ⟨-v,by linear_combination he⟩
    have hv : y ∣ v*c-1 := ⟨-u,by linear_combination he⟩
    rw [unit_eval ψ a hc.ne_zero hu, unit_eval ψ _ hy.ne_zero hv,
      ← CuspFiber.mult_char ψ hc hy.ne_zero (-a*v), ← hψ.E_add]
    rw [← CuspFiber.mult_char ψ hy hc.ne_zero (a*u), mul_comm y c]
    congr 1
    linear_combination a * he
  · rw [unit_zero ψ a h, unit_zero ψ _ (mt IsCoprime.symm h), mul_zero]

lemma unit_unscale (ψ : K → ℂ) (hc : c ≠ 0) (hu : IsUnit b) (a y : K[X]) :
    unitChar ψ c a y = unitChar ψ c (b*a) (b*y) := by
  by_cases h : IsCoprime (b*y) c
  · obtain ⟨u,v,he⟩ := h
    have hd : c ∣ u*(b*y)-1 := ⟨-v,by linear_combination he⟩
    have hd' : c ∣ (u*b)*y-1 := by rwa [mul_assoc]
    rw [unit_eval ψ a hc hd', unit_eval ψ _ hc hd]
    congr 1
    ring
  · have hn : ¬IsCoprime y c := fun hh =>
      h ((isCoprime_mul_unit_left_left hu _ _).mpr hh)
    rw [unit_zero ψ a hn, unit_zero ψ _ h]

lemma affine_residue_sum (hc : c ≠ 0) (hQ : IsCoprime c Q) (B : K[X]) (f : K[X] → ℂ) :
    (∑ u ∈ V K c.natDegree, f (Q*(B+u) % c)) = ∑ t ∈ V K c.natDegree, f t := by
  let g := fun u => Q*(B+u) % c
  have hi : Set.InjOn g ↑(V K c.natDegree) := by
    intro x hx y hy he
    apply (dvd_sub_iff hc hx hy).mp
    apply hQ.dvd_of_dvd_mul_left
    change Q*(B+x) % c = Q*(B+y) % c at he
    rw [← add_sub_add_left_eq_sub x y B, mul_sub, ← EuclideanDomain.mod_eq_zero,
      Polynomial.sub_mod, he, sub_self]
  have he : (V K c.natDegree).image g = V K c.natDegree := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hi).ge
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact mod_mem hc _
  exact (sum_image (f := f) hi).symm.trans (congrArg (fun s => ∑ t ∈ s, f t) he)

lemma complete_unit_sum (hc : c ≠ 0) (hQ : IsCoprime c Q) (ψ : K → ℂ) (a B : K[X]) :
    (∑ u ∈ V K c.natDegree, unitChar ψ c a (Q*(B+u))) = Kl ψ c a 0 := by
  rw [kl_unit_zero, ← affine_residue_sum hc hQ B (unitChar ψ c a)]
  simp_rw [unit_mod]

end DSWBlock

end

end zReciprocity

section zProjection

/-! Projection onto short Fourier windows by averaging translations of low degree. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q a m u : K[X]} {s i : ℕ}

lemma zero_mem (K : Type) [Field K] [Fintype K] (i : ℕ) : (0 : K[X]) ∈ V K i :=
  mem_iff.mpr (Or.inl rfl)

lemma V_add (ha : a ∈ V K i) (hu : u ∈ V K i) : a + u ∈ V K i :=
  CuspWindow.mem.mpr ((degreeLT K i).add_mem (CuspWindow.mem.mp ha) (CuspWindow.mem.mp hu))

lemma V_sub (ha : a ∈ V K i) (hu : u ∈ V K i) : a - u ∈ V K i :=
  CuspWindow.mem.mpr ((degreeLT K i).sub_mem (CuspWindow.mem.mp ha) (CuspWindow.mem.mp hu))

lemma V_neg (ha : a ∈ V K i) : -a ∈ V K i :=
  CuspWindow.mem.mpr ((degreeLT K i).neg_mem (CuspWindow.mem.mp ha))

def avg (s : ℕ) (F : K[X] → ℂ) (x : K[X]) :=
  (∑ u ∈ V K s, F (x-u)) / (Fintype.card K : ℂ)^s

def centered (Q : K[X]) (i : ℕ) (F : K[X] → ℂ) (x : K[X]) :=
  avg (Q.natDegree-i) F x - avg Q.natDegree F x

def short (Q : K[X]) (i : ℕ) (F : K[X] → ℂ) : Prop :=
  ∀ x ∈ V K Q.natDegree, ∀ u ∈ V K (Q.natDegree-i), F (x-u) = F x

lemma avg_short {F : K[X] → ℂ} (h : short Q i F) (ha : a ∈ V K Q.natDegree) :
    avg (Q.natDegree-i) F a = F a := by
  unfold avg
  rw [sum_congr rfl (h a ha), sum_const, CuspWindow.count, nsmul_eq_mul, Nat.cast_pow]
  have hq : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hq)

lemma avg_ft_inner (hψ : Good ψ) (F : K[X] → ℂ) (m : K[X])
    (hu : u ∈ V K Q.natDegree) :
    (∑ x ∈ V K Q.natDegree, F (x-u) * E ψ Q (m*x)) = ft ψ Q F m * E ψ Q (u*m) := by
  rw [ft, sum_mul]
  refine sum_nbij' (· - u) (· + u) (fun _ hx => V_sub hx hu) (fun _ hx => V_add hx hu)
    (fun _ _ => sub_add_cancel _ _) (fun _ _ => add_sub_cancel_right _ _) ?_
  intro x _
  rw [mul_assoc, ← hψ.E_add, mul_comm u m, ← mul_add, sub_add_cancel]

lemma V_orth (hψ : Good ψ) (hQ : Q ≠ 0) (hm : m ∈ V K Q.natDegree) (s : ℕ) :
    (∑ u ∈ V K s, E ψ Q (u*m)) =
      if m ∈ V K (Q.natDegree-s) then (Fintype.card K : ℂ)^s else 0 := by
  rcases mem_iff.mp hm with rfl|ht
  · simp [E, zero_char ψ hψ.add hψ.norm, zero_mem, CuspWindow.count]
  · rw [orth ψ hψ.add hψ.norm hψ.nontrivial Q m hQ ht s]
    simp only [mem_iff, Nat.lt_sub_iff_add_lt]

lemma ft_avg (hψ : Good ψ) (hQ : Q ≠ 0) (hs : s ≤ Q.natDegree)
    (F : K[X] → ℂ) (hm : m ∈ V K Q.natDegree) :
    ft ψ Q (avg s F) m = if m ∈ V K (Q.natDegree-s) then ft ψ Q F m else 0 := by
  unfold avg
  rw [ft]
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  have h (u) (hu : u ∈ V K s) := avg_ft_inner hψ F m (V_subset hs hu)
  rw [sum_congr rfl h, ← mul_sum, V_orth hψ hQ hm]
  have hq : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split
  · exact mul_div_cancel_right₀ _ (pow_ne_zero _ hq)
  · simp

lemma ft_centered (hψ : Good ψ) (hQ : Q ≠ 0) (hi : i ≤ Q.natDegree) (F : K[X] → ℂ)
    (hm : m ∈ V K Q.natDegree) :
    ft ψ Q (centered Q i F) m = cut ((V K i).erase 0) (ft ψ Q F) m := by
  have he : ft ψ Q (centered Q i F) m =
      ft ψ Q (avg (Q.natDegree-i) F) m - ft ψ Q (avg Q.natDegree F) m := by
    simp only [ft, centered, sub_mul, sum_sub_distrib]
  rw [he, ft_avg hψ hQ (Nat.sub_le _ _) F hm, ft_avg hψ hQ le_rfl F hm,
    Nat.sub_sub_self hi, Nat.sub_self]
  by_cases h : m = 0
  · subst m
    simp [zero_mem, cut]
  · simp [cut, mem_erase, h, mem_iff]

lemma centered_mass (hψ : Good ψ) (hQ : Q ≠ 0) (hi : i ≤ Q.natDegree) (F : K[X] → ℂ) :
    mass ((V K i).erase 0) (ft ψ Q F) =
      (Fintype.card K : ℝ)^Q.natDegree * mass (V K Q.natDegree) (centered Q i F) := by
  have hs : (V K i).erase 0 ⊆ V K Q.natDegree := (erase_subset _ _).trans (V_subset hi)
  rw [← parseval hψ hQ, ← mass_cut hs]
  exact sum_congr rfl fun x hx => by rw [ft_centered hψ hQ hi F hx]

end DSWBlock

end

end zProjection

section zStable

/-! The upper coefficients that determine each residue character remain fixed
while the complementary coefficients run over a complete polynomial window. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K]
variable {ψ : K → ℂ} {Q c b a y u l B : K[X]} {s k : ℕ}

lemma E_eq_monic (hψ : Good ψ) (hb : b.Monic) (hc : c.Monic)
    (hd : (c-b).natDegree + a.natDegree + 1 < b.natDegree+c.natDegree) :
    E ψ b a = E ψ c a := by
  have hm := hb.mul hc
  have hdeg : ((c-b)*a).natDegree < (b*c).natDegree-1 := by
    rw [natDegree_mul hb.ne_zero hc.ne_zero]
    exact natDegree_mul_le.trans_lt (by omega)
  have one : E ψ (b*c) ((c-b)*a) = 1 := by
    rw [E, (mod_eq_self_iff hm.ne_zero).mpr (degree_lt_degree (by omega)),
      coeff_eq_zero_of_natDegree_lt hdeg, zero_char ψ hψ.add hψ.norm]
  rw [← CuspFiber.mult_char ψ hc hb.ne_zero a, ← CuspFiber.mult_char ψ hb hc.ne_zero a,
    mul_comm c b, show c*a = (c-b)*a + b*a by ring, hψ.E_add, one, one_mul]

variable [Fintype K]

lemma monic_shift (hB : B.Monic) (hu : u ∈ V K B.natDegree) :
    (B+u).Monic ∧ (B+u).natDegree = B.natDegree := by
  have hd := mem_degreeLT.mp (CuspWindow.mem.mp hu)
  rw [← degree_eq_natDegree hB.ne_zero] at hd
  exact ⟨hB.add_of_left hd, natDegree_add_eq_left_of_degree_lt hd⟩

lemma reciprocal_stable (hψ : Good ψ) (hQ : Q.Monic) (hB : B.Monic)
    (hy : y.Monic) (hs : y.natDegree ≤ B.natDegree)
    (ha : a.natDegree+Q.natDegree < 2*(Q.natDegree+B.natDegree))
    (hu : u ∈ V K y.natDegree) :
    E ψ (Q*(B+u)*y) a = E ψ (Q*B*y) a := by
  obtain ⟨hm,he⟩ := monic_shift hB (V_subset hs hu)
  rcases mem_iff.mp hu with rfl|htu
  · rw [add_zero]
  symm
  apply E_eq_monic hψ ((hQ.mul hB).mul hy) ((hQ.mul hm).mul hy)
  rw [show Q*(B+u)*y-Q*B*y = Q*u*y by ring, natDegree_mul (hQ.mul hB).ne_zero hy.ne_zero,
    natDegree_mul (hQ.mul hm).ne_zero hy.ne_zero, natDegree_mul hQ.ne_zero hB.ne_zero,
    natDegree_mul hQ.ne_zero hm.ne_zero]
  have hd : (Q*u*y).natDegree ≤ Q.natDegree + u.natDegree + y.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  omega

lemma other_stable (hψ : Good ψ) (hQ : Q.Monic) (hB : B.Monic)
    (hl : l ∈ V K Q.natDegree) (hs : y.natDegree ≤ B.natDegree)
    (hu : u ∈ V K y.natDegree) :
    E ψ (Q*(B+u)) (l*y) = E ψ (Q*B) (l*y) := by
  obtain ⟨hm,he⟩ := monic_shift hB (V_subset hs hu)
  rcases mem_iff.mp hu with rfl|htu
  · rw [add_zero]
  rcases mem_iff.mp hl with rfl|htl
  · simp [E]
  symm
  apply E_eq_monic hψ (hQ.mul hB) (hQ.mul hm)
  rw [show Q*(B+u)-Q*B = Q*u by ring, natDegree_mul hQ.ne_zero hB.ne_zero,
    natDegree_mul hQ.ne_zero hm.ne_zero]
  have hg : (Q*u).natDegree ≤ Q.natDegree + u.natDegree := natDegree_mul_le
  have hd : (l*y).natDegree ≤ l.natDegree + y.natDegree := natDegree_mul_le
  omega

lemma M_split (F : K[X] → ℂ) (hs : s ≤ k) :
    (∑ B ∈ M K k, F B) =
      ∑ T ∈ M K (k-s), ∑ u ∈ V K s, F (X^s*T+u) := by
  rw [M, M, sum_image (add_right_injective _).injOn, sum_image (add_right_injective _).injOn]
  have h := CuspFiber.lifts (X^(k-s) : K[X]) (X^s)
    (monic_X_pow _).ne_zero (monic_X_pow _).ne_zero (fun z => F (X^k+z))
  rw [natDegree_mul (monic_X_pow _).ne_zero (monic_X_pow _).ne_zero, natDegree_X_pow,
    natDegree_X_pow, Nat.sub_add_cancel hs, sum_comm (s := V K s)] at h
  refine h.trans (sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_)
  have he : (X^k : K[X]) = X^s * X^(k-s) := by rw [← pow_add, Nat.add_sub_of_le hs]
  rw [he]
  congr 1
  ring

lemma M_lead {T : K[X]} (ht : T ∈ M K (k-s)) (hs : s ≤ k) :
    X^s*T ∈ M K k := by
  obtain ⟨hm,he⟩ := mem_M.mp ht
  exact mem_M.mpr ⟨(monic_X_pow _).mul hm,
    by rw [natDegree_mul (monic_X_pow _).ne_zero hm.ne_zero, natDegree_X_pow, he,
      Nat.add_sub_of_le hs]⟩

end DSWBlock

end

end zStable

section zCompletion

/-! Completion over the short modulus y. After reciprocity the low
coefficients give exactly one Ramanujan sum. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q B a y l : K[X]} {k : ℕ}

def twisted (ψ : K → ℂ) (c a l y : K[X]) :=
  unitChar ψ c a y * E ψ c (l*y)

def residueSum (ψ : K → ℂ) (Q : K[X]) (k : ℕ) (a l y : K[X]) :=
  ∑ B ∈ M K k, twisted ψ (Q*B) a l y

def weight (a y : K[X]) :=
  ∑ b ∈ divs a, if b ∣ y then (Fintype.card K : ℝ)^b.natDegree else 0

lemma weight_nonneg (a y : K[X]) : 0 ≤ weight a y := by
  exact sum_nonneg fun b _ => by split <;> positivity

omit [Fintype K] in
lemma normalize_monic (hy : y ≠ 0) : (C y.leadingCoeff⁻¹*y).Monic := by
  have h := leadingCoeff_ne_zero.mpr hy
  rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ h]

lemma complete_cell (hψ : Good ψ) (hQ : Q.Monic) (hB : B.Monic)
    (hl : l ∈ V K Q.natDegree) (hy : IsCoprime y Q)
    (hs : y.natDegree ≤ B.natDegree) (ha : a.natDegree+Q.natDegree < 2*(Q.natDegree+B.natDegree))
    {b : K} (hb : b ≠ 0) (hm : (C b*y).Monic) :
    (∑ u ∈ V K y.natDegree, twisted ψ (Q*(B+u)) a l y) =
    E ψ (Q*B*(C b*y)) (C b*a) * E ψ (Q*B) (l*y) * Kl ψ (C b*y) (-(C b*a)) 0 := by
  have hunit : IsUnit (C b) := isUnit_C.mpr hb.isUnit
  have hcop := (isCoprime_mul_unit_left_left hunit y Q).mpr hy
  have hdeg : (C b*y).natDegree = y.natDegree := natDegree_C_mul hb
  rw [← complete_unit_sum hm.ne_zero hcop ψ _ B, hdeg, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hu',_⟩ := monic_shift hB (V_subset hs hu)
  have hv := reciprocal_stable (a := C b*a) (u := u) hψ hQ hB hm (by rwa [hdeg])
    (by rwa [natDegree_C_mul hb]) (by rwa [hdeg])
  rw [twisted, unit_unscale ψ (hQ.mul hu').ne_zero hunit, unit_recip hψ (hQ.mul hu') hm,
    hv, other_stable hψ hQ hB hl hs hu]
  ring

lemma weight_ramanujan (hψ : Good ψ) (ha : a ≠ 0)
    {b : K} (hb : b ≠ 0) (hm : (C b*y).Monic) :
    ‖Kl ψ (C b*y) (-(C b*a)) 0‖ ≤ weight a y := by
  have hunit : IsUnit (C b) := isUnit_C.mpr hb.isUnit
  have hn := neg_ne_zero.mpr (mul_ne_zero hunit.ne_zero ha)
  have he : divs (-(C b*a)) = divs a := by
    ext t
    rw [divs_mem hn, divs_mem ha, dvd_neg, hunit.dvd_mul_left]
  apply (ramanujan_bound hψ hm hn).trans
  simp only [he, hunit.dvd_mul_left, weight, le_refl]

lemma cell_bound (hψ : Good ψ) (hQ : Q.Monic) (hB : B.Monic)
    (hl : l ∈ V K Q.natDegree) (hy : y ≠ 0)
    (hs : y.natDegree ≤ B.natDegree) (hn : a ≠ 0)
    (ha : a.natDegree+Q.natDegree < 2*(Q.natDegree+B.natDegree)) :
    ‖∑ u ∈ V K y.natDegree, twisted ψ (Q*(B+u)) a l y‖ ≤ weight a y := by
  by_cases hc : IsCoprime y Q
  · have hb := inv_ne_zero (leadingCoeff_ne_zero.mpr hy)
    rw [complete_cell hψ hQ hB hl hc hs ha hb (normalize_monic hy),
      norm_mul, norm_mul, hψ.E_norm, hψ.E_norm, one_mul, one_mul]
    exact weight_ramanujan hψ hn hb (normalize_monic hy)
  · have h (u : K[X]) : ¬IsCoprime y (Q*(B+u)) := fun he => hc he.of_mul_right_left
    simp only [twisted, unit_zero ψ a (h _), zero_mul, sum_const_zero, norm_zero]
    exact weight_nonneg _ _

lemma residue_bound (hψ : Good ψ) (hQ : Q.Monic) (hl : l ∈ V K Q.natDegree)
    (hy : y ≠ 0) (hs : y.natDegree ≤ k) (hn : a ≠ 0)
    (ha : a.natDegree+Q.natDegree < 2*(Q.natDegree+k)) :
    ‖residueSum ψ Q k a l y‖ ≤ (Fintype.card K : ℝ)^(k-y.natDegree) * weight a y := by
  rw [residueSum, M_split _ hs]
  apply (norm_sum_le _ _).trans
  rw [← Nat.cast_pow, ← card_M K, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun T hT => ?_
  obtain ⟨hm,he⟩ := mem_M.mp (M_lead hT hs)
  exact cell_bound hψ hQ hm hl hy (by rwa [he]) hn (by rwa [he])

end DSWBlock

end

end zCompletion

section zCell

/-! Primitive continued-fraction cells for constant determinant. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {k s t : ℕ}

lemma V_scale {v : K[X]} (hv : v ∈ V K k) (a : K) : C a * v ∈ V K k := by
  by_cases ha : a = 0
  · exact mem_iff.mpr (Or.inl (by simp [ha]))
  rcases mem_iff.mp hv with rfl|h
  · exact mem_iff.mpr (Or.inl (by simp))
  exact mem_iff.mpr (Or.inr (by rwa [natDegree_C_mul ha]))

lemma V_prod {A v : K[X]} (hA : A ∈ M K s) (hv : v ∈ V K t) :
    A * v ∈ V K (t+s) := by
  rcases mem_iff.mp hv with rfl|h
  · exact mem_iff.mpr (Or.inl (by simp))
  have := (mem_M.mp hA).2
  exact mem_iff.mpr (Or.inr (by have hdeg : (A*v).natDegree ≤ A.natDegree + v.natDegree := natDegree_mul_le; omega))

lemma M_sub {A v : K[X]} (hA : A ∈ M K t) (hv : v ∈ V K t) : A-v ∈ M K t := by
  rw [sub_eq_add_neg]
  obtain ⟨hA0, ht⟩ := mem_M.mp hA
  subst t
  exact mem_M.mpr (monic_shift hA0 (V_neg hv))

lemma M_prod {A B : K[X]} (hA : A ∈ M K s) (hB : B ∈ M K t) :
    A * B ∈ M K (t+s) := by
  obtain ⟨hA, hs⟩ := mem_M.mp hA
  obtain ⟨hB, ht⟩ := mem_M.mp hB
  exact mem_M.mpr ⟨hA.mul hB, by rw [natDegree_mul hA.ne_zero hB.ne_zero, hs, ht, add_comm]⟩

structure Cell (K : Type) [Field K] [Fintype K] (k : ℕ) where
  B : K[X]
  w : K[X]
  z : K[X]
  hB : B ∈ M K k
  hw : w ∈ V K k
  hz : z ∈ V K k
  hd : B ∣ z*w-1

lemma Cell.ext {x y : Cell K k} (hB : x.B=y.B) (hw : x.w=y.w) (hz : x.z=y.z) :
    x=y := by
  cases x
  cases y
  simp_all

namespace Cell
instance : Fintype (Cell K k) :=
  Fintype.ofInjective (fun x => ((⟨x.B,x.hB⟩ : ↥(M K k)),
    (⟨x.w,x.hw⟩ : ↥(V K k)),(⟨x.z,x.hz⟩ : ↥(V K k)))) (by
      intro x y e
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
      exact Cell.ext e.1 e.2.1 e.2.2)

variable (x : Cell K k)

def p : K[X] := (x.z*x.w-1)/x.B
lemma monic : x.B.Monic := (mem_M.mp x.hB).1
lemma deg : x.B.natDegree = k := (mem_M.mp x.hB).2
lemma det : x.B*x.p = x.z*x.w-1 := EuclideanDomain.mul_div_cancel' x.monic.ne_zero x.hd
lemma coprime : IsCoprime x.w x.B := ⟨x.z, -x.p, by linear_combination -x.det⟩

lemma w_ne (hk : 0 < k) : x.w ≠ 0 := by
  intro h
  have h1 : x.B ∣ 1 := by simpa [h] using x.hd
  have h2 := natDegree_le_of_dvd h1 one_ne_zero
  rw [x.deg, natDegree_one] at h2
  omega

lemma w_lt (hk : 0 < k) : x.w.natDegree < k := (mem_iff.mp x.hw).resolve_left (x.w_ne hk)

lemma short_p (hk : 0 < k) : x.p ∈ V K x.w.natDegree := by
  by_cases h : x.p = 0
  · exact mem_iff.mpr (.inl h)
  have h1 := natDegree_sub_le (x.z*x.w) 1
  rw [← x.det, natDegree_mul x.monic.ne_zero h, x.deg, natDegree_one, max_eq_left (Nat.zero_le _)] at h1
  have h2 : (x.z*x.w).natDegree ≤ x.z.natDegree + x.w.natDegree := natDegree_mul_le
  have h3 : x.z.natDegree < k := by
    rcases mem_iff.mp x.hz with h'|h'
    · simpa [h'] using hk
    · exact h'
  exact mem_iff.mpr (Or.inr (by omega))

def base (K : Type) [Field K] [Fintype K] : Cell K 0 :=
  ⟨1, 0, 0, mem_M.mpr ⟨monic_one,natDegree_one⟩,
    mem_iff.mpr (.inl rfl),mem_iff.mpr (.inl rfl),one_dvd _⟩

instance : Unique (Cell K 0) where
  default := base K
  uniq y := by
    apply Cell.ext
    · exact eq_one_of_monic_natDegree_zero y.monic y.deg
    · exact (mem_iff.mp y.hw).resolve_right (by omega)
    · exact (mem_iff.mp y.hz).resolve_right (by omega)

lemma deg_p : x.p.natDegree ≤ k := by
  by_cases hk : k = 0
  · subst k
    have hx : x = base K := Subsingleton.elim _ _
    rw [hx]
    simp [p, base]
  rcases mem_iff.mp (x.short_p (by omega)) with he | he
  · simp [he]
  exact he.le.trans (x.w_lt (by omega)).le

end Cell
end DSWBlock

end

end zCell
