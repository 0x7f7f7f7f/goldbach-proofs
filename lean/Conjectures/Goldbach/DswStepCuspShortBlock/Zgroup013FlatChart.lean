import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup010FlatBound
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup012CellSum
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup002Reciprocity
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup011Wave
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup001Basic

section zFlatChart

/-! Specialization to the polynomial residue ring in degree two. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K : Type} [Field K] [Fintype K] {Q : K[X]} {F : K[X] → ℂ}

lemma chart_regular (Q : K[X]) (F : K[X] → ℂ) : Regular (chart Q F) where
  scale := chart_hom Q F
  vanish := fun x _ hn => chart_other Q F x (fun hy => hn (regular_unit hy))

lemma chart_total [Fintype (AdjoinRoot Q)] (hQ : Q ≠ 0)
    (ht : (∑ t ∈ V K Q.natDegree, F t) = 0) : total (chart Q F) = 0 := by
  rw [total_def,Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : IsUnit y
  · obtain ⟨u,rfl⟩ := hy
    have he : (∑ x, chart Q F (x,u)) = ∑ x, chart Q F (x,1) := by
      symm
      exact Fintype.sum_equiv (Units.mulLeft u) _ _ fun x => by
        rw [← chart_hom Q F u x 1,mul_one]; rfl
    rw [he,residue_sum hQ]
    refine Eq.trans ?_ ht
    exact sum_congr rfl fun t hh => chart_at hQ F hh
  exact sum_eq_zero fun x _ => chart_other Q F x hy

lemma P_complete [Fintype (AdjoinRoot Q)] (hQ : Q ≠ 0) (G : Vec (AdjoinRoot Q)) :
    P (mk Q) Q.natDegree G = A G := by
  have hc : Fintype.card (AdjoinRoot Q) = Fintype.card K ^ Q.natDegree := by
    rw [← Fintype.card_congr (residueEquiv hQ),Fintype.card_coe,CuspWindow.count]
  rw [P_def,A_def,residue_sum hQ,hc,Nat.cast_pow]

lemma flat_quad [Fintype (AdjoinRoot Q)] (hQ : Q ≠ 0) (hr : Q.natDegree = 2) :
    Flat (mk Q) := by
  intro G
  rw [← hr,P_complete hQ]

omit [Fintype K] in
lemma nontriv_residue (hQ : Q.Monic) (hr : 0 < Q.natDegree) : Nontrivial (AdjoinRoot Q) :=
  ⟨mk Q 1,0,mk_ne_zero_of_natDegree_lt hQ one_ne_zero (by rw [natDegree_one]; exact hr)⟩

theorem walk_quad (hQ : Q.Monic) (hr : Q.natDegree = 2) (k : ℕ)
    (ht : (∑ t ∈ V K Q.natDegree, F t) = 0) :
    mass (V K Q.natDegree) (walk Q 1 k F) ≤
      ((Fintype.card K:ℝ)^k)^2 * (((k:ℝ)+1) * (3*cost K))^2 * mass (V K Q.natDegree) F := by
  let := fin hQ.ne_zero
  have := nontriv_residue hQ (by omega)
  apply walk_transfer hQ.ne_zero
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (U_flat_bound (mk Q) (flat_quad hQ.ne_zero hr) _ (chart_regular Q F)
      (chart_total hQ.ne_zero ht)) 2

end DSWBlock.Plane

end

end zFlatChart

section zOffBlock

/-! The original short block on the complement of square-scaling invariants.
The bound holds with no epsilon loss, even keeping the zero output row. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H : K[X]} {i j d : ℕ} {f : K[X] → ℂ}

lemma ft_scale (ψ : K → ℂ) (hj : j ≤ Q.natDegree) (f : K[X] → ℂ)
    (u : Kˣ) (t : K[X]) :
    ft ψ Q (cut (V K j) f) (kc u*t) =
      ∑ x ∈ V K j, f (kc u⁻¹*x) * E ψ Q (t*x) := by
  rw [ft,sum_cut (V_subset hj),← V_scale_sum u j (fun x => f (kc u⁻¹*x) * E ψ Q (t*x))]
  refine sum_congr rfl fun x _ => ?_
  rw [inv_kc_mul,mul_left_comm t, mul_assoc]

lemma ft_off (ψ : K → ℂ) (hj : j ≤ Q.natDegree) (h : off (V K j) f) :
    off (V K Q.natDegree) (ft ψ Q (cut (V K j) f)) := by
  intro t _
  simp_rw [ft_scale ψ hj f]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [← sum_mul]
  suffices he : (∑ u : Kˣ, f (kc (u*u)⁻¹*x)) = 0 by rw [he,zero_mul]
  apply Eq.trans _ (h x hx)
  refine Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun u => ?_
  rw [mul_inv]; rfl

lemma block_off_one (hψ : Good ψ) (hQ : Q.Monic)
    (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d) (hf : off (V K j) f) :
    mass (V K Q.natDegree) (block ψ Q 1 j d f) ≤
      Fintype.card K * ((Fintype.card K : ℝ)^d)^2 * mass (V K j) f := by
  let F := ft ψ Q (cut (V K j) f)
  have h := walk_off hQ.ne_zero (d-Q.natDegree) (ft_off ψ hj hf)
  rw [parseval hψ hQ.ne_zero, mass_cut (V_subset hj)] at h
  calc
    _ = mass (V K Q.natDegree) (ft ψ Q (walk Q 1 (d-Q.natDegree) F)) :=
      sum_congr rfl fun m hm => by rw [block_ft hψ hQ (coprime_one Q) hm hj hd]
    _ ≤ (Fintype.card K:ℝ)^Q.natDegree *
        (((Fintype.card K:ℝ)^(d-Q.natDegree))^2 * Fintype.card K *
          ((Fintype.card K:ℝ)^Q.natDegree * mass (V K j) f)) := by
      rw [parseval hψ hQ.ne_zero]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      have he : (Fintype.card K:ℝ)^d =
          (Fintype.card K:ℝ)^(d-Q.natDegree)*(Fintype.card K:ℝ)^Q.natDegree := by
        rw [← pow_add, Nat.sub_add_cancel hd]
      rw [he]
      ring

lemma block_const (ψ : K → ℂ) (Q : K[X]) (u : Kˣ) (j d : ℕ) (f : K[X] → ℂ) (m : K[X]) :
    block ψ Q (kc u) j d f m = block ψ Q 1 j d f (kc u*m) := by
  simp only [block,one_mul]

theorem block_off (hψ : Good ψ) (hQ : Q.Monic) (hu : IsUnit H)
    (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d)
    (hf : off (V K j) f) :
    mass (V K i) (block ψ Q H j d f) ≤
      Fintype.card K * ((Fintype.card K : ℝ)^d)^2 * mass (V K j) f := by
  obtain ⟨a,ha,rfl⟩ := isUnit_iff.mp hu
  obtain ⟨u,rfl⟩ := ha
  change mass (V K i) (block ψ Q (kc u) j d f) ≤ _
  apply le_trans _ (block_off_one hψ hQ hj hd hf)
  unfold mass
  simp_rw [block_const]
  rw [V_scale_sum u i (fun m => ‖block ψ Q 1 j d f m‖^2)]
  exact sum_le_sum_of_subset_of_nonneg (V_subset hi) (fun _ _ _ => sq_nonneg _)

end DSWBlock

end

end zOffBlock

section zDuality

/-! The centered incidence norm equals the short Fourier block norm after scaling. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H x y m u : K[X]} {i j d : ℕ}

lemma ft_eq {F G : K[X] → ℂ} (ψ : K → ℂ)
    (h : ∀ x ∈ V K Q.natDegree, F x = G x) (t : K[X]) :
    ft ψ Q F t = ft ψ Q G t :=
  sum_congr rfl fun x hx => by rw [h x hx]

lemma short_product (hψ : Good ψ) (hQ : Q ≠ 0) (hi : i ≤ Q.natDegree)
    (hu : u ∈ V K (Q.natDegree-i)) (hm : m ∈ V K i) : E ψ Q (u*m) = 1 := by
  have hz := zero_char ψ hψ.add hψ.norm
  rcases mem_iff.mp hu with rfl|hu
  · simp [E,hz]
  rcases mem_iff.mp hm with rfl|hm
  · simp [E,hz]
  have hd : (u*m).natDegree < Q.natDegree-1 :=
    natDegree_mul_le.trans_lt (by omega)
  rw [E, CuspFiber.lower hQ (mem_iff.mpr (Or.inr (by omega)) : u*m ∈ V K Q.natDegree),
    coeff_eq_zero_of_natDegree_lt hd, hz]

lemma ft_short (hψ : Good ψ) (hQ : Q ≠ 0) (hi : i ≤ Q.natDegree)
    (f : K[X] → ℂ) : short Q i (ft ψ Q (cut (V K i) f)) := by
  intro x _ u hu
  rw [ft, ft, sum_cut (V_subset hi), sum_cut (V_subset hi)]
  refine sum_congr rfl fun m hm => ?_
  have he : E ψ Q ((x-u)*m) * E ψ Q (u*m) = E ψ Q (x*m) := by
    rw [← hψ.E_add, ← add_mul, sub_add_cancel]
  rw [short_product hψ hQ hi hu hm, mul_one] at he
  rw [he]

lemma ft_zero (hψ : Good ψ) (Q : K[X]) (F : K[X] → ℂ) :
    ft ψ Q F 0 = ∑ x ∈ V K Q.natDegree, F x := by
  simp [ft,E,zero_char ψ hψ.add hψ.norm]

lemma ft_inv_sum (hψ : Good ψ) (hQ : Q ≠ 0) (F : K[X] → ℂ) (hx : x ∈ V K Q.natDegree) :
    (∑ m ∈ V K Q.natDegree, ft ψ Q F (-m) * E ψ Q (x*m)) =
      F x * (Fintype.card K : ℂ)^Q.natDegree := by
  simp only [ft, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ y ∈ V K Q.natDegree, if x = y then F y * (Fintype.card K : ℂ)^Q.natDegree
        else 0 := by
      refine sum_congr rfl fun y hy => ?_
      calc
        _ = F y * (∑ m ∈ V K Q.natDegree, E ψ Q (m*(x-y))) := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          rw [mul_assoc, ← hψ.E_add]
          congr 2
          ring
        _ = _ := by
          rw [CuspFiber.full ψ hψ.add hψ.norm hψ.nontrivial Q _ hQ, dvd_sub_iff hQ hx hy]
          split <;> simp
    _ = _ := by rw [sum_ite_eq, ite_eq_left hx]

lemma ft_mean (hψ : Good ψ) (hQ : Q ≠ 0)
    (f : K[X] → ℂ) (hf : f 0 = 0) :
    (∑ t ∈ V K Q.natDegree, ft ψ Q (cut (V K i) f) t) = 0 := by
  have h := ft_inv_sum hψ hQ (cut (V K i) f) (zero_mem K _)
  simp only [zero_mul, E, EuclideanDomain.zero_mod, coeff_zero, zero_char ψ hψ.add hψ.norm,
    mul_one, cut, ite_eq_left (zero_mem K i), hf] at h
  refine Eq.trans ?_ h
  exact sum_nbij' (fun x => -x) (fun x => -x)
    (fun _ ht => V_neg ht) (fun _ ht => V_neg ht) (fun _ _ => neg_neg _)
    (fun _ _ => neg_neg _) (fun x _ => by rw [neg_neg])

lemma short_support (hψ : Good ψ) (hQ : Q ≠ 0) (hi : i ≤ Q.natDegree)
    {F : K[X] → ℂ} (hF : short Q i F) (hm : m ∈ V K Q.natDegree) (hn : m ∉ V K i) :
    ft ψ Q F m = 0 := by
  rw [← ft_eq (Q := Q) ψ (fun _ hx => avg_short hF hx) m, ft_avg hψ hQ (Nat.sub_le _ _) F hm,
    Nat.sub_sub_self hi, ite_eq_right hn]

lemma short_inverse (hψ : Good ψ) (hQ : Q ≠ 0) (hi : i ≤ Q.natDegree)
    {F : K[X] → ℂ} (hF : short Q i F) :
    ∃ f : K[X] → ℂ, ∀ x ∈ V K Q.natDegree, ft ψ Q (cut (V K i) f) x = F x := by
  let f := fun m => ft ψ Q F (-m) / (Fintype.card K : ℂ)^Q.natDegree
  have he (m) (hm : m ∈ V K Q.natDegree) : cut (V K i) f m = f m := by
    by_cases h : m ∈ V K i
    · simp [cut,h]
    · have hn : -m ∉ V K i := fun ht => h (by simpa using V_neg ht)
      simp [cut,h,f,short_support hψ hQ hi hF (V_neg hm) hn]
  refine ⟨f, fun x hx => ?_⟩
  rw [ft_eq ψ he,ft]
  simp only [f, div_mul_eq_mul_div, ← sum_div]
  rw [ft_inv_sum hψ hQ F hx]
  have hq : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hq)

lemma walk_eq (Q H : K[X]) (k : ℕ) {F G : K[X] → ℂ}
    (h : ∀ x ∈ V K Q.natDegree, F x = G x) : walk Q H k F = walk Q H k G := by
  ext a
  unfold walk shell
  refine sum_congr rfl fun b _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ =>
    sum_congr rfl fun t ht => ?_
  rw [h t ht]

lemma input_mass (hψ : Good ψ) (hQ : Q ≠ 0) (hj : j ≤ Q.natDegree)
    {F f : K[X] → ℂ} (h : ∀ x ∈ V K Q.natDegree, ft ψ Q (cut (V K j) f) x = F x) :
    mass (V K Q.natDegree) F =
      (Fintype.card K : ℝ)^Q.natDegree * mass (V K j) f := by
  rw [← mass_cut (V_subset hj), ← parseval hψ hQ]
  exact sum_congr rfl fun x hx => by rw [h x hx]

lemma output_mass (hψ : Good ψ) (hQ : Q.Monic) (hH : IsCoprime Q H)
    (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d)
    {F f : K[X] → ℂ} (h : ∀ x ∈ V K Q.natDegree, ft ψ Q (cut (V K j) f) x = F x) :
    mass ((V K i).erase 0) (block ψ Q H j d f) =
      (Fintype.card K : ℝ)^Q.natDegree *
        mass (V K Q.natDegree) (centered Q i (walk Q H (d-Q.natDegree) F)) := by
  rw [← centered_mass hψ hQ.ne_zero hi]
  refine sum_congr rfl fun m hm => ?_
  rw [block_ft hψ hQ hH (V_subset hi (mem_erase.mp hm).2) hj hd, walk_eq Q H _ h]

end DSWBlock

end

end zDuality

section zZeroWeights

/-! The cost of the common factors at the level, on each row and in mean square. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock

variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {b m Q H : K[X]} {d i r : ℕ}

lemma q_ge_one (K : Type) [Field K] [Fintype K] : 1 ≤ (Fintype.card K : ℝ) := by
  exact_mod_cast (Fintype.one_lt_card (α := K)).le

lemma joint_mods (Q b : K[X]) (d : ℕ) :
    (mods Q d).filter (fun c => b ∣ c) = mods (joint b Q) d := by
  ext c
  rw [mem_filter, mem_mods, mem_mods, joint_dvd]
  tauto

lemma count_joint (hQ : Q.Monic) (hr : Q.natDegree = r) (hd : r ≤ d)
    (hH : IsCoprime Q H) (hb : b.Monic) (hb' : b ∣ H*m) :
    (∑ c ∈ mods Q d, if b ∣ c then (Fintype.card K : ℝ)^b.natDegree else 0) ≤
      (Fintype.card K : ℝ)^(d-r+(common m Q).natDegree) := by
  rw [← sum_filter, joint_mods]
  by_cases h : (joint b Q).natDegree ≤ d
  · have he := joint_degree hb.ne_zero hQ.ne_zero
    have hg := natDegree_le_of_dvd (common_level_dvd hH hb')
      (common_monic m hQ.ne_zero).ne_zero
    rw [sum_const, nsmul_eq_mul, card_mods (joint_monic hb.ne_zero hQ.ne_zero) rfl h,
      Nat.cast_pow, ← pow_add]
    exact pow_le_pow_right₀ (q_ge_one K) (by omega)
  · have he : mods (joint b Q) d = ∅ := by
      refine eq_empty_of_forall_notMem fun c hc => h ?_
      obtain ⟨⟨hm,he⟩,hdvd⟩ := mem_mods.mp hc
      exact he ▸ natDegree_le_of_dvd hdvd hm.ne_zero
    rw [he, sum_empty]
    positivity

lemma zero_row (hψ : Good ψ) (hQ : Q.Monic) (hr : Q.natDegree = r) (hd : r ≤ d)
    (hH : IsCoprime Q H) (hm : H*m ≠ 0) :
    ‖∑ c ∈ mods Q d, Kl ψ c (H*m) 0‖ ≤ ((divs (H*m)).card : ℝ) *
      (Fintype.card K : ℝ)^(d-r+(common m Q).natDegree) := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun c hc => ramanujan_bound hψ (mem_mods.mp hc).1.1 hm)).trans
  rw [sum_comm, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro b hb
  obtain ⟨hb₁,hb₂⟩ := (divs_mem hm).mp hb
  exact count_joint hQ hr hd hH hb₁ hb₂

lemma ne_zero_short {m : K[X]} (hm : m ∈ (V K i).erase 0) :
    m ≠ 0 ∧ m.natDegree < i := by
  obtain ⟨hn,h⟩ := mem_erase.mp hm
  exact ⟨hn, (mem_iff.mp h).resolve_left hn⟩

lemma count_short_multiples (hb : b ≠ 0) (i : ℕ) :
    (∑ m ∈ (V K i).erase 0, if b ∣ m then (Fintype.card K : ℝ)^(2*b.natDegree) else 0) ≤
      (Fintype.card K : ℝ)^(2*i) := by
  rw [← sum_filter]
  by_cases h : b.natDegree ≤ i
  · have hs : ((V K i).erase 0).filter (fun m => b ∣ m) ⊆
        (V K (i-b.natDegree)).image (b * ·) := by
      intro m hm
      obtain ⟨hm,hb'⟩ := mem_filter.mp hm
      obtain ⟨x,rfl⟩ := hb'
      obtain ⟨hn,hd⟩ := ne_zero_short hm
      have hx : x ≠ 0 := right_ne_zero_of_mul hn
      rw [natDegree_mul hb hx] at hd
      exact mem_image.mpr ⟨x, mem_iff.mpr (Or.inr (by omega)), rfl⟩
    have hcard := (card_le_card hs).trans card_image_le
    rw [CuspWindow.count] at hcard
    rw [sum_const, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard) (by positivity)).trans
    rw [Nat.cast_pow, ← pow_add]
    exact pow_le_pow_right₀ (q_ge_one K) (by omega)
  · have he : ((V K i).erase 0).filter (fun m => b ∣ m) = ∅ := by
      refine eq_empty_of_forall_notMem fun m hm => h ?_
      obtain ⟨hm,hb'⟩ := mem_filter.mp hm
      obtain ⟨hn,hd⟩ := ne_zero_short hm
      exact (natDegree_le_of_dvd hb' hn).trans hd.le
    rw [he, sum_empty]
    positivity

lemma common_mean (hQ : Q.Monic) (i : ℕ) :
    (∑ m ∈ (V K i).erase 0, (Fintype.card K : ℝ)^(2*(common m Q).natDegree)) ≤
      ((divs Q).card : ℝ) * (Fintype.card K : ℝ)^(2*i) := by
  calc
    _ ≤ ∑ m ∈ (V K i).erase 0, ∑ b ∈ divs Q,
        if b ∣ m then (Fintype.card K : ℝ)^(2*b.natDegree) else 0 := by
      refine sum_le_sum fun m _ => ?_
      rw [← sum_filter]
      have hmem : common m Q ∈ (divs Q).filter (fun b => b ∣ m) :=
        mem_filter.mpr ⟨(divs_mem hQ.ne_zero).mpr
          ⟨common_monic _ hQ.ne_zero, common_dvd_right _ _⟩, common_dvd_left _ _⟩
      exact single_le_sum (f := fun b : K[X] => (Fintype.card K : ℝ)^(2*b.natDegree))
        (fun _ _ => by positivity) hmem
    _ ≤ _ := by
      rw [sum_comm, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun b hb =>
        count_short_multiples ((divs_mem hQ.ne_zero).mp hb).1.ne_zero i

end DSWBlock

end

end zZeroWeights

section zZero

/-! An unconditional estimate at frequency zero, uniform in the modulus degree. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H : K[X]} {d i r : ℕ}

def zeroCol (ψ : K → ℂ) (Q H : K[X]) (d : ℕ) (m : K[X]) :=
  ∑ c ∈ mods Q d, Kl ψ c (H*m) 0

lemma zero_col_divs (hψ : Good ψ) (hQ : Q.Monic) (hr : Q.natDegree = r)
    (hH : IsCoprime Q H) (hn : H ≠ 0) (hd : r ≤ d)
    {U : ℝ} (hU : ∀ m ∈ (V K i).erase 0, ((divs (H*m)).card : ℝ) ≤ U) :
    mass ((V K i).erase 0) (zeroCol ψ Q H d) ≤
      U^2 * ((divs Q).card : ℝ) * (Fintype.card K : ℝ)^(2*(d-r)+2*i) := by
  let q := (Fintype.card K : ℝ)
  calc
    _ ≤ ∑ m ∈ (V K i).erase 0, (U^2 * q^(2*(d-r))) * q^(2*(common m Q).natDegree) := by
      refine sum_le_sum fun m hm => ?_
      have h := zero_row hψ hQ hr hd hH (mul_ne_zero hn (ne_zero_short hm).1)
      calc
        _ ≤ (U * q^(d-r+(common m Q).natDegree))^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h.trans
            (mul_le_mul_of_nonneg_right (hU m hm) (by positivity))) 2
        _ = _ := by rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
           Nat.mul_comm (d-r), Nat.mul_comm (common m Q).natDegree, mul_assoc]
    _ ≤ (U^2 * q^(2*(d-r))) * (((divs Q).card : ℝ) * q^(2*i)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (common_mean hQ i) (by unfold q; positivity)
    _ = _ := by
      unfold q
      rw [pow_add]
      ring

lemma power_budget {q A ε : ℝ} (hq : 1 ≤ q) (hA : 0 < A) (hε : 0 < ε)
    (hi : i ≤ r) (hd : r ≤ d) :
    (A * q^(ε / 3 * (2*d : ℝ)))^2 * (A * q^(ε / 3 * (d : ℝ))) * q^(2*(d-r)+2*i) ≤
      A^3 * q^(2*(1+ε)*(d : ℝ)) := by
  have hq' : 0 < q := zero_lt_one.trans_le hq
  rw [← Real.rpow_natCast q (2*(d-r)+2*i), mul_pow,
      ← Real.rpow_mul_natCast hq'.le]
  have he : (A^2 * q^(ε / 3 * (2*d : ℝ) * (2 : ℕ))) * (A * q^(ε / 3 * (d : ℝ))) *
      q^((2*(d-r)+2*i : ℕ) : ℝ) = A^3 *
        q^(ε / 3 * (2*d : ℝ) * (2 : ℕ) + ε / 3 * (d : ℝ) + ((2*(d-r)+2*i : ℕ) : ℝ)) := by
    rw [Real.rpow_add hq', Real.rpow_add hq']
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hq
  have hir : (i : ℝ) ≤ r := by exact_mod_cast hi
  push_cast [Nat.cast_sub hd]
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) d)]

lemma zero_col (hψ : Good ψ) (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (r i d : ℕ),
      Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
      i ≤ r → r ≤ d → i+H.natDegree ≤ 2*d →
      mass ((V K i).erase 0) (zeroCol ψ Q H d) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) := by
  obtain ⟨A, hA, hB⟩ := budget ho (show 0 < ε / 3 by positivity)
  refine ⟨A^3, by positivity, ?_⟩
  intro Q H r i d hQ hr hn hH hi hd ht
  have hu : ∀ m ∈ (V K i).erase 0, ((divs (H*m)).card : ℝ) ≤
      A * (Fintype.card K : ℝ)^(ε / 3 * (2*d : ℝ)) := by
    intro m hm
    obtain ⟨hne,hdeg⟩ := ne_zero_short hm
    apply (hB _ (mul_ne_zero hn hne)).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply Real.rpow_le_rpow_of_exponent_le (q_ge_one K)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [natDegree_mul hn hne]
    exact_mod_cast (show H.natDegree + m.natDegree ≤ 2*d by omega)
  apply (zero_col_divs hψ hQ hr hH hn hd hu).trans
  apply le_trans _ (power_budget (q_ge_one K) hA hε hi hd)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (hB _ hQ.ne_zero).trans
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply Real.rpow_le_rpow_of_exponent_le (q_ge_one K)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (show Q.natDegree ≤ d by omega)

lemma v_zero (K : Type) [Field K] [Fintype K] : V K 0 = {0} := by
  ext x
  simp [mem_iff]

lemma zero_block (hψ : Good ψ) (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (r i d : ℕ),
      Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
      i ≤ r → r ≤ d → i+H.natDegree ≤ 2*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H 0 d f) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K 0) f := by
  obtain ⟨A,hA,h⟩ := zero_col hψ ho hε
  refine ⟨A,hA,?_⟩
  intro Q H r i d hQ hr hn hH hi hd ht f
  have he := mul_le_mul_of_nonneg_right (h Q H r i d hQ hr hn hH hi hd ht)
    (sq_nonneg ‖f 0‖)
  simp only [block, v_zero, mass, sum_singleton, norm_mul, mul_pow, ← mul_sum]
  rw [mul_comm (‖f 0‖^2)]
  exact he

end DSWBlock

end

end zZero

section zBalance

/-! Combining the zero column with an estimate on the other columns. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock

variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H : K[X]} {i j d r : ℕ}

def eraseZero (f : K[X] → ℂ) (x : K[X]) := if x = 0 then 0 else f x

lemma block_split (ψ : K → ℂ) (Q H : K[X]) (j d : ℕ) (f : K[X] → ℂ) (m : K[X]) :
    block ψ Q H j d f m =
      block ψ Q H j d (eraseZero f) m + f 0 * zeroCol ψ Q H d m := by
  unfold block
  rw [← sum_erase_add (V K j) _ (zero_mem K j),
    ← sum_erase_add (V K j) (fun l => eraseZero f l * _) (zero_mem K j)]
  simp only [eraseZero, ite_true, zero_mul, add_zero, zeroCol]
  congr 1
  exact sum_congr rfl fun l hl => by rw [ite_eq_right (mem_erase.mp hl).1]

lemma sq_add (a b : ℂ) : ‖a+b‖^2 ≤ 2*(‖a‖^2 + ‖b‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

omit [Fintype K] in
lemma mass_le_eraseZero (s : Finset K[X]) (f : K[X] → ℂ) :
    mass s (eraseZero f) ≤ mass s f := by
  refine sum_le_sum fun x _ => ?_
  by_cases h : x = 0
  · simp [eraseZero, h]
  · simp [eraseZero,h]

lemma block_split_mass (ψ : K → ℂ) (Q H : K[X]) (i j d : ℕ) (f : K[X] → ℂ) :
    mass ((V K i).erase 0) (block ψ Q H j d f) ≤
    2*(mass ((V K i).erase 0) (block ψ Q H j d (eraseZero f)) +
      ‖f 0‖^2 * mass ((V K i).erase 0) (zeroCol ψ Q H d)) := by
  simp only [mass,mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [block_split ψ Q H j d f, ← mul_pow, ← norm_mul]
  exact sq_add _ _

lemma combine_zero {A B R : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hz : mass ((V K i).erase 0) (zeroCol ψ Q H d) ≤ B*R)
    (hu : ∀ g : K[X] → ℂ, g 0 = 0 →
      mass ((V K i).erase 0) (block ψ Q H j d g) ≤ A*R*mass (V K j) g) (f : K[X] → ℂ) :
    mass ((V K i).erase 0) (block ψ Q H j d f) ≤
      2*(A+B)*R*mass (V K j) f := by
  have h0 : ‖f 0‖^2 ≤ mass (V K j) f :=
    single_le_sum (f := fun x => ‖f x‖^2) (fun _ _ => sq_nonneg _) (zero_mem K j)
  apply (block_split_mass ψ Q H i j d f).trans
  rw [show 2*(A+B)*R*mass (V K j) f =
    2 * (A*R*mass (V K j) f + mass (V K j) f * (B*R)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add ((hu _ (by simp [eraseZero])).trans
    (mul_le_mul_of_nonneg_left (mass_le_eraseZero _ _) (mul_nonneg ha hr))) ?_
  exact mul_le_mul h0 hz (mass_nonneg _ _) (mass_nonneg _ _)

lemma scale_factor (K : Type) [Field K] [Fintype K] (A ε U : ℝ) (hd : r ≤ d) :
    (Fintype.card K : ℝ)^r * (A*(Fintype.card K : ℝ)^(2*((↑(d-r) : ℝ)+ε*d)) *
      ((Fintype.card K : ℝ)^r * U)) = A*(Fintype.card K : ℝ)^(2*(1+ε)*d) * U := by
  have hq : 0 < (Fintype.card K : ℝ) := zero_lt_one.trans_le (q_ge_one K)
  rw [show 2*(1+ε)*(d : ℝ) = ↑r + (2*((↑(d-r) : ℝ)+ε*d)) + ↑r by
    rw [Nat.cast_sub hd]; ring, Real.rpow_add hq, Real.rpow_add hq, Real.rpow_natCast]
  ring

lemma bound_iff (hψ : Good ψ) (hQ : Q.Monic) (hH : IsCoprime Q H)
    (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d)
    {F f : K[X] → ℂ} (h : ∀ x ∈ V K Q.natDegree, ft ψ Q (cut (V K j) f) x = F x)
    (A ε : ℝ) :
    mass ((V K i).erase 0) (block ψ Q H j d f) ≤
      A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f ↔
    mass (V K Q.natDegree) (centered Q i (walk Q H (d-Q.natDegree) F)) ≤
      A*(Fintype.card K : ℝ)^(2*((↑(d-Q.natDegree) : ℝ)+ε*d)) * mass (V K Q.natDegree) F := by
  rw [output_mass hψ hQ hH hi hj hd h, input_mass hψ hQ.ne_zero hj h,
    ← scale_factor K A ε _ hd, mul_le_mul_iff_right₀]
  exact pow_pos (zero_lt_one.trans_le (q_ge_one K)) _

end DSWBlock

end

end zBalance

section zUnitTransfer

/-! Passing a bound for a determinant-one residue walk to all unit twists. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H : K[X]} {i j d : ℕ} {f : K[X] → ℂ}

lemma unit_full_eq (ψ : K → ℂ) (Q : K[X]) (hu : IsUnit H) (j d : ℕ) (f : K[X] → ℂ) :
    mass (V K Q.natDegree) (block ψ Q H j d f) =
      mass (V K Q.natDegree) (block ψ Q 1 j d f) := by
  obtain ⟨a,ha,rfl⟩ := isUnit_iff.mp hu
  obtain ⟨u,rfl⟩ := ha
  change mass _ (block ψ Q (kc u) _ _ _) = _
  simp only [mass,block_const]
  exact V_scale_sum u Q.natDegree (fun x => ‖block ψ Q 1 j d f x‖^2)

lemma full_mass (hψ : Good ψ) (hQ : Q.Monic) (hu : IsUnit H)
    (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d) (f : K[X] → ℂ) :
    mass (V K Q.natDegree) (block ψ Q H j d f) = (Fintype.card K:ℝ)^Q.natDegree *
    mass (V K Q.natDegree) (walk Q 1 (d-Q.natDegree) (ft ψ Q (cut (V K j) f))) := by
  rw [unit_full_eq _ _ hu,← parseval hψ hQ.ne_zero]
  exact sum_congr rfl fun m hm => by rw [block_ft hψ hQ (coprime_one Q) hm hj hd]

lemma transfer_unit (hψ : Good ψ) (hQ : Q.Monic) (hu : IsUnit H)
    (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d) (hf : f 0 = 0)
    {A ε : ℝ}
    (hh : ∀ F : K[X] → ℂ, (∑ t ∈ V K Q.natDegree, F t) = 0 →
      mass (V K Q.natDegree) (walk Q 1 (d-Q.natDegree) F) ≤
      A*(Fintype.card K:ℝ)^(2*((↑(d-Q.natDegree):ℝ)+ε*d)) * mass (V K Q.natDegree) F) :
    mass ((V K i).erase 0) (block ψ Q H j d f) ≤
      A*(Fintype.card K:ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  have h := hh _ (ft_mean (i := j) hψ hQ.ne_zero f hf)
  rw [parseval hψ hQ.ne_zero,mass_cut (V_subset hj)] at h
  apply le_trans (b := mass (V K Q.natDegree) (block ψ Q H j d f))
  · exact sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans (V_subset hi))
      (fun _ _ _ => sq_nonneg _)
  rw [full_mass hψ hQ hu hj hd,← scale_factor K A ε _ hd]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end DSWBlock

end

end zUnitTransfer

section zShortResidues

/-! Divisor averaging after completion, and a decomposition of every matrix entry. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q a b l c : K[X]} {k i r d : ℕ}

lemma weighted_count {S : Finset K[X]} (hS : S ⊆ (V K i).erase 0) (hb : b ≠ 0) :
    (∑ y ∈ S, if b ∣ y then (Fintype.card K : ℝ)^b.natDegree else 0) ≤
      (Fintype.card K : ℝ)^i := by
  rw [← sum_filter]
  by_cases he : (S.filter (fun y => b ∣ y)).Nonempty
  · obtain ⟨w,hw⟩ := he
    obtain ⟨hw,hd⟩ := mem_filter.mp hw
    obtain ⟨hn,ht⟩ := ne_zero_short (hS hw)
    have hbi := (natDegree_le_of_dvd hd hn).trans ht.le
    have hs : S.filter (fun y => b ∣ y) ⊆ (V K (i-b.natDegree)).image (b * ·) := by
      intro y hy
      obtain ⟨hy,x,rfl⟩ := mem_filter.mp hy
      obtain ⟨h₁,h₂⟩ := ne_zero_short (hS hy)
      rw [natDegree_mul hb (right_ne_zero_of_mul h₁)] at h₂
      exact mem_image.mpr ⟨x, mem_iff.mpr (Or.inr (by omega)), rfl⟩
    have hcard := (card_le_card hs).trans card_image_le
    rw [CuspWindow.count] at hcard
    rw [sum_const, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard) (by positivity)).trans
    rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hbi]
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
    positivity

lemma weight_mean {S : Finset K[X]} (hS : S ⊆ (V K i).erase 0) (hn : a ≠ 0) :
    ∑ y ∈ S, weight a y ≤ ((divs a).card : ℝ) * (Fintype.card K : ℝ)^i := by
  unfold weight
  rw [sum_comm, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun b hb =>
    weighted_count hS ((divs_mem hn).mp hb).1.ne_zero

lemma complete_range_bound (hψ : Good ψ) (hQ : Q.Monic) (hl : l ∈ V K Q.natDegree)
    (hn : a ≠ 0) (ha : a.natDegree+Q.natDegree < 2*(Q.natDegree+k)) :
    ‖∑ y ∈ (V K (k+1)).erase 0, residueSum ψ Q k a l y‖ ≤
      (↑(k+1) : ℝ) * ((divs a).card : ℝ) * (Fintype.card K : ℝ)^(k+1) := by
  let S := (V K (k+1)).erase 0
  have hm : ∀ y ∈ S, y.natDegree ∈ range (k+1) :=
    fun _ hy => mem_range.mpr (ne_zero_short hy).2
  apply (norm_sum_le _ _).trans
  rw [← sum_fiberwise_of_maps_to (g := fun y => y.natDegree) hm, mul_assoc,
    ← nsmul_eq_mul]
  conv_rhs => rw [← card_range (k+1)]
  refine sum_le_card_nsmul _ _ _ fun s hs => ?_
  have hsk : s ≤ k := Nat.le_of_lt_succ (mem_range.mp hs)
  let T := S.filter (fun y => y.natDegree = s)
  have ht : T ⊆ (V K (s+1)).erase 0 := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨(ne_zero_short hy).1, mem_iff.mpr (Or.inr (by omega))⟩
  calc
    _ ≤ ∑ y ∈ T, (Fintype.card K : ℝ)^(k-s) * weight a y := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      have h := residue_bound hψ hQ hl (ne_zero_short hy).1 (by omega) hn ha
      rwa [he] at h
    _ ≤ (Fintype.card K : ℝ)^(k-s) * (((divs a).card : ℝ) * (Fintype.card K : ℝ)^(s+1)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weight_mean ht hn) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← pow_add, show k-s+(s+1) = k+1 by omega, card_range]

lemma twisted_at_zero (hc : 0 < c.natDegree) (ψ : K → ℂ) (a l : K[X]) :
    twisted ψ c a l 0 = 0 := by
  have h (x : K[X]) : ¬ c ∣ x*0-1 := by
    simp only [mul_zero, zero_sub, dvd_neg]
    intro hd
    have ht := natDegree_le_of_dvd hd one_ne_zero
    rw [natDegree_one] at ht
    omega
  simp only [twisted, unitChar, ite_eq_right (h _), sum_const_zero, zero_mul]

lemma entry_residues (hψ : Good ψ) (hQ : Q.Monic) (hr : Q.natDegree = r)
    (hd : r ≤ d) (hd₀ : 0 < d) (a l : K[X]) :
    (∑ c ∈ mods Q d, Kl ψ c a l) =
      ∑ y ∈ (V K d).erase 0, residueSum ψ Q (d-r) a l y := by
  rw [mods_eq hQ hr hd, sum_image (mul_right_injective₀ hQ.ne_zero).injOn]
  unfold residueSum
  rw [sum_comm (s := (V K d).erase 0)]
  refine sum_congr rfl fun B hB => ?_
  obtain ⟨hm,he⟩ := mem_M.mp hB
  have ht : (Q*B).natDegree = d := by rw [natDegree_mul hQ.ne_zero hm.ne_zero, hr,he]; omega
  rw [kl_unit hψ, ht]
  change (∑ y ∈ V K d, twisted ψ (Q*B) a l y) = _
  rw [← sum_erase_add _ _ (zero_mem K d), twisted_at_zero (by rwa [ht]) ψ a l, add_zero]

end DSWBlock

end

end zShortResidues

section zMatrix

/-! Passing from the completed residue sums to a uniform operator estimate. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {a : K[X]} {k d i j r : ℕ}

lemma degree_loss (K : Type) [Field K] [Fintype K] (k : ℕ) :
    k+1 ≤ (divs (X^k : K[X])).card := by
  have hi : Function.Injective (fun t : ℕ => (X^t : K[X])) := by
    intro x y h
    simpa using congrArg Polynomial.natDegree h
  have h : (range (k+1)).image (fun t => (X^t : K[X])) ⊆ divs (X^k : K[X]) := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact (divs_mem (monic_X_pow _).ne_zero).mpr
      ⟨monic_X_pow _, pow_dvd_pow _ (Nat.le_of_lt_succ (mem_range.mp ht))⟩
  simpa only [card_image_of_injective _ hi, card_range] using card_le_card h

lemma complete_loss (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (d k : ℕ) (a : K[X]), k ≤ d → a ≠ 0 → a.natDegree ≤ 2*d →
      (↑(k+1) : ℝ) * ((divs a).card : ℝ) * (Fintype.card K : ℝ)^(k+1) ≤
      A * (Fintype.card K : ℝ)^((k : ℝ)+ε*d) := by
  obtain ⟨B,hB,hb⟩ := budget ho (show 0 < ε/3 by positivity)
  have hq := zero_lt_one.trans_le (q_ge_one K)
  refine ⟨B^2 * Fintype.card K, by positivity, ?_⟩
  intro d k a hk hn ha
  have hu := (Nat.cast_le (α := ℝ) |>.mpr (degree_loss K k)).trans
    (hb _ (monic_X_pow _).ne_zero)
  rw [natDegree_X_pow] at hu
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hu (hb a hn) (by positivity) (by positivity))
    (by positivity)).trans
  let q := (Fintype.card K : ℝ)
  calc
    _ = B^2 * q * q^((k : ℝ) + (ε/3 * k + ε/3 * a.natDegree)) := by
      unfold q
      rw [Real.rpow_add hq, Real.rpow_add hq, Real.rpow_natCast, pow_succ]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by unfold q; positivity)
      apply Real.rpow_le_rpow_of_exponent_le (q_ge_one K)
      have hdk : (k : ℝ) + a.natDegree ≤ 3*d := by exact_mod_cast
        (show k + a.natDegree ≤ 3*d by omega)
      nlinarith

omit [Fintype K] in
lemma matrix_bound (s t : Finset K[X]) (g : K[X] → K[X] → ℂ) (A : ℝ)
    (ha : ∀ m ∈ s, ∀ l ∈ t, ‖g m l‖ ≤ A) (f : K[X] → ℂ) :
    mass s (fun m => ∑ l ∈ t, f l * g m l) ≤
      (s.card : ℝ) * ((t.card : ℝ) * (A^2 * mass t f)) := by
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun m hm => ?_
  apply (cs_sum_sq t (fun l => f l * g m l)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mass, mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (ha m hm l hl) 2) (sq_nonneg _)

lemma window_bound (g : K[X] → K[X] → ℂ) (A ε : ℝ) (hi : i ≤ r) (hj : j ≤ r)
    (hd : r ≤ d) (ha : ∀ m ∈ (V K i).erase 0, ∀ l ∈ V K j,
      ‖g m l‖ ≤ A * (Fintype.card K : ℝ)^((↑(d-r) : ℝ)+ε*d)) (f : K[X] → ℂ) :
    mass ((V K i).erase 0) (fun m => ∑ l ∈ V K j, f l * g m l) ≤
      A^2 * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  have hc := card_le_card (erase_subset (0 : K[X]) (V K i))
  have hm := mass_nonneg (V K j) f
  have hq := zero_lt_one.trans_le (q_ge_one K)
  apply (matrix_bound _ _ g _ ha f).trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) (by positivity)).trans
  rw [CuspWindow.count, CuspWindow.count, Nat.cast_pow, Nat.cast_pow]
  let q := (Fintype.card K : ℝ)
  calc
    _ = A^2 * q^((i : ℝ)+j + 2*((↑(d-r) : ℝ)+ε*d)) * mass (V K j) f := by
      unfold q
      conv_rhs => rw [Real.rpow_add hq, Real.rpow_add hq, Real.rpow_natCast, Real.rpow_natCast,
                        two_mul, Real.rpow_add hq]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hm
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.rpow_le_rpow_of_exponent_le (q_ge_one K)
      have hir : (i : ℝ) ≤ r := by exact_mod_cast hi
      have hjr : (j : ℝ) ≤ r := by exact_mod_cast hj
      rw [Nat.cast_sub hd]
      linarith

end DSWBlock

end

end zMatrix

section zQuadratic

/-! All inputs at every quadratic level with constant nonzero twist. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H : K[X]} {i j k d : ℕ}

lemma polynomial_loss (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε)
    {C₀ : ℝ} (hc : 0 < C₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ d k : ℕ, k ≤ d →
      ((Fintype.card K:ℝ)^k)^2 * (((k:ℝ)+1)*C₀)^2 ≤
      B * (Fintype.card K:ℝ)^(2*((k:ℝ)+ε*d)) := by
  obtain ⟨A,hA,ha⟩ := budget ho hε
  have hq := zero_lt_one.trans_le (q_ge_one K)
  refine ⟨(A*C₀)^2,by positivity,?_⟩
  intro d k hk
  have h := (Nat.cast_le (α := ℝ) |>.mpr (degree_loss K k)).trans
    (ha _ (monic_X_pow _).ne_zero)
  rw [natDegree_X_pow,Nat.cast_add,Nat.cast_one] at h
  have he := Real.rpow_mul_natCast hq.le (↑k+ε*d) 2
  norm_num at he
  rw [← mul_pow,mul_comm (2:ℝ),he,← mul_pow,
    Real.rpow_add hq, Real.rpow_natCast]
  apply pow_le_pow_left₀ (by positivity)
  have h1 := h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (q_ge_one K) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hε.le)) hA.le)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hc.le) (by positivity :
    0 ≤ (Fintype.card K:ℝ)^k)).trans_eq (by ring)

theorem quadratic_unit (hψ : Good ψ) (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → Q.natDegree = 2 →
      IsUnit H → i ≤ 2 → j ≤ 2 → 2 ≤ d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K:ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  have hC := Plane.cost_one K
  obtain ⟨A,hA,ha⟩ := polynomial_loss ho hε (C₀ := 3 * Plane.cost K) (by linarith)
  obtain ⟨B,hB,hb⟩ := zero_col hψ ho hε
  refine ⟨2*(A+B),by positivity,?_⟩
  intro Q H i j d hQ hr hu hi hj hd f
  have ht : H.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  have hz := hb Q H _ i d hQ hr hu.ne_zero (Plane.regular_unit hu) hi hd (by omega)
  refine combine_zero hA.le (by positivity) hz ?_ f
  intro g hg
  apply transfer_unit hψ hQ hu (by omega) (by omega) (by omega) hg
  intro F hF
  exact (Plane.walk_quad hQ hr _ hF).trans
    (mul_le_mul_of_nonneg_right (ha _ _ (Nat.sub_le d Q.natDegree)) (mass_nonneg _ _))

end DSWBlock

end

end zQuadratic

section zWeightedWindow

/-! Affine residue and Kloosterman estimates with a varying twist. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {k i j d : ℕ}
variable {ψ : K → ℂ} {F f : K[X] → ℂ}

namespace Plane

lemma walk_weight [Fintype (AdjoinRoot Q)] (hQ : Q ≠ 0) (hH : IsCoprime Q H) {B : ℝ}
    (h : ∀ t ≤ k, ‖U (mk Q) t (chart Q F)‖ ≤ B * ‖chart Q F‖) :
    mass (V K Q.natDegree) (walk Q H k F) ≤
    ((Fintype.card K:ℝ)^k)^2 * (charge K H.natDegree * B)^2 * mass (V K Q.natDegree) F := by
  apply walk_transfer_twist hQ hH
  rw [← mul_pow,mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (UH_bound _ (unit_mk hH) h) _

theorem walk_quad_weight (hQ : Q.Monic) (hr : Q.natDegree = 2) (hH : IsCoprime Q H)
    (k : ℕ) (ht : (∑ t ∈ V K Q.natDegree, F t) = 0) :
    mass (V K Q.natDegree) (walk Q H k F) ≤ ((Fintype.card K:ℝ)^k)^2 *
      (charge K H.natDegree * (((k:ℝ)+1) * (3*cost K)))^2 * mass (V K Q.natDegree) F := by
  let := fin hQ.ne_zero
  have := nontriv_residue hQ (by omega)
  have hc := cost_one K
  apply walk_weight hQ.ne_zero hH
  intro t ht'
  apply (U_flat_bound (mk Q) (flat_quad hQ.ne_zero hr) _ (chart_regular Q F)
      (chart_total hQ.ne_zero ht)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr ht') le_rfl) (by linarith)

theorem walk_off_weight (hQ : Q ≠ 0) (hH : IsCoprime Q H) (k : ℕ)
    (h : off (V K Q.natDegree) F) :
    mass (V K Q.natDegree) (walk Q H k F) ≤ ((Fintype.card K:ℝ)^k)^2 *
      (charge K H.natDegree * Real.sqrt (Fintype.card K))^2 * mass (V K Q.natDegree) F := by
  let := fin hQ
  apply walk_weight hQ hH
  intro t _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact U_sq_le (mk Q) t (chart_hom Q F) (chart_off h)

end Plane

lemma transfer_weight (hψ : Good ψ) (hQ : Q.Monic) (hH : IsCoprime Q H)
    (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d)
    {A ε : ℝ} (h : mass (V K Q.natDegree)
      (walk Q H (d-Q.natDegree) (ft ψ Q (cut (V K j) f))) ≤
      A*(Fintype.card K:ℝ)^(2*((↑(d-Q.natDegree):ℝ)+ε*d)) *
      mass (V K Q.natDegree) (ft ψ Q (cut (V K j) f))) :
    mass (V K i) (block ψ Q H j d f) ≤
      A*(Fintype.card K:ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  rw [parseval hψ hQ.ne_zero,mass_cut (V_subset hj)] at h
  let G := walk Q H (d-Q.natDegree) (ft ψ Q (cut (V K j) f))
  calc
    _ = mass (V K i) (ft ψ Q G) :=
      sum_congr rfl fun m hm => by rw [block_ft hψ hQ hH (V_subset hi hm) hj hd]
    _ ≤ mass (V K Q.natDegree) (ft ψ Q G) :=
      sum_le_sum_of_subset_of_nonneg (V_subset hi) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [parseval hψ hQ.ne_zero,← scale_factor K A ε _ hd]
      exact mul_le_mul_of_nonneg_left h (by positivity)

end DSWBlock

end

end zWeightedWindow
