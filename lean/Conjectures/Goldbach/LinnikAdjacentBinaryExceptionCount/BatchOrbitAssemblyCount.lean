import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.OrbitAssemblyPair
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkAxis
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitChorus
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitPass
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.FrontAxis
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRule
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitScale
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdEnergy
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitSlant
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRackEnergy

section FileOrbitAssemblyCount

/-! Geometry of the retained determinant rows and bounds for the moduli. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

open Long

variable {t : Stage} {X A ρ Z B ε : ℝ} {k : ℕ} {g : Rule} {q : Duo}

theorem assembly_T₁ (h : t.Valid X A ρ Z k) : 0 < t.T₁ ∧ t.T₁ ≤ X :=
  ⟨div_pos h.jp h.left_pos,(div_le_self h.jp.le h.ve.1).trans h.je⟩

theorem assembly_T₂ (h : t.Valid X A ρ Z k) : 0 < t.T₂ ∧ t.T₂ ≤ X :=
  ⟨div_pos h.jp h.right_pos,(div_le_self h.jp.le h.ve.2).trans h.je⟩

theorem assembly_C (h : t.Valid X A ρ Z k) : t.C ≤ X^3 := by
  have h₁ : (1:ℝ) ≤ t.d := by exact_mod_cast h.d.1
  have h₂ : (1:ℝ) ≤ t.e := by exact_mod_cast h.e.1
  have hp := h.pp
  have hx := hp.trans_le h.P.2
  exact (div_le_self (mul_nonneg hp.le (sq_nonneg t.V))
    (one_le_mul_of_one_le_of_one_le h₁ h₂)).trans
    ((mul_le_mul h.P.2 (pow_le_pow_left₀ h.vp.le h.V.2 2)
      (sq_nonneg _) hx.le).trans_eq (by ring))

theorem assembly_Q (h : t.Valid X A ρ Z k) : t.Q ≤ X^2 :=
  (div_le_self (sq_nonneg t.V) (by exact_mod_cast h.Ep : 1 ≤ (t.E:ℝ))).trans
    (pow_le_pow_left₀ h.vp.le h.V.2 2)

theorem assembly_I (h : t.Valid X A ρ Z k) : (t.I.card:ℝ) ≤ 2*t.U := by
  have hs : t.I ⊆ Icc 1 ⌊2*t.U⌋₊ := by
    intro m hm
    have hh := h.row _ hm
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp (h.up.trans_le hh.1),Nat.le_floor hh.2.1⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (mul_nonneg zero_le_two h.up.le)

theorem assembly_rows (h : t.Valid X A ρ Z k) (q : Duo) :
    ((t.rowsAt q).card:ℝ) ≤ 25*X^2 := by
  have h1 := assembly_T₁ h
  have h2 := assembly_T₂ h
  have hx := h.P.1.trans h.P.2
  have hl : ((band (2*t.T₁)).card:ℝ) ≤ 5*X :=
    (card_band (by linarith [h1.1] : 0 ≤ 2*t.T₁)).trans (by linarith [h1.2])
  have hr : ((band (2*t.T₂)).card:ℝ) ≤ 5*X :=
    (card_band (by linarith [h2.1] : 0 ≤ 2*t.T₂)).trans (by linarith [h2.2])
  unfold rowsAt
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact (mul_le_mul hl hr (Nat.cast_nonneg _) (by linarith)).trans_eq (by ring)

theorem assembly_span (h : t.Valid X A ρ Z k) (hx : 32 ≤ X) :
    modSpan t.r t.s ≤ X^100 := by
  have hX : 0 < X := by linarith
  have hc : 2*(200:ℝ)^2 ≤ X^4 :=
    (by norm_num : 2*(200:ℝ)^2 ≤ 32^4).trans (pow_le_pow_left₀ (by norm_num) hx 4)
  rw [modSpan,mul_assoc _ t.r t.s,h.balance]
  refine (mul_le_mul hc (assembly_C h) h.cp.le (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith : 1 ≤ X) (by decide : 4+3 ≤ 100)

theorem assembly_moduli (h : t.Valid X A ρ Z k) (hx : 32 ≤ X) (n : ℕ) :
    ((moduli n (modSpan t.r t.s)).card:ℝ) ≤ 3*X^100 := by
  have hx' : 1 ≤ X := by linarith
  have h1 : 1 ≤ X^100 := one_le_pow₀ hx'
  have hsub : moduli n (modSpan t.r t.s) ⊆ band (X^100) := by
    intro c hc
    apply (mem_band (zero_le_one.trans h1)).mpr
    simpa using (mem_moduli.mp hc).1.trans (assembly_span h hx)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    ((card_band (zero_le_one.trans h1)).trans (by linarith))

theorem assembly_zero (h : t.Valid X A ρ Z k) (hq : q ∈ t.pairs)
    {p : ℤ × ℤ} (hp : p ∈ t.rowsAt q) :
    det q.1 q.2 p.1 p.2 = 0 ↔ p = (0,0) := by
  have hl : 2*t.T₁ < (q.1:ℝ) := by
    rw [T₁,← mul_div_assoc,div_lt_iff₀ h.left_pos]
    linarith [h.J.2,h.jp,(h.pair q hq).left.1]
  rw [Pane.det_zero_iff (h.pair q hq).coprime (assembly_T₁ h).1 hl (rowsAt_spec.mp hp).1]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem assembly_index (h : t.Valid X A ρ Z k) (hq : q ∈ t.pairs)
    {p : ℤ × ℤ} (hp : p ∈ t.rowsAt q) :
    |(t.index q p.1 p.2 : ℝ)| ≤ 8*t.B := by
  have he := h.pair _ hq
  obtain ⟨hi,hj,_,hd⟩ := rowsAt_spec.mp hp
  have hi' := (mem_band (mul_nonneg zero_le_two (assembly_T₁ h).1.le)).mp hi
  have hj' := (mem_band (mul_nonneg zero_le_two (assembly_T₂ h).1.le)).mp hj
  rw [T₁,← mul_div_assoc,le_div_iff₀ h.left_pos] at hi'
  rw [T₂,← mul_div_assoc,le_div_iff₀ h.right_pos] at hj'
  have hx := mul_le_mul hi' he.right.2 (by positivity) (mul_nonneg zero_le_two h.jp.le)
  have hy := mul_le_mul hj' he.left.2 (by positivity) (mul_nonneg zero_le_two h.jp.le)
  have heq : (det q.1 q.2 p.1 p.2 : ℝ) = (t.d₀:ℝ)*(t.index q p.1 p.2:ℝ) := by
    unfold index
    exact_mod_cast (Int.mul_ediv_cancel' hd).symm
  have detBound : |(det q.1 q.2 p.1 p.2 : ℝ)| ≤
      |(p.1:ℝ)| * q.2 + |(p.2:ℝ)| * q.1 := by
    simp only [det,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    have hq₁ : 0 ≤ (q.1:ℝ) := Nat.cast_nonneg _
    have hq₂ : 0 ≤ (q.2:ℝ) := Nat.cast_nonneg _
    exact (abs_sub _ _).trans_eq (by simp only [abs_mul,abs_of_nonneg hq₁,abs_of_nonneg hq₂])
  have hd' : 0 < (t.d₀:ℝ) := Nat.cast_pos.mpr h.d₀pos
  rw [heq,abs_mul,abs_of_pos hd'] at detBound
  have hf := mul_le_mul_of_nonneg_right detBound (mul_pos h.left_pos h.right_pos).le
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos hd' h.left_pos) h.right_pos)).mp
  linarith only [hf,hx,hy,h.ratio]

theorem assembly_freq (h : t.Valid X A ρ Z k) (ha : 32 ≤ A) (hq : q ∈ t.pairs)
    {m : ℕ} (hm : m ∈ t.I) {p : ℤ × ℤ} (hp : p ∈ t.rowsAt q) :
    |(t.assemblyIndex q m p : ℝ)/t.s^2| ≤ A := by
  rw [abs_div,abs_of_pos (pow_pos h.sp _),div_le_iff₀ (pow_pos h.sp _),
    assemblyIndex,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
  have hh := mul_le_mul (h.row m hm).2.1 (assembly_index h hq hp) (abs_nonneg _)
    (mul_nonneg zero_le_two h.up.le)
  exact hh.trans ((by rw [h.scale];ring : 2*t.U*(8*t.B) = 16*t.s^2).trans_le
    (mul_le_mul_of_nonneg_right (by linarith : 16 ≤ A) (sq_nonneg _)))

end
end AdjacentPair.Projective.Stage

end FileOrbitAssemblyCount

section FileOrbitAssemblyError

/-! Uniform kernel error after summation over the retained rows. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

open Long

variable {t : Stage} {X A ρ Z B ε : ℝ} {k : ℕ} {g : Rule} {q : Duo}

def fullKernel (t : Stage) (q : Duo) (f m : ℕ) (p : ℤ × ℤ) :=
  completed (q.1*q.2) t.r t.s (t.ψ q) f (t.assemblyIndex q m p)

theorem assembly_level (ht : t.Valid X A ρ Z k) (hq : q ∈ t.pairs) :
    0 < q.1*q.2 :=
  Nat.mul_pos ((ht.pair q hq).left_pos ht.vp) ((ht.pair q hq).right_pos ht.vp)

theorem assembly_weight (ht : t.Valid X A ρ Z k) (hq : q ∈ t.pairs) (i j : ℤ) :
    ‖t.atWeight q i j‖ ≤ A^2 := by
  rw [atWeight,norm_mul,sq]
  have h := ht.smooth q hq
  exact mul_le_mul (h.1.jet _).value (h.2.1.jet _).value (norm_nonneg _) ((norm_nonneg _).trans (h.1.jet 0).value)

theorem assembly_first (ht : t.Valid X A ρ Z k) (ha : 32 ≤ A)
    {f : ℕ} (hf : f ∈ t.terms q) : |((f:ℤ):ℝ)/t.r^2| ≤ A := by
  rw [Int.cast_natCast,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
  exact ((div_le_one (pow_pos ht.rp _)).mpr (ht.freq f (mem_filter.mp hf).1).2.2).trans
    (by linarith)

theorem assembly_entry (ht : t.Valid X A ρ Z k) (ha : 32 ≤ A) (hax : A ≤ X)
    (hg : KernelRule g A B ε k) (he : ε ≤ X^(-(200:ℝ))) (hq : q ∈ t.pairs)
    {f m : ℕ} (hf : f ∈ t.terms q) (hm : m ∈ t.I) {p : ℤ × ℤ} (hp : p ∈ t.rowsAt q) :
    ‖t.kernelSum g q f m p - t.fullKernel q f m p‖ ≤ 3*X^100*(X^200)⁻¹ := by
  have hs := (ht.smooth q hq).2.2
  refine (hg.bound (t.ψ q) hs.1 hs.2 t.r t.s ht.rp ht.sp f (t.assemblyIndex q m p)
    (assembly_first ht ha hf) (assembly_freq ht ha hq hm hp) _ (assembly_level ht hq)).trans ?_
  have hx : 0 ≤ X := by linarith
  rw [Real.rpow_neg hx,Real.rpow_ofNat] at he
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (assembly_moduli ht (ha.trans hax) _) (by positivity))

theorem assembly_decay {L : ℝ} (hx : 32 ≤ X) (hl : 0 < L) (hlx : L ≤ X^2) :
    25*X^2 * (X^2 * (3*X^100*(X^200)⁻¹)) ≤ 1/(8*L) := by
  have hx' : 1 ≤ X := by linarith
  have hx0 : 0 < X := zero_lt_one.trans_le hx'
  have hc : 600 ≤ X^94 :=
    ((by norm_num : (600:ℝ) ≤ 32^2).trans (pow_le_pow_left₀ (by norm_num) hx 2)).trans
      (pow_le_pow_right₀ hx' (by decide : 2 ≤ 94))
  apply (le_div_iff₀ (by positivity : 0 < 8*L)).mpr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlx (by norm_num : (0:ℝ) ≤ 8))
    (by positivity)).trans ?_
  calc
    _ = 600*X^106*(X^200)⁻¹ := by ring
    _ ≤ X^94*X^106*(X^200)⁻¹ := by gcongr
    _ = 1 := by rw [← pow_add,show 94+106 = 200 by rfl,mul_inv_cancel₀ (by positivity)]

theorem assembly_mixed (ht : t.Valid X A ρ Z k) (ha : 32 ≤ A) (hax : A ≤ X)
    (hg : KernelRule g A B ε k) (he : ε ≤ X^(-(200:ℝ))) (hq : q ∈ t.pairs)
    {f m : ℕ} (hf : f ∈ t.terms q) (hm : m ∈ t.I) :
    ‖t.mixedCell q (t.kernelSum g q) f m - t.mixedCell q (t.fullKernel q) f m‖ ≤
      1/(8*t.Q) := by
  have ha0 : 0 ≤ A := by linarith
  have hx := ha0.trans hax
  unfold mixedCell
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ t.rowsAt q, X^2 * (3*X^100*(X^200)⁻¹) := by
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sub,norm_mul]
      exact mul_le_mul ((assembly_weight ht hq _ _).trans (pow_le_pow_left₀ ha0 hax 2))
        (assembly_entry ht ha hax hg he hq hf hm hp) (norm_nonneg _) (sq_nonneg _)
    _ ≤ 25*X^2 * (X^2 * (3*X^100*(X^200)⁻¹)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (assembly_rows ht q) (by positivity)
    _ ≤ _ := assembly_decay (ha.trans hax) ht.qp (assembly_Q ht)


end
end AdjacentPair.Projective.Stage

end FileOrbitAssemblyError

section FileOrbitAssemblyOrigin

/-! The auxiliary zero determinant and the Ramanujan sum at its frequency. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}

theorem assembly_log (X : ℝ) : 0 ≤ 1+Real.log (1+X^(100:ℕ)) := by
  have hp : 0 ≤ X^(100:ℕ) := by positivity
  exact add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right hp))

theorem assembly_ram (ht : t.Valid X A ρ Z k) (hx : 32 ≤ X)
    (hτ : ∀ f : ℕ, 0 < f → (f:ℝ) ≤ X → (f.divisors.card:ℝ) ≤ Z)
    (hZ : 1+Real.log (1+X^(100:ℕ)) ≤ Z) (hq : q ∈ t.pairs)
    {f : ℕ} (hf : f ∈ t.terms q) :
    ‖completed (q.1*q.2) t.r t.s (t.ψ q) f 0‖ ≤ 2*A*Z^2/t.Q := by
  let n := q.1*q.2
  let J := Icc 1 ⌊64*t.r*t.s/n⌋₊
  let idx := fun j : ℕ => ((j*n:ℕ):ℤ)
  have hn : 0 < n := assembly_level ht hq
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hnq : t.Q ≤ (n:ℝ) := by
    rw [show n = q.1*q.2 by rfl,Nat.cast_mul]
    exact ((ht.pair q hq).scale ht).1
  have hinj : Set.InjOn idx (↑J : Set ℕ) := by
    intro j _ i _ he
    change ((j*n:ℕ):ℤ) = ((i*n:ℕ):ℤ) at he
    exact Nat.eq_of_mul_eq_mul_right hn (Int.ofNat_inj.mp he)
  have hr := ht.rp
  have hs := ht.sp
  have hT (c : ℤ) (hc : c ∈ J.image idx) :
      c ≠ 0 ∧ n ∣ c.natAbs ∧ (c.natAbs:ℝ) ≤ X^100 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    have hj' : 0 < j := (mem_Icc.mp hj).1
    have hmn : (j:ℝ)*n ≤ 64*t.r*t.s :=
      (le_div_iff₀ hn').mp ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans
        (Nat.floor_le (by positivity)))
    simp only [idx,Int.natAbs_natCast]
    refine ⟨by positivity,dvd_mul_left _ _,?_⟩
    rw [Nat.cast_mul]
    refine hmn.trans ?_
    exact (show 64*t.r*t.s ≤ modSpan t.r t.s by
      unfold modSpan
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hr.le) hs.le).trans (assembly_span ht hx)
  have hfc := ht.freq f (mem_filter.mp hf).1
  have hcop : n.Coprime f := (mem_filter.mp hf).2.symm
  have hram := sum_ram hn.ne' hfc.1.ne' hcop (by positivity : 0 ≤ X^(100:ℕ)) (J.image idx) hT
  rw [sum_image hinj] at hram
  have hψ := (ht.smooth q hq).2.2.1
  have ha : 0 ≤ A := (norm_nonneg _).trans (hψ 0).value
  have hz := (assembly_log X).trans hZ
  have hq0 := ht.qp
  unfold completed
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ J, ramWeight f (idx j) * A := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul,norm_div,Complex.norm_natCast]
      refine mul_le_mul ?_ (hψ _).value (norm_nonneg _) (by unfold ramWeight;positivity)
      simp only [ramWeight,idx,Int.natAbs_natCast]
      exact div_le_div_of_nonneg_right (by simpa using kl_ramanujan (j*n) (f:ℤ))
        (Nat.cast_nonneg _)
    _ ≤ ((f.divisors.card:ℝ) * (2*(1+Real.log (1+X^100))/n)) * A := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hram ha
    _ ≤ (Z * (2*Z/t.Q))*A := by
      have h₁ := hτ f hfc.1 hfc.2.1
      have h₂ := assembly_log X
      gcongr
    _ = 2*A*Z^2/t.Q := by ring

theorem assembly_no_zero (t : Stage) (q : Duo) (f m : ℕ) :
    t.cell q f m = ∑ p ∈ t.rowsAt q,
      if det q.1 q.2 p.1 p.2 ≠ 0 then t.atWeight q p.1 p.2 * t.fullKernel q f m p else 0 := by
  rw [cell,rowsAt,sum_filter,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hd : det q.1 q.2 i j = 0 <;>
    by_cases he : (t.d₀:ℤ) ∣ det q.1 q.2 i j <;>
      simp [admiss,atWeight,fullKernel,assemblyIndex,hd,he,mul_assoc]

theorem assembly_origin (ht : t.Valid X A ρ Z k) (hx : 32 ≤ X)
    (hτ : ∀ f : ℕ, 0 < f → (f:ℝ) ≤ X → (f.divisors.card:ℝ) ≤ Z)
    (hZ : 1+Real.log (1+X^(100:ℕ)) ≤ Z) (hq : q ∈ t.pairs)
    {f : ℕ} (hf : f ∈ t.terms q) (m : ℕ) :
    ‖t.mixedCell q (t.fullKernel q) f m - t.cell q f m‖ ≤ A^2*(2*A*Z^2/t.Q) := by
  have he : t.mixedCell q (t.fullKernel q) f m - t.cell q f m =
      ∑ p ∈ t.rowsAt q, if p = (0,0) then t.atWeight q p.1 p.2 * t.fullKernel q f m p else 0 := by
    rw [mixedCell,assembly_no_zero,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    by_cases hz : p = (0,0)
    · have hd := (assembly_zero ht hq hp).mpr hz
      rw [if_neg (not_not.mpr hd),if_pos hz,sub_zero]
    · have hd : det q.1 q.2 p.1 p.2 ≠ 0 := mt (assembly_zero ht hq hp).mp hz
      rw [if_pos hd,if_neg hz,sub_self]
  rw [he,sum_ite_eq']
  split
  · rw [norm_mul]
    have h0 : t.assemblyIndex q m (0,0) = 0 := by simp [assemblyIndex,index,det]
    rw [fullKernel,h0]
    exact mul_le_mul (assembly_weight ht hq _ _) (assembly_ram ht hx hτ hZ hq hf)
      (norm_nonneg _) (sq_nonneg _)
  · have ha : 0 ≤ A := (norm_nonneg _).trans ((ht.smooth q hq).1.jet 0).value
    have hq0 := ht.qp
    rw [norm_zero]
    positivity


end
end AdjacentPair.Projective.Stage

end FileOrbitAssemblyOrigin

section FileOrbitAssembly

/-! Separation of the stage into packet pairings with a polynomial total loss. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

open Long

def assemblyFee (x : ℝ) := 17*x^5

theorem fee_assemblyFee : Fee assemblyFee :=
  (fee_const (by norm_num : (1:ℝ) ≤ 17)).mul (fee_id.pow 5)

variable {t : Stage} {X A ρ Z B ε : ℝ} {k : ℕ} {g : Rule} {q : Duo}

def assemblyLoss (t : Stage) (A Z : ℝ) :=
  1/(8*t.Q) + A^2*(2*A*Z^2/t.Q)

theorem assembly_cell (ht : t.Valid X A ρ Z k) (ha : 32 ≤ A) (hax : A ≤ X)
    (hg : KernelRule g A B ε k) (he : ε ≤ X^(-(200:ℝ)))
    (hτ : ∀ f : ℕ, 0 < f → (f:ℝ) ≤ X → (f.divisors.card:ℝ) ≤ Z)
    (hZ : 1+Real.log (1+X^(100:ℕ)) ≤ Z) (hq : q ∈ t.pairs)
    {f m : ℕ} (hf : f ∈ t.terms q) (hm : m ∈ t.I) :
    ‖t.mixedCell q (t.kernelSum g q) f m - t.cell q f m‖ ≤ t.assemblyLoss A Z := by
  rw [← dist_eq_norm]
  refine (dist_triangle _ (t.mixedCell q (t.fullKernel q) f m) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  exact add_le_add (assembly_mixed ht ha hax hg he hq hf hm)
    (assembly_origin ht (ha.trans hax) hτ hZ hq hf m)

theorem assembly_value (ht : t.Valid X A ρ Z k) (ha : 32 ≤ A) (hax : A ≤ X)
    (hg : KernelRule g A B ε k) (he : ε ≤ X^(-(200:ℝ)))
    (hτ : ∀ f : ℕ, 0 < f → (f:ℝ) ≤ X → (f.divisors.card:ℝ) ≤ Z)
    (hZ : 1+Real.log (1+X^(100:ℕ)) ≤ Z) (hq : q ∈ t.pairs) :
    ‖t.assembled q (t.kernelSum g q) - t.value q‖ ≤ t.mass * (2*t.U*t.assemblyLoss A Z) := by
  have hu := ht.up
  have hl : 0 ≤ t.assemblyLoss A Z := by
    have hq0 := ht.qp
    have ha0 : 0 ≤ A := by linarith
    unfold assemblyLoss
    positivity
  rw [assembled,value,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ f ∈ t.terms q, ‖t.ω f‖ * (2*t.U*t.assemblyLoss A Z) := by
      refine sum_le_sum fun f hf => ?_
      rw [← mul_sub,norm_mul,← sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
      calc
        _ ≤ ∑ _m ∈ t.I, t.assemblyLoss A Z := by
          refine sum_le_sum fun m hm => ?_
          rw [← mul_sub,norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (ht.row m hm).2.2).trans
            (assembly_cell ht ha hax hg he hτ hZ hq hf hm)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (assembly_I ht) hl
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _))
        (by positivity)

theorem assembly_charge (ht : t.Valid X A ρ Z k) (ha : 32 ≤ A) (hz : 0 ≤ Z) :
    (t.pairs.card:ℝ) * (t.mass * (2*t.U*t.assemblyLoss A Z)) ≤
      assemblyFee (A+Z)*t.mass*t.U := by
  have ha' : 0 ≤ A := by linarith
  have hq := ht.qp
  have hu := ht.up
  have hm : 0 ≤ t.mass := sum_nonneg fun _ _ => norm_nonneg _
  have hs : 1 ≤ A+Z := by linarith
  have hf : 1+16*A^3*Z^2 ≤ assemblyFee (A+Z) := by
    calc
      _ ≤ (A+Z)^5+16*(A+Z)^3*(A+Z)^2 := by
        refine add_le_add (one_le_pow₀ hs) ?_
        gcongr <;> linarith
      _ = assemblyFee (A+Z) := by unfold assemblyFee; ring
  calc
    _ ≤ 4*t.Q * (t.mass * (2*t.U*t.assemblyLoss A Z)) :=
      mul_le_mul_of_nonneg_right ht.pair_count (by unfold assemblyLoss; positivity)
    _ = (1+16*A^3*Z^2)*t.mass*t.U := by unfold assemblyLoss; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hm) hu.le

theorem assembly (ht : t.Valid X A ρ Z k) (ha : 32 ≤ A) (hax : A ≤ X)
    (hg : KernelRule g A B ε k) (he : ε ≤ X^(-(200:ℝ)))
    (hτ : ∀ f : ℕ, 0 < f → (f:ℝ) ≤ X → (f.divisors.card:ℝ) ≤ Z)
    (hZ : 1+Real.log (1+X^(100:ℕ)) ≤ Z) :
    t.total ≤ (∑ b ∈ g.triples, ∑ q ∈ t.pairs,
      ‖pairing (q.1*q.2) (t.head g b q) (t.rear g b q)‖) +
        assemblyFee (A+Z)*t.mass*t.U := by
  unfold total
  rw [sum_comm (s := g.triples)]
  refine le_trans ?_ (add_le_add le_rfl (assembly_charge ht ha ((assembly_log X).trans hZ)))
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hs := norm_sum_le g.triples
    (fun b => pairing (q.1*q.2) (t.head g b q) (t.rear g b q))
  rw [kernel_pairings ht hg hq,norm_star] at hs
  have hd := assembly_value ht ha hax hg he hτ hZ hq
  have hv := norm_sub_norm_le (t.value q) (t.assembled q (t.kernelSum g q))
  rw [norm_sub_rev] at hv
  linarith only [hs,hd,hv]


end
end AdjacentPair.Projective.Stage

end FileOrbitAssembly

section FileOrbitEstimate

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}
variable {u : Rig} {Y j : ℝ} {o : Bool} {F : Duo → Spread}
variable {g : Rule} {i : TripleKey} {B ε : ℝ} {z : ℂ} {D : ℕ} {N : Node} {v : Rack} {f : Signal}

def combinedPrice (A B Y : ℝ) := axisPairFee (A+B+Y) + 2*forwardPrice Y
def finalPrice (A B Y : ℝ) := Y + (B*combinedPrice A B Y + assemblyFee (A+Y))

lemma combinedPrice_pos (ha : 1 ≤ A) (hb : 1 ≤ B) (hy : 1 ≤ Y) :
    0 ≤ combinedPrice A B Y := by
  have h₁ := fee_axisPair.one (by linarith : 1 ≤ A+B+Y)
  have h₂ := fee_forwardPrice.one hy
  unfold combinedPrice
  linarith

lemma finalPrice_ge (ha : 1 ≤ A) (hb : 1 ≤ B) (hy : 1 ≤ Y) :
    Y ≤ finalPrice A B Y := by
  have h₁ := fee_assemblyFee.one (by linarith : 1 ≤ A+Y)
  have h₂ := combinedPrice_pos ha hb hy
  exact le_add_of_nonneg_right (by positivity)

lemma Valid.weaken {A' : ℝ} (ht : t.Valid X A ρ Z k) (ha : A ≤ A') (hy : Y ≤ Z) :
    t.Valid X A' ρ Y k := by
  refine ⟨ht.P,ht.V,ht.J,⟨ht.M.1,ht.M.2.1,ht.M.2.2.trans
    (mul_le_mul_of_nonneg_right ha ht.vp.le)⟩,ht.d,ht.e,ht.E,ht.B,ht.freq,ht.row,?_,?_⟩
  · intro q hq
    have p := ht.pair _ hq
    refine ⟨p.left,p.right,p.square,p.unit,?_⟩
    intro d hd he
    have hh := p.rough _ hd he
    exact ⟨hh.1,(mul_le_mul_of_nonneg_right hy ht.hp.le).trans_lt hh.2⟩
  intro q hq
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht.smooth _ hq
  exact ⟨h₁.raise ha,h₂.raise ha,fun x => (h₃ x).raise ha,h₄⟩

lemma Pass.limits (h : Pass u X A B k) (r : u.Ready X Y) (ha : 1 ≤ A) (hb : 1 ≤ B) :
    A ≤ Y ∧ B ≤ Y ∧ A ≤ u.R+1 ∧ B ≤ u.R+1 := by
  have h₁ := r.span
  rw [Rack.span_eq] at h₁
  have h₂ := h.size
  exact ⟨by linarith [r.W],by linarith [r.W],by linarith,by linarith⟩

lemma Pass.pair (h : Pass u X A B k) (r : u.Ready X Y)
    (ha : 1 ≤ A) (hr : 1 ≤ ρ) (hg : KernelRule g A B ε k) (hi : i ∈ g.triples)
    (ht : t.Valid X A ρ Y k) :
    (∑ q ∈ t.pairs, ‖pairing (q.1*q.2) (t.head g i q) (t.rear g i q)‖) ≤
      combinedPrice A B Y*t.budget ρ := by
  have hb := budget_nn ht
  have hf := fee_forwardPrice.one r.toll
  have hm := hg.cost
  have hx := fee_axisPair.one (by linarith [r.toll] : 1 ≤ A+B+Y)
  by_cases hw : t.wide
  · have h₁ (s : Stage) (hs : s.Valid X A ρ Y k) (hw' : s.wide)
        (ζ : Duo → ℂ) (hz : ∀ q, ‖ζ q‖ ≤ 1) :
        s.forward g i ζ ≤ forwardPrice Y*s.budget ρ := by
      obtain ⟨h₂,h₃,h₄,h₅⟩ := h.limits r ha hm
      have l : Lines s u g i X A ρ Y Y B ε k :=
        ⟨hs,r,ha,h₂,hr,hw',r.W,hg,hi,h₃,h₄,h₅,h.order⟩
      exact l.forward (l.reduce h) ζ hz
    apply (pair_reduce ht hw hg hi h₁).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith)) hb
  apply (axis_pair_sum ht r.large ha r.toll hr r.divs r.estimate r.cost hg hi hw).trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb

theorem Pass.estimate {a : ℝ} (h : Pass u X A B k) (r : u.Ready X Y)
    (ha : 32 ≤ A) (ha' : a ≤ A) (hr : 1 ≤ ρ)
    (hg : KernelRule g A B ε k) (he : ε ≤ X^(-(200:ℝ))) :
    Estimate X a ρ (finalPrice A B Y) k := by
  intro t ht'
  have hA : 1 ≤ A := by linarith
  have ht := ht'.weaken ha' (finalPrice_ge hA hg.cost r.toll)
  have hc := combinedPrice_pos hA hg.cost r.toll
  have hd := budget_nn ht
  have hb := hg.cost
  have hp := r.toll
  have hm : 0 ≤ t.mass := sum_nonneg (fun _ _ => norm_nonneg _)
  have hu := ht.up
  have hB := ht.bp
  have h₁ : A ≤ X := (h.limits r hA hg.cost).1.trans r.slow
  have h₂ : X ≤ X^100 := le_self_pow₀ r.large_one (by decide)
  have h₃ := fee_assemblyFee.one (by linarith : 1 ≤ A+Y)
  apply (assembly ht ha h₁ hg he (fun d _ hd => r.divs d (hd.trans h₂)) r.log).trans
  unfold finalPrice
  rw [add_mul,add_mul]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hp) hd))
  apply add_le_add
  · apply (sum_le_sum (fun i hi => h.pair r hA hr hg hi ht)).trans
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg.card hc) hd
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hu.le hB.le)) hm).trans
    (original_budget ht)

end Stage

end
end AdjacentPair.Projective

end FileOrbitEstimate

section FileOrbitResources

/-! Common slow bounds for the uniform sieve, the cutoff, and the order of differentiation. -/
namespace AdjacentPair.Projective
open Finset Filter
open scoped Classical
noncomputable section

lemma resource_log (X : Gauge) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, 1+Real.log (1+(X i)^100) ≤ (X i)^δ := by
  let d := δ/2
  have hd : 0 < d := half_pos hδ
  filter_upwards [X.grow.eventually (eventually_ge_atTop 2),X.power hd (1+101/d)]
    with i hx hc
  have hx₁ : 1 ≤ X i := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hu : 1 ≤ (X i)^100 := one_le_pow₀ hx₁
  have ht : 1+(X i)^100 ≤ (X i)^101 := by
    calc
      _ ≤ (X i)^100 * (X i) := by
        linarith only [hu,mul_le_mul_of_nonneg_left hx (zero_le_one.trans hu)]
      _ = (X i)^101 := (pow_succ _ 100).symm
  have hl : Real.log (1+(X i)^100) ≤ 101*Real.log (X i) := by
    have h := Real.log_le_log (by positivity) ht
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have he : 101*Real.log (X i) ≤ 101/d*(X i)^d := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ d)
    rw [Real.log_rpow hx₀] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [h]
  calc
    _ ≤ (1+101/d)*(X i)^d := by
      rw [add_mul,one_mul]
      exact add_le_add (Real.one_le_rpow hx₁ hd.le) (hl.trans he)
    _ ≤ (X i)^d*(X i)^d := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀]; simp only [d,add_halves]

theorem slow_resources (X : Gauge) :
    ∃ Y : ℕ → ℝ, Slow X Y ∧ ∀ᶠ i in atTop, ∃ σ : ℝ,
      Uniform ⌊(X i)^100⌋₊ σ ∧ ((⌊(X i)^100⌋₊:ℕ):ℝ)^σ ≤ Y i ∧
      1+Real.log (1+(X i)^100) ≤ Y i ∧
      ∀ m : ℕ, (m:ℝ) ≤ (X i)^100 → (m.divisors.card:ℝ) ≤ Y i := by
  let n := fun i => ⌊(X i)^100⌋₊
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [X.large,X.grow.eventually (eventually_ge_atTop (m:ℝ))] with i hx hm
    exact Nat.le_floor (hm.trans (le_self_pow₀ hx (by decide : (100:ℕ) ≠ 0)))
  apply slow_choice X (P := fun i y => ∃ σ : ℝ,
    Uniform (n i) σ ∧ ((n i:ℕ):ℝ)^σ ≤ y ∧ 1+Real.log (1+(X i)^100) ≤ y ∧
      ∀ m : ℕ, (m:ℝ) ≤ (X i)^100 → (m.divisors.card:ℝ) ≤ y)
  intro δ hδ
  let σ := δ/100
  have hs : 0 < σ := by unfold σ; positivity
  filter_upwards [X.large,hn.eventually (uniform_later hs),hn.eventually (Ord.tau_small hs),
    resource_log X hδ] with i hx hu hτ hl
  have hx₀ := zero_lt_one.trans_le hx
  have hcap : (n i:ℝ)^σ ≤ (X i)^δ := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity :
      0 ≤ (X i)^100)) hs.le).trans_eq ?_
    rw [← Real.rpow_natCast_mul hx₀.le,show ((100:ℕ):ℝ)*σ = δ by unfold σ; push_cast; ring]
  refine ⟨σ,hu,hcap,hl,?_⟩
  intro m hm
  by_cases hz : m = 0
  · subst m
    simpa using (show 0 ≤ (X i)^δ by positivity)
  exact (hτ m (Nat.pos_of_ne_zero hz) (Nat.le_floor hm)).trans hcap

variable {X : Gauge} {ρ : ℕ → ℝ} {N k : ℕ → ℕ}

theorem slow_cutoff (hk : Tendsto k atTop atTop) (D : ℝ) :
    ∃ W : ℕ → ℝ, Slow X W ∧ ∀ᶠ i in atTop,
      2 ≤ W i ∧ ((W i/2)⁻¹)^(k i) ≤ (X i)^(-D) := by
  apply slow_choice X (P := fun i w => 2 ≤ w ∧ ((w/2)⁻¹)^(k i) ≤ (X i)^(-D))
  intro δ hδ
  let d := δ/2
  have hd : 0 < d := half_pos hδ
  have hg : Tendsto (fun i => (k i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [X.large,X.power hd 2,hg.eventually (eventually_ge_atTop (D/d))]
    with i hx he hn
  have hx₀ := zero_lt_one.trans_le hx
  have hw : (X i)^d ≤ (X i)^δ/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (X i)^d)).trans_eq
      (by rw [← Real.rpow_add hx₀];simp only [d,add_halves])
  refine ⟨by linarith,?_⟩
  refine (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (Real.rpow_pos_of_pos hx₀ d) hw) (k i)).trans ?_
  rw [inv_pow,← Real.rpow_mul_natCast hx₀.le,← Real.rpow_neg hx₀.le]
  exact Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg ((div_le_iff₀' hd).mp hn))

theorem slow_order {P : ℕ → (ℝ → ℝ) → Prop}
    (hn : Tendsto N atTop atTop) (hρ : Slow X ρ) (hp : ∀ k, ∃ C, Fee C ∧ P k C) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ ∃ F : ℕ → ℝ → ℝ,
      Slow X (fun i => F i (ρ i)) ∧ ∀ᶠ i in atTop,
        K i ≤ N i ∧ P (K i) (F i) ∧ Fee (F i) ∧ (K i:ℝ) ≤ X i := by
  choose f hf ht using hp
  have hd (j : ℕ) : ∀ᶠ i in atTop, j ≤ N i ∧ (j:ℝ) ≤ X i ∧
      1 ≤ f j (ρ i) ∧ f j (ρ i) ≤ (X i)^(vanishing j) := by
    have h := (hf j).slow hρ
    filter_upwards [hn.eventually (eventually_ge_atTop j),X.grow.eventually (eventually_ge_atTop (j:ℝ)),
      h.large,h.small _ (vanishing_pos j)] with i hi hx hh he using ⟨hi,hx,hh,he⟩
  obtain ⟨K,hK,hk⟩ := higher_order hd
  exact ⟨K,hK,fun i => f (K i),(slow_diagonal X hK).between (hk.mono fun _ h => h.2.2),
    hk.mono (fun _ h => ⟨h.1,ht _,hf _,h.2.1⟩)⟩

end
end AdjacentPair.Projective

end FileOrbitResources

section FileOrbitTail

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section


/-- Compare numerator exponents while keeping the entire denominator symbolic. -/
structure TailPower (X a : ℝ) (p r : ℕ) : Prop where
  large : 2 ≤ X
  nonneg : 0 ≤ a
  bound : a * X^r ≤ X^p

namespace TailPower

variable {X a b : ℝ} {p q r s : ℕ}

lemma upper (hx : 2 ≤ X) (ha : 0 ≤ a) (hp : a ≤ X^p) : TailPower X a p 0 :=
  ⟨hx,ha,by rw [pow_zero,mul_one];exact hp⟩

lemma size (hx : 2 ≤ X) (ha : 0 ≤ a) (hp : a ≤ X) : TailPower X a 1 0 :=
  upper hx ha (by rw [pow_one];exact hp)

lemma small (hx : 2 ≤ X) (ha : 0 ≤ a) (hp : a ≤ 1/X^r) : TailPower X a 0 r :=
  ⟨hx,ha,by rw [pow_zero];exact (le_div_iff₀ (by positivity)).mp hp⟩

lemma reciprocal (hx : 2 ≤ X) (ha : 1/X^p ≤ a) : TailPower X a⁻¹ p 0 := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  apply upper hx (by positivity)
  rw [← one_div,div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp ha

lemma mul (ha : TailPower X a p r) (hb : TailPower X b q s) :
    TailPower X (a*b) (p+q) (r+s) := by
  have hx := ha.large
  refine ⟨hx,mul_nonneg ha.nonneg hb.nonneg,?_⟩
  rw [pow_add,pow_add,mul_mul_mul_comm]
  exact mul_le_mul ha.bound hb.bound (mul_nonneg hb.nonneg (by positivity)) (by positivity)

lemma divide (ha : TailPower X a p r) (hb : TailPower X b⁻¹ q s) :
    TailPower X (a/b) (p+q) (r+s) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb

lemma add (ha : TailPower X a p r) (hb : TailPower X b q r) :
    TailPower X (a+b) (max p q + 1) r := by
  have hx := ha.large
  have ht : 1 ≤ X := le_trans (by norm_num) hx
  refine ⟨hx,add_nonneg ha.nonneg hb.nonneg,?_⟩
  rw [add_mul,pow_succ]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ X^(max p q)))
  rw [mul_two]
  exact add_le_add (ha.bound.trans (pow_le_pow_right₀ ht (le_max_left _ _)))
    (hb.bound.trans (pow_le_pow_right₀ ht (le_max_right _ _)))

lemma trim (ha : TailPower X a p r) (hs : p+s ≤ r) :
    TailPower X a 0 s := by
  have hx := ha.large
  have ht : 1 ≤ X := le_trans (by norm_num) hx
  refine ⟨hx,ha.nonneg,?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < X^p)
  rw [pow_zero,one_mul,mul_assoc,← pow_add,add_comm s]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hs) ha.nonneg).trans ha.bound

lemma out (ha : TailPower X a p r) (hs : p+s ≤ r) : a ≤ 1/X^s := by
  have hx := ha.large
  rw [le_div_iff₀ (by positivity)]
  simpa only [pow_zero] using (ha.trim hs).bound

lemma scale (ha : TailPower X a p 0) (hb : TailPower X b q r) :
    TailPower X (a*b) (p+q) r := by
  simpa only [zero_add] using ha.mul hb

lemma seven (ha : TailPower X a 1 0) (hb : TailPower X b 0 r) :
    TailPower X (sevenError a b) 16 r := by
  have h₂ : TailPower X (a^2) 2 0 := by rw [sq];exact ha.mul ha
  have h₃ : TailPower X (a^3) 3 0 := by rw [pow_succ];exact h₂.mul ha
  have h₄ : TailPower X (tripleError a b) 6 r :=
    (h₂.scale ((h₂.scale hb).add hb)).add hb
  have h₅ : TailPower X (sixError a b) 13 r :=
    (h₃.scale (h₃.scale h₄)).add h₄
  exact (h₂.scale h₅).add hb

end TailPower

theorem loss_small {X K W R A L ε : ℝ} {n k : ℕ}
    (hx : 1000 ≤ X) (hw : wavePrice ≤ X) (hr : 1 ≤ R) (hr' : R ≤ X)
    (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ X)
    (hn : X^(2200:ℕ) ≤ n) (hn' : (n:ℝ) ≤ 2*X^(2200:ℕ))
    (hW : 1 ≤ W) (hW' : W ≤ X) (ht : (W⁻¹)^k ≤ 1/X^(4500:ℕ))
    (hA : 1 ≤ A) (hA' : A ≤ X) (hL : 1 ≤ L) (hL' : L ≤ X)
    (he : 0 ≤ ε) (he' : ε ≤ 1/X^(2200:ℕ))
    (hK : 1/X^10 ≤ K) (hK' : K ≤ X^10) :
    gratingLoss k n R K W L + (2*(K*W)+1)*((2*R+3)*sevenError A ε/K) ≤
      1/X^(1800:ℕ) := by
  have hx₂ : 2 ≤ X := by linarith
  have h₁ : TailPower X 1 0 0 := TailPower.upper hx₂ zero_le_one (by rw [pow_zero])
  have h₂ := TailPower.size hx₂ (by norm_num : (0:ℝ) ≤ 2) hx₂
  have h₃ := TailPower.size hx₂ (by norm_num : (0:ℝ) ≤ 3) (by linarith)
  have hR := TailPower.size hx₂ (zero_le_one.trans hr) hr'
  have hc := TailPower.size hx₂ (zero_le_one.trans wavePrice_large) hw
  have hv := TailPower.size hx₂ (zero_le_one.trans hW) hW'
  have hD := TailPower.size hx₂ (zero_le_one.trans hL) hL'
  have hk₁ := TailPower.size hx₂ ((Nat.cast_nonneg (α := ℝ) 1).trans (Nat.cast_le.mpr hk)) hk'
  have hP := TailPower.upper hx₂ (le_trans (by positivity) hK) hK'
  have hQ := TailPower.reciprocal hx₂ hK
  have hN : TailPower X (n:ℝ) 2201 0 := by
    apply TailPower.upper hx₂ (by positivity)
    exact hn'.trans ((mul_le_mul_of_nonneg_right hx₂ (by positivity)).trans_eq
      (by rw [mul_comm,pow_succ X 2200]))
  have hN' : TailPower X (n:ℝ)⁻¹ 0 2200 := by
    apply TailPower.small hx₂ (by positivity)
    rw [one_div]
    exact (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hn) (by positivity)).mpr hn
  have hH : TailPower X ((R+1)*(n/K)) 2213 0 := (hR.add h₁).mul (hN.divide hQ)
  have hF : TailPower X (2*(K*W)+1) 13 0 := (h₂.mul (hP.mul hv)).add h₁
  have hT : TailPower X (harpTail k n (R+1) K W L) 2217 4500 :=
    (((h₂.mul (hH.add hk₁)).add h₁).mul hD).mul (TailPower.small hx₂ (by positivity) ht)
  have hu : TailPower X (K + wavePrice*(K*W)) 13 0 := hP.add (hc.mul (hP.mul hv))
  have hB : TailPower X (harpNear n (R+1) K W L) 2229 4400 :=
    ((h₂.mul hH).add h₁).mul (hN'.mul (hD.mul (hu.divide hN')))
  have hG := (hT.trim (s := 1802) (by decide)).add ((hF.mul hB).trim (s := 1802) (by decide))
  have hE := (TailPower.size hx₂ (zero_le_one.trans hA) hA').seven (TailPower.small hx₂ he he')
  have hS := hF.mul ((((h₂.mul hR).add h₃).mul hE).divide hQ)
  exact (hG.add (hS.trim (s := 1802) (by decide))).out (by decide)

end
end AdjacentPair.Projective

end FileOrbitTail

section FileOrbitRigSlow

/-! Existence of all parameters for the rear packet on a common slow scale. -/
namespace AdjacentPair.Projective.Rig
open Finset Filter
open scoped Classical
noncomputable section

def gridSize (x : ℝ) : ℕ := ⌈x^(2200:ℕ)⌉₊

private lemma ceil_twice {u : ℝ} (hu : 1 ≤ u) : (⌈u⌉₊:ℝ) ≤ 2*u := by
  have he := Nat.ceil_lt_add_one (zero_le_one.trans hu)
  linarith only [hu,he]

theorem grid_bounds {x w : ℝ} (hx : 1000 ≤ x) (hw : w ≤ x) :
    x^(2200:ℕ) ≤ (gridSize x:ℝ) ∧ (gridSize x:ℝ) ≤ 2*x^(2200:ℕ) ∧
      2*(x^10*w) < (gridSize x:ℝ) := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hn : x^(2200:ℕ) ≤ (gridSize x:ℝ) := Nat.le_ceil _
  refine ⟨hn,?_,?_⟩
  · unfold gridSize
    exact ceil_twice (u := x^(2200:ℕ)) (one_le_pow₀ hx₁)
  calc
    _ ≤ 2*(x^10*x) := by gcongr
    _ < x*(x^10*x) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = x^12 := by ring
    _ ≤ x^(2200:ℕ) := pow_le_pow_right₀ hx₁ (by decide)
    _ ≤ _ := hn

theorem make_ready {x y C R A W T σ : ℝ} {k : ℕ} {G : Rule} {F : ℝ → ℝ}
    (hx : 1000 ≤ x) (hp : wavePrice ≤ x) (hy : 1 ≤ y) (hy' : y ≤ x)
    (hc : C ≤ y) (hu : Uniform ⌊x^100⌋₊ σ)
    (he : ((⌊x^100⌋₊:ℕ):ℝ)^σ ≤ C) (hl : 1+Real.log (1+x^100) ≤ C)
    (hd : ∀ m : ℕ, (m:ℝ) ≤ x^100 → (m.divisors.card:ℝ) ≤ C)
    (hw : 2 ≤ W) (hr : Rack.span W + 1 ≤ R) (hr' : R ≤ y)
    (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ x) (hf : SheetFee k F)
    (hL : 1 ≤ F (R+1)) (hL' : F (R+1) ≤ y)
    (hG : Accurate G R A (x^(-(2200:ℝ))) k (F (R+1))) (ha : A ≤ y)
    (ht : 2 ≤ T) (ht' : T ≤ y) (hcut : ((T/2)⁻¹)^k ≤ x^(-(4500:ℝ))) :
    (⟨G,W,T/2,R,A,F (R+1),x^(-(2200:ℝ)),σ,gridSize x,k⟩ : Rig).Ready x y := by
  have hx₀ : 0 < x := by linarith
  have hs := Rack.span_large (show 1 ≤ W by linarith)
  have hs₁ : 1 ≤ Rack.span W := by linarith
  have hs₂ : Rack.span W ≤ x := by linarith
  have hw₁ : 1 ≤ T/2 := by linarith
  have hw₂ : T/2 ≤ y := by linarith
  obtain ⟨hn,hn',hgrid⟩ := grid_bounds hx (hw₂.trans hy')
  refine ⟨hx,hy,hy',hl.trans hc,fun m hm => (hd m hm).trans hc,hu,he.trans hc,hw,
    ⟨hw₁,hw₂⟩,hr,hr',hG,hL,hL',ha,hk,hgrid,?_,?_⟩
  · intro p hsize hweave hlen hwide
    exact hf (by linarith : 16 ≤ R+1) hsize hweave hlen hwide
  intro K hlo hhi
  have hε : x^(-(2200:ℝ)) ≤ 1/x^(2200:ℕ) := by
    rw [Real.rpow_neg hx₀.le,Real.rpow_ofNat,one_div]
  have ht₀ : x^(-(4500:ℝ)) = 1/x^(4500:ℕ) := by
    rw [Real.rpow_neg hx₀.le,Real.rpow_ofNat,one_div]
  have htail : ((T/2)⁻¹)^k ≤ 1/x^(4500:ℕ) := hcut.trans_eq ht₀
  exact loss_small hx hp hs₁ hs₂ hk hk' hn hn' hw₁ (hw₂.trans hy') htail hG.large
    (ha.trans hy') hL (hL'.trans hy') hG.pos hε hlo hhi

theorem slow (X : Gauge) {V : ℕ → ℝ} {N : ℕ → ℕ} (hV : Slow X V)
    (hN : Tendsto N atTop atTop) :
    ∃ Y : ℕ → ℝ, Slow X Y ∧ ∀ᶠ i in atTop, ∃ u : Rig,
      u.Ready (X i) (Y i) ∧ V i ≤ u.W ∧ u.k ≤ N i := by
  let W := fun i => V i+2
  have hw : Slow X W := hV.add (slow_const X (by norm_num : (1:ℝ) ≤ 2))
  let R := fun i => Rack.span (W i)+1
  have hr : Slow X R := by
    simp only [R,Rack.span_eq]
    exact ((slow_const X (show (1:ℝ) ≤ 800000 by norm_num)).mul hw).add (slow_const X le_rfl)
  obtain ⟨k,hk,F,hl,hf⟩ := slow_order (P := SheetFee) hN (hr.add (slow_const X le_rfl)) sheet_fee
  let L := fun i => F i (R i+1)
  have hL : Slow X L := hl
  obtain ⟨A,hA,hg⟩ := slow_rule hr hL hk 2200
  obtain ⟨T,hT,ht⟩ := slow_cutoff (X := X) hk 4500
  obtain ⟨C,hC,hc⟩ := slow_resources X
  let Y := fun i => C i + R i + L i + A i + T i
  have hY : Slow X Y := (((hC.add hr).add hL).add hA).add hT
  refine ⟨Y,hY,?_⟩
  filter_upwards [X.grow.eventually (eventually_ge_atTop 1000),
    X.grow.eventually (eventually_ge_atTop wavePrice),hY.large,hY.small 1 zero_lt_one,
    hV.large,hC.large,hr.large,hL.large,hA.large,hf,hk.eventually (eventually_ge_atTop 1),
    hg,ht,hc] with i hx hp hy hy' hv hc' hr' hl' ha' hfi hki hgi hti hci
  rw [Real.rpow_one] at hy'
  obtain ⟨hkn,hfee,_,hkx⟩ := hfi
  obtain ⟨G,hG⟩ := hgi
  obtain ⟨ht₁,ht₂⟩ := hti
  obtain ⟨σ,hu,he,hlog,hdiv⟩ := hci
  have hbounds : C i ≤ Y i ∧ R i ≤ Y i ∧ L i ≤ Y i ∧ A i ≤ Y i ∧ T i ≤ Y i := by
    unfold Y
    exact ⟨by linarith only [hr',hl',ha',ht₁],by linarith only [hc',hl',ha',ht₁],
      by linarith only [hc',hr',ha',ht₁],by linarith only [hc',hr',hl',ht₁],
      by linarith only [hc',hr',hl',ha']⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hbounds
  have hw' : 2 ≤ W i := by unfold W; linarith
  have hs : Rack.span (W i)+1 ≤ R i := le_rfl
  have hu' := make_ready hx hp hy hy' h₁ hu he hlog hdiv hw' hs h₂ hki hkx hfee hl' h₃
    hG h₄ ht₁ h₅ ht₂
  exact ⟨_,hu',show V i ≤ W i by unfold W; linarith,hkn⟩

end
end AdjacentPair.Projective.Rig

end FileOrbitRigSlow

section FileOrbitSaving

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}

def Allow (m : ℕ) (F : ℝ → ℝ) :=
  ∃ C, Fee C ∧ CenterFee m C ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b →
    rowLoss m a ≤ F b ∧ C b ≤ F b

lemma fee_allow (m : ℕ) : ∃ F, Fee F ∧ Allow m F := by
  obtain ⟨C,hc,hf⟩ := center_fee m
  refine ⟨_,(fee_rowLoss m).add hc,C,hc,hf,?_⟩
  intro a b ha hb
  have hh := ha.trans hb
  have hC := hc.one hh
  have hR := (fee_rowLoss m).one hh
  constructor
  · apply le_trans _ (le_add_of_nonneg_right (by linarith : 0 ≤ C b))
    unfold rowLoss rowPrice
    gcongr
  exact le_add_of_nonneg_left (by linarith)

theorem slow_pass (x : Gauge) {a b : ℕ → ℝ} {n : ℕ → ℕ}
    (ha : Slow x a) (hb : Slow x b) (hn : Tendsto n atTop atTop) :
    ∃ y, Slow x y ∧ ∀ᶠ i in atTop, ∃ u : Rig,
      u.Ready (x i) (y i) ∧ Pass u (x i) (a i) (b i) (n i) := by
  have hw := (ha.add hb).add (slow_const x (show (1:ℝ) ≤ 200 by norm_num))
  obtain ⟨m,hm,F,hF,hf⟩ := slow_order (P := Allow) hn hw fee_allow
  obtain ⟨W,hW,ht⟩ := slow_cutoff (X := x) hm 1800
  obtain ⟨y,hy,he⟩ := Rig.slow x (hw.add hW) hn
  refine ⟨y,hy,?_⟩
  filter_upwards [ha.large,hb.large,hf,hF.small 1 zero_lt_one,ht,he] with i h₁ h₂ hh hc ht' he'
  obtain ⟨u,r,hu,hk⟩ := he'
  obtain ⟨hs,⟨C,hC,hc',hB⟩,_,hx⟩ := hh
  obtain ⟨hw₁,hw₂⟩ := ht'
  change a i + b i + 200 + W i ≤ u.W at hu
  rw [Real.rpow_one] at hc
  have h₃ := hB (a i) (a i + b i + 200) h₁ (by linarith)
  refine ⟨u,r,by linarith,hk,m i,C,hs,hx,hC,hc',h₃.1.trans hc,h₃.2.trans hc,?_⟩
  have hx₀ := zero_le_one.trans r.large_one
  have hrpow : (x i)^(-(1800:ℝ)) = 1/(x i)^(1800:ℕ) := by
    rw [Real.rpow_neg hx₀,Real.rpow_ofNat,one_div]
  apply le_trans _ (hw₂.trans_eq hrpow)
  have h₄ := r.early
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) (by linarith)) _

lemma slow_finalPrice (x : Gauge) {a b y : ℕ → ℝ}
    (ha : Slow x a) (hb : Slow x b) (hy : Slow x y) :
    Slow x (fun i => finalPrice (a i) (b i) (y i)) :=
  hy.add ((hb.mul ((fee_axisPair.slow ((ha.add hb).add hy)).add
    ((slow_const x (by norm_num : (1:ℝ) ≤ 2)).mul (fee_forwardPrice.slow hy)))).add
      (fee_assemblyFee.slow (ha.add hy)))

theorem saving : Saving := by
  intro x A ρ k hA hr hk
  let a := fun i => A i + 32
  have ha : Slow x a := hA.add (slow_const x (by norm_num : (1:ℝ) ≤ 32))
  obtain ⟨b,hb,hg⟩ := kernel_separation ha hk 200
  obtain ⟨y,hy,hp⟩ := slow_pass x ha hb hk
  refine ⟨_,slow_finalPrice x ha hb hy,?_⟩
  filter_upwards [hA.large,hr,hg,hp] with i hi hi' h₁ h₂
  obtain ⟨g,hg'⟩ := h₁
  obtain ⟨u,r,h⟩ := h₂
  exact h.estimate r (by unfold a;linarith) (by unfold a;linarith) hi' hg' le_rfl

end Stage

end
end AdjacentPair.Projective

end FileOrbitSaving
