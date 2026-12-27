import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup045Jet
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup036RawPlane
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup037Ranges
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup043SplitTest

section zTranslate

/-! Translation preserves all degree flags and leading frames. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K R : Type} [Field K] [CommRing R] {u v s t : ℕ} {x : K}
  {p H : K[X]} {A : Arr K[X]} {D : Arr K}

def shift (a : K) := (taylorAlgHom a).toRingHom

lemma shift_apply (a : K) (p : K[X]) : shift a p=taylor a p := rfl

lemma shift_cancel (a : K) (p : K[X]) : shift (-a) (shift a p)=p := by
  rw [shift_apply,shift_apply,taylor_taylor,neg_add_cancel,taylor_zero]

lemma shift_rev (a : K) (p : K[X]) : shift a (shift (-a) p)=p := by
  rw [shift_apply,shift_apply,taylor_taylor,add_neg_cancel,taylor_zero]

lemma Pin.shift (hp : Pin u s x p) (a : K) : Pin u s x (Transfer.shift a p) := by
  rw [shift_apply,← hp.2]
  rcases hp.1 with h|h
  · simp [h,Pin]
  refine ⟨.inr (by rwa [natDegree_taylor]),?_⟩
  rcases h.eq_or_lt with he|he
  · rw [rim_eq he,rim_eq (by rw [natDegree_taylor,he] :
      (taylor a p).natDegree+s=u),leadingCoeff_taylor]
  rw [rim_lt he,rim_lt (by rw [natDegree_taylor]; exact he :
    (taylor a p).natDegree+s < u)]

lemma map_cancel (a : K) (A : Arr K[X]) : (A.map (shift a)).map (shift (-a))=A := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,shift_cancel]

lemma map_rev (a : K) (A : Arr K[X]) : (A.map (shift (-a))).map (shift a)=A := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,shift_rev]

variable [Fintype K]

lemma shift_mem_frame (a : K) (h : A ∈ framed u v s t H D) :
    A.map (shift a) ∈ framed u v s t (shift a H) D := by
  obtain ⟨he,hn,ha,hb,hc,hd⟩ := pins.mp h
  exact pins.mpr ⟨by rw [Arr.det_map,he],hn,ha.shift a,hb.shift a,hc.shift a,hd.shift a⟩

lemma shift_hecke (π : K[X] →+* R) (a : K) (u v s t : ℕ)
    (H : K[X]) (D : Arr K) (F : Vec R) :
    hecke π u v s t H D F =
    hecke (π.comp (shift (-a))) u v s t (shift a H) D F := by
  refine sum_nbij' (fun A => Arr.map A (shift a)) (fun A => Arr.map A (shift (-a)))
    (fun _ h => shift_mem_frame a h) ?_ (fun _ _ => map_cancel _ _) (fun _ _ => map_rev _ _) ?_
  · intro A h
    simpa only [shift_cancel] using shift_mem_frame (-a) h
  intro A _
  have he : (A.map (shift a)).map (π.comp (shift (-a)))=A.map π := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,shift_cancel]
  rw [op,op,he]

end DSWBlock.Transfer

end

end zTranslate

section zRepeatedLevel

/-! The local finite-place factor at a repeated linear level. -/
noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] {a : K} {H : K[X]} {ψ : K → ℂ}

def repeated (a : K) := (X-C a)^2

lemma repeated_monic (a : K) : (repeated a).Monic := (monic_X_sub_C a).pow _

lemma repeated_degree (a : K) : (repeated a).natDegree=2 := by
  rw [repeated,natDegree_pow,natDegree_X_sub_C,mul_one]

lemma repeat_eval (hc : IsCoprime (repeated a) H) : eval 0 (shift a (-H)) ≠ 0 := by
  rw [shift_apply,taylor_eval,zero_add,eval_neg,neg_ne_zero]
  intro he
  obtain ⟨x,y,e⟩ := hc
  have h := congrArg (eval a) e
  simp [repeated,he] at h

variable [Fintype K]

lemma repeat_jets (a : K) [Fintype (AdjoinRoot (repeated a))] :
    Jets ((mk (repeated a)).comp (shift (-a))) := by
  let π := mk (repeated a)
  let σ := π.comp (shift (-a))
  have he : σ X * σ X = 0 := by
    have h : σ X = π (X-C a) := by
      simp [σ,shift_apply,taylor_X,sub_eq_add_neg]
    rw [h,← map_mul,← sq]
    exact mk_self
  refine ⟨he,(Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩⟩
  · intro x
    obtain ⟨p,rfl⟩ := mk_surjective x
    let y := shift a p
    exact ⟨(eval 0 y,eval 0 y.divX),
      (represent_sq he y).symm.trans (congrArg π (shift_cancel a p))⟩
  rw [Fintype.card_prod,← Fintype.card_congr (residueEquiv (repeated_monic a).ne_zero),
    Fintype.card_coe,CuspWindow.count,repeated_degree,sq]

theorem repeated_local (Q : Quad K) (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hc : IsCoprime (repeated a) H) (s : ℕ) :
    FiniteBound (repeated a) s H (cost Q (H.natDegree+s+1) (shift a (-H)) * planeCost K) := by
  intro _ u v hv D F hf ht
  rw [shift_hecke _ a]
  have he := jet_norm Q ho hψ (repeat_jets a) (repeat_eval hc) s u v hv D F hf ht
  rwa [show (shift a (-H)).natDegree=H.natDegree by
    rw [shift_apply,natDegree_taylor,natDegree_neg]] at he

end DSWBlock.Transfer

end

end zRepeatedLevel

section zLocalBudget

/-! Uniform divisor budgets in the two fields. -/
noncomputable section
open Polynomial Finset
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {δ : ℝ}

lemma both_fields (Q : Quad K) (ho : Odd (Fintype.card K)) (hd : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H : K[X], H ≠ 0 →
      max ((divs H).card:ℝ) (Q.weight H) ≤
        C*(Fintype.card K:ℝ)^(δ*H.natDegree) := by
  obtain ⟨A,hA,ha⟩ := budget ho hd
  obtain ⟨B,hB,hb⟩ := budget (Q.odd ho) (half_pos hd)
  refine ⟨1+A+B,by linarith,fun H hn => max_le ?_ ?_⟩
  · refine (ha H hn).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply (hb (H.map Q.σ) (Polynomial.map_ne_zero hn)).trans
  rw [Q.count,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
  apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
  refine Real.rpow_le_rpow_of_exponent_le (q_ge_one K) ?_
  have he : ((H.map Q.σ).natDegree:ℝ) ≤ H.natDegree := by exact_mod_cast natDegree_map_le
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he hd.le]

lemma cost_budget (Q : Quad K) (ho : Odd (Fintype.card K)) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : K[X]) (n d : ℕ), H ≠ 0 → H.natDegree ≤ 5*d → n ≤ 5*d →
      cost Q n H ≤ C * (Fintype.card K:ℝ)^(δ*d) := by
  have he : 0 < δ/10 := by linarith
  obtain ⟨A,hA,ha⟩ := both_fields Q ho he
  let q := (Fintype.card K:ℝ)
  let B := (Fintype.card (Arr K):ℝ)
  have hp : 0 < A := zero_lt_one.trans_le hA
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨(2+4*B)*A^2,by positivity,?_⟩
  intro H n d hn hdg hnd
  let Z := q^(δ/2*(d:ℝ))
  let U := A*Z
  have hq : 1 ≤ q := q_ge_one K
  have hZ : 1 ≤ Z := Real.one_le_rpow hq (by positivity)
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hA hZ
  have hu : 0 ≤ U := zero_le_one.trans hU
  have hv (P : K[X]) (h : P ≠ 0) (h' : P.natDegree ≤ 5*d) :
      max ((divs P).card:ℝ) (Q.weight P) ≤ U := by
    refine (ha _ h).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    refine Real.rpow_le_rpow_of_exponent_le hq ?_
    have h₀ : (P.natDegree:ℝ) ≤ 5*d := by exact_mod_cast h'
    linarith only [mul_le_mul_of_nonneg_left h₀ he.le]
  have hn' : (n:ℝ)+1 ≤ U := by
    rw [← Nat.cast_add_one]
    apply le_trans (Nat.cast_le.mpr (degree_loss K n))
    exact (le_max_left _ _).trans
      (hv _ (monic_X_pow n).ne_zero (by rwa [natDegree_X_pow]))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hv H hn hdg)
  have hsq : U ≤ U^2 := by nlinarith
  have heq : Z^2=q^(δ*d) := by
    unfold Z
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hq)]
    push_cast
    ring_nf
  unfold cost sieveCost
  calc
    _ ≤ U^2+U*U+4*B*U^2 := by
      exact add_le_add (add_le_add (hU.trans hsq)
        (mul_le_mul h₁ hn' (by positivity) hu))
        (mul_le_mul_of_nonneg_left (h₂.trans hsq) (by positivity))
    _ = _ := by
      change _ = (2+4*B)*A^2*q^(δ*d)
      rw [← heq]
      unfold U
      ring

end DSWBlock.Transfer

end

end zLocalBudget

section zRepeatedBlock

/-! The short-block inequality without any additional hypothesis on the
twist, for the square of any monic linear polynomial. -/
noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] [Fintype K] {H : K[X]} {a : K}
  {ψ : K → ℂ} {δ ε : ℝ}

lemma repeated_ready (ho : Odd (Fintype.card K)) (hψ : Good ψ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : K) (H : K[X]) (i j d : ℕ),
      H ≠ 0 → IsCoprime (repeated a) H → 2 ≤ d → H.natDegree ≤ 2*d →
      LocalReady (repeated a) H i j (localRate A δ H d) := by
  obtain ⟨Q⟩ := quad_exists ho
  obtain ⟨B,hB,hb⟩ := cost_budget Q ho hδ
  have hp := plane_cost_nonneg K
  refine ⟨B*(1+planeCost K),by positivity,?_⟩
  intro a H i j d hn hH hd hh b hbd _
  obtain ⟨hm,hb'⟩ := (divs_mem hn).mp hbd
  obtain ⟨hn',hg,_⟩ := quotient_short hn hbd
  let s := (repeated a).natDegree-j
  refine Or.inr (Plane.FiniteBound.mono
    (repeated_local Q ho hψ (coprime_quotient hH hm.ne_zero hb') s) ?_)
  have he : (shift a (-(H/b))).natDegree = (H/b).natDegree := by
    rw [shift_apply,natDegree_taylor,natDegree_neg]
  have ht : shift a (-(H/b)) ≠ 0 := by
    rw [shift_apply,Ne,taylor_eq_zero,neg_eq_zero]
    exact hn'
  have hs : s ≤ 2 := by unfold s; rw [repeated_degree]; omega
  have hl : (1:ℝ) ≤ (divs H).card :=
    by exact_mod_cast card_pos.mpr (show (divs H).Nonempty from ⟨b,hbd⟩)
  refine (mul_le_mul_of_nonneg_right (hb _ _ d ht (by omega) (by omega)) hp).trans ?_
  rw [localRate,mul_right_comm B]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB.le).trans
    (le_mul_of_one_le_right (by positivity) hl)

theorem block_repeated (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : K) (H : K[X]) (i j d : ℕ),
      H ≠ 0 → IsCoprime (repeated a) H → i ≤ 2 → j ≤ 2 → 2 ≤ d →
      i+j+H.natDegree ≤ 2*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ (repeated a) H j d f) ≤
        C * (Fintype.card K:ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := repeated_ready ho hψ (half_pos hε)
  obtain ⟨B,hB,hb⟩ := block_local hψ ho hA hε (half_lt_self hε)
  refine ⟨B,hB,?_⟩
  intro a H i j d hn hc hi hj hd hh
  have hm := repeated_monic a
  have hr := repeated_degree a
  exact hb _ _ _ _ _ hm (level_gap_two hm hr) hn hc (by omega) (by omega)
    (by omega) hh (ha a H i j d hn hc hd (by omega))

end DSWBlock.Transfer

end

end zRepeatedBlock

section zRepeatedRange

/-! Uniform short-block conclusion also for every nonsquarefree quadratic
level. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] {Q : K[X]}

lemma repeated_form (hm : Q.Monic) (hr : Q.natDegree=2) (hs : ¬Squarefree Q) :
    ∃ a, Q = Transfer.repeated a := by
  unfold Squarefree at hs
  push Not at hs
  obtain ⟨p,hp,hn⟩ := hs
  have hz : p ≠ 0 := fun h => hm.ne_zero (by simpa [h] using hp)
  have hd := natDegree_le_of_dvd hp hm.ne_zero
  rw [natDegree_mul hz hz,hr] at hd
  have hpos : p.natDegree ≠ 0 := fun h => hn ((isUnit_iff_degree_eq_zero).mpr
    (by rw [degree_eq_natDegree hz,h,Nat.cast_zero]))
  obtain ⟨x,hx⟩ := exists_root_of_natDegree_eq_one (show p.natDegree=1 by omega)
  have hh := dvd_iff_isRoot.mpr hx
  refine ⟨x,eq_of_monic_of_dvd_of_natDegree_le (Transfer.repeated_monic x) hm ?_ ?_⟩
  · rw [Transfer.repeated,sq]
    exact dvd_trans (mul_dvd_mul hh hh) hp
  rw [Transfer.repeated_degree,hr]

variable [Fintype K] {ψ : K → ℂ}

theorem extended_ranges (hψ : Good ψ) (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r →
      H ≠ 0 → IsCoprime Q H → 1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
      (Covered ε r i j d ∨ r=2 ∧ ¬Squarefree Q) → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := ranges hψ ho hε
  obtain ⟨B,_,hb⟩ := Transfer.block_repeated hψ ho hε
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  intro Q H r i j d hQ hr hn hH hi₀ hi hj hd he hc f
  rcases hc with hc|⟨rfl',hs⟩
  · exact (ha Q H r i j d hQ hr hn hH hi₀ hi hj hd he hc f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (mass_nonneg _ _))
  obtain ⟨a,rfl⟩ := repeated_form hQ (hr.trans rfl') hs
  exact (hb a H i j d hn hH (by omega) (by omega) (by omega) he f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (mass_nonneg _ _))

end DSWBlock

end

end zRepeatedRange

section zSplitBlock

/-! The desired uniform estimate for every split quadratic level and
every split coprime determinant, allowing all factor multiplicities. -/
noncomputable section
open Polynomial Finset AdjoinRoot CuspWindow
open scoped Classical
namespace DSWBlock
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q H P : K[X]} {ψ : K → ℂ} {ε : ℝ}

theorem prime_split [Fintype (AdjoinRoot Q)] (ho : Odd (Fintype.card K))
    (hm : Q.Monic) (hr : Q.natDegree=2) (hs : Q.Splits) (hf : Squarefree Q)
    (hp : P.natDegree=1) (hi : Irreducible P) (hP : P.Monic) (hc : IsCoprime Q P) :
    PrimeBound (mk Q) P := by
  obtain ⟨S⟩ := twoRoots hm hr hs hf hp hc
  have he := cover_mk hm.ne_zero
  rw [hr] at he
  exact (S.test ho (unit_mk hc) hp hP).prime he hi hP (unit_mk hc)

lemma tame_split (ho : Odd (Fintype.card K)) (hm : Q.Monic) (hr : Q.natDegree=2)
    (hs : Q.Splits) (hf : Squarefree Q) (hn : H ≠ 0) (hc : IsCoprime Q H) (hH : H.Splits) :
    TameAt Q H := by
  intro _ P hd hi hP
  have hp := (hH.of_dvd hn hd).natDegree_eq_one_of_irreducible hi
  obtain ⟨A,rfl⟩ := hd
  exact prime_split ho hm hr hs hf hp hi hP hc.of_mul_right_left

theorem block_split_quadratic (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → Q.natDegree=2 →
      Q.Splits → H.Splits → H ≠ 0 → IsCoprime Q H → i ≤ 2 → j ≤ 2 → 2 ≤ d →
      i+j+H.natDegree ≤ 2*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        C*(Fintype.card K:ℝ)^(2*(1+ε)*d)*mass (V K j) f := by
  obtain ⟨C,hC,hc⟩ := block_prime hψ ho hε
  obtain ⟨B,_,hb⟩ := block_repeated hψ ho hε
  refine ⟨max C B,lt_max_of_lt_left hC,?_⟩
  intro Q H i j d hm hr hs hH hn hu hi hj hd he f
  by_cases hf : Squarefree Q
  · have ht : TameAt Q H := tame_split ho hm hr hs hf hn hu hH
    exact (hc Q H i j d hm (level_gap_two hm hr) hn hu (by omega) (by omega) (by omega)
      he ht f).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (mass_nonneg _ _))
  obtain ⟨a,rfl⟩ := repeated_form hm hr hf
  exact (hb a H i j d hn hu hi hj hd he f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (mass_nonneg _ _))

end DSWBlock

end

end zSplitBlock

section zFieldPrime

/-! All squarefree quadratic levels at every coprime linear prime. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q H P : K[X]}

omit [Fintype K] in
lemma irred_quadratic (hm : Q.Monic) (hr : Q.natDegree=2) (hs : ¬Q.Splits) : Irreducible Q := by
  have hn : Q ≠ 1 := by intro h; simp [h] at hr
  rw [hm.irreducible_iff_natDegree']
  refine ⟨hn,?_⟩
  intro f g hf hg h e
  rw [Finset.mem_Ioc,hr] at e
  have he := (natDegree_mul hf.ne_zero hg.ne_zero).symm.trans ((congrArg natDegree h).trans hr)
  apply hs
  rw [← h]
  exact (Splits.of_natDegree_le_one (by omega)).mul (Splits.of_natDegree_le_one (by omega))

theorem prime_field [Fintype (AdjoinRoot Q)] (ho : Odd (Fintype.card K))
    (hm : Q.Monic) (hr : Q.natDegree=2) (hs : ¬Q.Splits) (hp : P.natDegree=1)
    (hi : Irreducible P) (hP : P.Monic) (hc : IsCoprime Q P) :
    PrimeBound (mk Q) P := by
  let _ : Fact (Irreducible Q) := ⟨irred_quadratic hm hr hs⟩
  let _ : Module.Finite K (AdjoinRoot Q) := hm.finite_adjoinRoot
  have hd : Hyper.DegreeTwo K (AdjoinRoot Q) := finrank_quotient_span_eq_natDegree.trans hr
  have hn : Hyper.bar K (AdjoinRoot Q) (mk Q P) ≠ mk Q P := by
    intro h
    obtain ⟨a,ha⟩ := (Hyper.fixed_iff _).mp h
    change mk Q (C a)=mk Q P at ha
    have hx : C a ∈ V K Q.natDegree := mem_iff.mpr (.inr (by simp [hr]))
    have hy : P ∈ V K Q.natDegree := mem_iff.mpr (.inr (by omega))
    have eq := (dvd_sub_iff hm.ne_zero hx hy).mp (mk_eq_mk.mp ha)
    have hz := congrArg natDegree eq
    simp [hp] at hz
  have hb : Hyper.bar K (AdjoinRoot Q) (mk Q P)⁻¹ ≠ (mk Q P)⁻¹ := by
    rw [map_inv₀,Ne,inv_inj]
    exact hn
  let S : FieldData (mk Q) P := ⟨⟨hd,_,hb⟩,fun _ => rfl,rfl⟩
  have he := cover_mk hm.ne_zero
  rw [hr] at he
  exact (S.test ho (unit_mk hc) hp hP).prime he hi hP (unit_mk hc)

theorem prime_quadratic [Fintype (AdjoinRoot Q)] (ho : Odd (Fintype.card K))
    (hm : Q.Monic) (hr : Q.natDegree=2) (hf : Squarefree Q) (hp : P.natDegree=1)
    (hi : Irreducible P) (hP : P.Monic) (hc : IsCoprime Q P) :
    PrimeBound (mk Q) P := by
  by_cases hs : Q.Splits
  · exact prime_split ho hm hr hs hf hp hi hP hc
  exact prime_field ho hm hr hs hp hi hP hc

lemma tame_quadratic (ho : Odd (Fintype.card K)) (hm : Q.Monic) (hr : Q.natDegree=2)
    (hf : Squarefree Q) (hn : H ≠ 0) (hc : IsCoprime Q H) (hH : H.Splits) :
    TameAt Q H := by
  intro _ P hd hi hP
  have hp := (hH.of_dvd hn hd).natDegree_eq_one_of_irreducible hi
  obtain ⟨A,rfl⟩ := hd
  exact prime_quadratic ho hm hr hf hp hi hP hc.of_mul_right_left

end DSWBlock

end

end zFieldPrime

section zFieldBlock

/-! The short-block conclusion for every quadratic level and every
split determinant, combined with the repeated and elementary ranges. -/
noncomputable section
open Polynomial Finset AdjoinRoot CuspWindow
open scoped Classical
namespace DSWBlock
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q H P : K[X]} {ψ : K → ℂ} {ε : ℝ}

theorem block_quadratic_split (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → Q.natDegree=2 →
      H.Splits → H ≠ 0 → IsCoprime Q H → i ≤ 2 → j ≤ 2 → 2 ≤ d →
      i+j+H.natDegree ≤ 2*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        C*(Fintype.card K:ℝ)^(2*(1+ε)*d)*mass (V K j) f := by
  obtain ⟨C,hC,hc⟩ := block_prime hψ ho hε
  obtain ⟨B,_,hb⟩ := block_repeated hψ ho hε
  refine ⟨max C B,lt_max_of_lt_left hC,?_⟩
  intro Q H i j d hm hr hH hn hu hi hj hd he f
  by_cases hf : Squarefree Q
  · have ht : TameAt Q H := tame_quadratic ho hm hr hf hn hu hH
    exact (hc Q H i j d hm (level_gap_two hm hr) hn hu (by omega) (by omega) (by omega)
      he ht f).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (mass_nonneg _ _))
  obtain ⟨a,rfl⟩ := repeated_form hm hr hf
  exact (hb a H i j d hn hu hi hj hd he f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (mass_nonneg _ _))

theorem quadratic_ranges (hψ : Good ψ) (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r →
      H ≠ 0 → IsCoprime Q H → 1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
      (Covered ε r i j d ∨ r=2 ∧ (¬Squarefree Q ∨ H.Splits)) → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := extended_ranges hψ ho hε
  obtain ⟨B,_,hb⟩ := block_quadratic_split hψ ho hε
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  intro Q H r i j d hQ hr hn hH hi₀ hi hj hd he hc f
  by_cases h : Covered ε r i j d ∨ r=2 ∧ ¬Squarefree Q
  · exact (ha Q H r i j d hQ hr hn hH hi₀ hi hj hd he h f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (mass_nonneg _ _))
  obtain ⟨hr₂,hf⟩ : r=2 ∧ H.Splits := by tauto
  exact (hb Q H i j d hQ (hr.trans hr₂) hf hn hH (by omega) (by omega) (by omega) he f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (mass_nonneg _ _))

end DSWBlock

end

end zFieldBlock

section zResidual

/-! Separate the uncontrolled portion of a determinant. Its degree cannot increase on passing to a divisor. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K} {F : Vec R}

def PartialAt (π : K[X] →+* R) (H : K[X]) (b : ℕ) :=
  ∃ G B : K[X], H=G*B ∧ Tame π G ∧ B.natDegree ≤ b

lemma PartialAt.dvd (h : PartialAt π H b) (hn : H ≠ 0) (hd : J ∣ H) : PartialAt π J b := by
  obtain ⟨G,B,rfl,ht,hb⟩ := h
  obtain ⟨U,V,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  exact ⟨U,V,he,ht.dvd hu,(natDegree_le_of_dvd hv (right_ne_zero_of_mul hn)).trans hb⟩

lemma PartialAt.neg (h : PartialAt π H b) : PartialAt π (-H) b := by
  obtain ⟨G,B,rfl,ht,hb⟩ := h
  exact ⟨G,-B,by simp,ht,by rwa [natDegree_neg]⟩

lemma PartialAt.peel (h : PartialAt π H b) (hn : H ≠ 0) (hl : b < H.natDegree) :
    ∃ (P J : K[X]) (m : ℕ), Irreducible P ∧ P.Monic ∧ J ≠ 0 ∧
      ¬P ∣ J ∧ 0 < m ∧ J.natDegree < H.natDegree ∧ H = J*P^m ∧ PrimeBound π P := by
  obtain ⟨G,B,he,ht,hb⟩ := h
  have hg : G ≠ 0 := left_ne_zero_of_mul (he ▸ hn : G*B ≠ 0)
  have hu : ¬IsUnit G := by
    intro h
    rw [he,natDegree_mul hg (right_ne_zero_of_mul (he ▸ hn : G*B ≠ 0)),
      natDegree_eq_zero_of_isUnit h,zero_add] at hl
    omega
  obtain ⟨P,A,k,hp,hm,_,_,hk,hkdeg,ha⟩ := split_power hg hu
  have hd : P ∣ G := by rw [ha]; exact dvd_mul_of_dvd_right (dvd_pow_self P hk.ne') A
  have hd' : P ∣ H := by rw [he]; exact hd.mul_right B
  obtain ⟨J,hj,hx⟩ := (hp.prime.finiteMultiplicity_iff_ne_zero.mpr hn).exists_eq_pow_mul_and_not_dvd
  let m := multiplicity P H
  have hw : H=J*P^m := hj.trans (mul_comm _ _)
  have hmo : 0 < m := by
    by_contra! ht
    have h₀ : m=0 := by omega
    rw [hw,h₀,pow_zero,mul_one] at hd'
    exact hx hd'
  have hv : J ≠ 0 := by rintro rfl; exact hn (by rw [hw,zero_mul])
  have hdg : 0 < P.natDegree := by
    have h := (natDegree_mul (left_ne_zero_of_mul (ha ▸ hg : A*P^k ≠ 0))
      (pow_ne_zero k hp.ne_zero)).symm
    by_contra! h₀
    rw [natDegree_pow,show P.natDegree=0 by omega,mul_zero,add_zero,← ha] at h
    exact (show A.natDegree < G.natDegree by assumption).ne h
  refine ⟨P,J,m,hp,hm,hv,hx,hmo,?_,hw,ht P hd hp hm⟩
  rw [hw,natDegree_mul hv (pow_ne_zero m hp.ne_zero),natDegree_pow]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hmo hdg)

end DSWBlock.Plane

end

end zResidual

section zPinResidual

/-! The height of a single input absorbs part of the degree in the elementary determinant bound. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K} {F : Vec R}

lemma volume_le_one (K : Type) [Field K] [Fintype K] (s : ℕ) :
    volume K s * (Fintype.card K:ℝ)^s ≤ 1 := by
  rw [← heightScale_sq]
  exact volume_scale K s

omit [CommRing R] in
lemma residual_scale (hs : s<n) (hm : H.natDegree ≤ s+2*m)
    (he : H.natDegree+t=s+2*drift t s H) (D : Arr K) (F : Vec R) :
    volume K s * ((Fintype.card K:ℝ)^(s+drift t s H+3+(drift t s H-t))*‖F‖) ≤
      (Fintype.card K:ℝ)^(3+m) * rootSize H * normN n (pin s D F) * heightScale K t := by
  let q := (Fintype.card K:ℝ)
  have hq := q_ge_one K
  have hv := volume_pos K s
  have hp := heightScale_pos K t
  have hr := rootSize_pos H
  have hx := normN_pos n (pin s D F)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,pin_norm hs,rootSize_sq,heightScale_sq]
  have hb : (q^(s+drift t s H+3+(drift t s H-t)))^2 ≤
      q^s*(q^(3+m))^2*q^H.natDegree*q^t := by
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hq (by omega)
  calc
    _ ≤ volume K s^2 * ((q^s*(q^(3+m))^2*q^H.natDegree*q^t)*‖F‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) (sq_nonneg _)
    _ = (volume K s*q^s)*((q^(3+m))^2*q^H.natDegree*(volume K s*‖F‖^2)*q^t) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by unfold q; positivity) (volume_le_one K s)

omit [Fintype R] in
lemma pin_general (π : K[X] →+* R) (H : K[X]) (s t : ℕ) (D E : Arr K) (F : Vec R) :
    move π H (pin s D F) t E=volume K s • along π H (pin s D F) t s E := by
  rw [(pin_stops s D F).truncate π,sum_eq_single_of_mem s (mem_range.mpr (Nat.lt_succ_self _))]
  exact fun u _ hn => by simp [along,pin,hn]

lemma pin_along (hn : H ≠ 0) (hu : IsUnit (π H)) (s t : ℕ) (D E : Arr K) (F : Vec R) :
    ‖along π H (pin s D F) t s E‖ ≤ (Fintype.card K:ℝ)^(s+drift t s H+3+(drift t s H-t))*
      (divs H).card*‖F‖ := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (bases_card (Nat.le_add_left (drift t s H) s) t hn)
  rw [Nat.cast_mul,Nat.cast_pow] at h
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h (norm_nonneg F))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun B hB => ?_
  rw [op_norm π (by rwa [link_det hB])]
  unfold pin
  split_ifs <;> simp

end DSWBlock.Plane

end

end zPinResidual

section zPartialNorm

/-! Peel all prime powers with a sharp bound before paying the elementary loss once. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K} {F : Vec R}

def pinCost (K : Type) [Fintype K] (n m : ℕ) :=
  ((n:ℝ)*Fintype.card (Arr K)+1)*(Fintype.card K:ℝ)^(3+m)

lemma pinCost_pos (K : Type) [Field K] [Fintype K] (n m : ℕ) : 0 < pinCost K n m := by
  unfold pinCost
  positivity

lemma pin_cheap (hs : s<n) (hm : H.natDegree ≤ s+2*m) (hh : H ≠ 0) (hu : IsUnit (π H))
    (D : Arr K) (F : Vec R) :
    normN n (move π H (pin s D F)) ≤
      pinCost K n m * ((divs H).card*rootSize H*normN n (pin s D F)) := by
  have hr := rootSize_pos H
  have hx := normN_pos n (pin s D F)
  rw [pinCost,mul_assoc]
  apply AtScale.norm _ (by positivity)
  intro t E
  rw [pin_general,norm_smul,Real.norm_eq_abs,abs_of_pos (volume_pos K s)]
  by_cases he : (links t s H).Nonempty
  · obtain ⟨B,hB⟩ := he
    refine (mul_le_mul_of_nonneg_left (pin_along hh hu s t D E F) (volume_pos K s).le).trans ?_
    have hb := mul_le_mul_of_nonneg_left (residual_scale hs hm (link_deg hB).1 D F)
      (Nat.cast_nonneg (α:=ℝ) (divs H).card)
    linear_combination hb
  rw [along,not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero,mul_zero]
  have := heightScale_pos K t
  positivity

lemma partial_norm (ht : PartialAt π H (s+2*m)) (hh : H ≠ 0) (hu : IsUnit (π H))
    (hf : Regular F) (hz : total F=0) (D : Arr K) (hn : s+1+H.natDegree ≤ n) :
    normN n (move π H (pin s D F)) ≤
      pinCost K n m * ((divs H).card*rootSize H*normN n (pin s D F)) := by
  induction H using (measure (fun a : K[X] => a.natDegree)).wf.induction with
  | h H ih =>
    by_cases hs : H.natDegree ≤ s+2*m
    · exact pin_cheap (by omega) hs hh hu D F
    obtain ⟨P,J,k,hp,hm,hj,hx,hmo,hdeg,he,hb⟩ := ht.peel hh (by omega)
    have hv : IsUnit (π J) ∧ IsUnit (π P) := by
      rwa [he,map_mul,map_pow,IsUnit.mul_iff,isUnit_pow_iff hmo.ne'] at hu
    have hd : J ∣ H := by rw [he]; exact dvd_mul_right _ _
    have hi := ih J hdeg (ht.dvd hh hd) hj hv.1 (by omega)
    rw [he] at hn ⊢
    refine (move_power_bound hp hm hv.2 hb hj hx hv.1
      (pin_clean hf hz s D) (pin_stops s D F) hn).trans ?_
    have hr := rootSize_pos P
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    have h₀ := mul_le_mul_of_nonneg_right (power_combine hm hj hx k) (normN_pos n (pin s D F))
    have h₁ := mul_le_mul_of_nonneg_left h₀ (pinCost_pos K n m).le
    linear_combination h₁

end DSWBlock.Plane

end

end zPartialNorm

section zPartialCap

/-! Use the transpose for a prescribed source height. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K} {F : Vec R}

def sliceOp (π : K[X] →+* R) (H : K[X]) (s t : ℕ) (D : Arr K) (F : Vec R) :=
  hecke π (t+drift s t H) (drift s t H) s 0 H D F

lemma slice_adj (hu : IsUnit (π H)) (s t : ℕ) (D : Arr K) (F : Vec R) {G : Vec R}
    (hg : Regular G) :
    ⟪sliceOp π H s t D F,G⟫_ℝ=⟪F,sliceOp π H t s D.adj G⟫_ℝ := by
  simp only [sliceOp,hecke,sum_inner,inner_sum]
  have ht {M : Arr K[X]} : M ∈ framed (t+drift s t H) (drift s t H) s 0 H D ↔
      M ∈ links s t H ∧ face s t H M=D := mem_filter
  have hs {M : Arr K[X]} : M ∈ framed (s+drift t s H) (drift t s H) t 0 H D.adj ↔
      M ∈ links t s H ∧ face t s H M=D.adj := mem_filter
  refine sum_nbij' Arr.adj Arr.adj ?_ ?_ (fun M _ => Arr.adj_adj M)
    (fun M _ => Arr.adj_adj M) ?_
  · intro M hM
    obtain ⟨ha,hb⟩ := ht.mp hM
    exact hs.mpr ⟨link_adj ha,by rw [face_adj ha,hb]⟩
  · intro M hM
    obtain ⟨ha,hb⟩ := hs.mp hM
    exact ht.mpr ⟨link_adj ha,by rw [face_adj ha,hb,Arr.adj_adj]⟩
  intro M hM
  exact op_real π (by rwa [link_det (ht.mp hM).1]) _ hg.scale

lemma slice_dual (hu : IsUnit (π H)) (hf : Regular F) (hz : total F=0)
    {A : ℝ} (s t : ℕ) (D : Arr K)
    (h : ∀ G, Regular G → total G=0 → ‖sliceOp π H t s D.adj G‖ ≤ A*‖G‖) :
    ‖sliceOp π H s t D F‖ ≤ A*‖F‖ := by
  let G := sliceOp π H s t D F
  have hg : Regular G := Regular.sum fun M _ => hf.op π M
  have ht : total G=0 := by
    unfold G sliceOp hecke
    rw [map_sum]
    refine sum_eq_zero fun M hM => ?_
    rw [total_op π (by rwa [(mem_bases.mp (mem_filter.mp hM).1).1]),hz]
  have he : ‖G‖^2 ≤ ‖F‖*(A*‖G‖) := by
    rw [← real_inner_self_eq_norm_sq]
    refine (slice_adj hu s t D F hg).le.trans ?_
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h G hg ht) (norm_nonneg _))
  by_cases hx : ‖G‖=0
  · have hb := h F hf hz
    exact hx.le.trans ((norm_nonneg _).trans hb)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg G) (Ne.symm hx))
  linear_combination he

theorem partial_cap (ht : PartialAt π H (s+2*m)) (hh : H ≠ 0) (hu : IsUnit (π H))
    (hn : 2*(s+H.natDegree)+1 ≤ n) :
    LocalCap π s 0 H ((Fintype.card K:ℝ)^3 * (pinCost K n m*(divs H).card)) := by
  intro u v hv D F hf hf₀
  by_cases he : (framed u v s 0 H D).Nonempty
  · obtain ⟨B,hB⟩ := he
    obtain ⟨hd,hg⟩ := mem_bases.mp (mem_filter.mp hB).1
    have hs := hg.deg.2
    rw [hd,add_zero] at hs
    have he' : drift s (u-v) H = v := by unfold drift; omega
    have hb : B ∈ links s (u-v) H := by rw [links,he',Nat.sub_add_cancel hv]; exact (mem_filter.mp hB).1
    have hlt := (link_deg hb).2.2.1
    have hw : hecke π u v s 0 H D F=sliceOp π H s (u-v) D F := by
      rw [sliceOp,he',Nat.sub_add_cancel hv]
    rw [hw]
    refine slice_dual hu hf hf₀ s (u-v) D (fun G hG hG₀ => ?_)
    have g := partial_norm ht hh hu hG hG₀ D.adj (n:=n) (by omega)
    rw [← mul_assoc,← mul_assoc] at g
    have hl := (normN_eval (move π H (pin s D.adj G)) (show u-v<n by omega) 1).trans
      (pow_le_pow_left₀ (normN_pos _ _) g 2)
    rw [pin_at,norm_smul,Real.norm_eq_abs,abs_of_pos (volume_pos K s),mul_pow _ (normN n _),
      pin_norm (show s<n by omega)] at hl
    exact unweight (mul_nonneg (pinCost_pos K n m).le (by positivity))
      (norm_nonneg G) (by omega) hl
  rw [hecke,not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
  have := pinCost_pos K n m
  positivity

end DSWBlock.Plane

end

end zPartialCap

section zPartialReady

/-! Use whichever of the two window lengths gives the larger height for the residual. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
open Plane
variable {K : Type} [Field K] [Fintype K] {Q H G B : K[X]} {ψ : K → ℂ}
  {i j d s m : ℕ} {ε δ N : ℝ}

def allowance (Q : K[X]) (i j : ℕ) : ℕ := max (Q.natDegree-i) (Q.natDegree-j)

def partialRate (H : K[X]) (d m : ℕ) :=
  (Fintype.card K:ℝ)^3*(pinCost K (6*d+1) m*(divs H).card)

lemma partial_finite (h : H=G*B) (ht : TameAt Q G) (hm : B.natDegree ≤ s+2*m)
    (hh : H ≠ 0) (hc : IsCoprime Q H) (hb : H.natDegree ≤ 2*d) (hs : s ≤ d)
    {b : K[X]} (hd : b ∈ divs H) :
    FiniteBound Q s (H/b) (partialRate H d m) := by
  intro _
  obtain ⟨hb₀,hdv⟩ := (divs_mem hh).mp hd
  obtain ⟨hn,hq,hc'⟩ := quotient_short hh hd
  have hu := unit_mk (coprime_quotient hc hb₀.ne_zero hdv).neg_right
  have hx : PartialAt (mk Q) H (s+2*m) := ⟨G,B,h,ht,hm⟩
  have hz : H/b ∣ H := ⟨b,by rw [mul_comm,EuclideanDomain.mul_div_cancel' hb₀.ne_zero hdv]⟩
  have hw := partial_cap (n:=6*d+1) (hx.dvd hh hz).neg (neg_ne_zero.mpr hn) hu
    (by rw [natDegree_neg]; omega)
  rw [divs_neg hn] at hw
  intro u v hv D F hf hf₀
  refine (hw u v hv D F hf hf₀).trans ?_
  have := pinCost_pos K (6*d+1) m
  unfold partialRate
  have he : (divs (H/b)).card ≤ (divs H).card := card_le_card hc'
  gcongr

lemma partial_ready (h : H=G*B) (ht : TameAt Q G) (hm : B.natDegree ≤ allowance Q i j+2*m)
    (hh : H ≠ 0) (hc : IsCoprime Q H) (hb : H.natDegree ≤ 2*d) (hs : Q.natDegree ≤ d) :
    LocalReady Q H i j (partialRate H d m) := by
  intro b hd _
  unfold allowance at hm
  rcases le_total (Q.natDegree-j) (Q.natDegree-i) with hl|hl
  · left
    exact partial_finite h ht (by omega) hh hc hb (by omega) hd
  right
  exact partial_finite h ht (by omega) hh hc hb (by omega) hd

end DSWBlock

end

end zPartialReady

section zPartialLoss

/-! Absorb the height truncation and the residual cost with any positive exponent margin. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
open Plane
variable {K : Type} [Field K] [Fintype K] {Q H G B : K[X]} {ψ : K → ℂ}
  {i j d s m : ℕ} {ε δ N : ℝ}

lemma residual_loss (ho : Odd (Fintype.card K)) (hδ : δ<ε) (N : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ d m : ℕ, (m:ℝ) ≤ (N+1)/2+δ*d →
      (Fintype.card K:ℝ)^3*pinCost K (6*d+1) m ≤ A*(Fintype.card K:ℝ)^(ε*d) := by
  let q := (Fintype.card K:ℝ)
  let L := (Fintype.card (Arr K):ℝ)
  have hq := zero_lt_one.trans_le (q_ge_one K)
  have hl : 0 ≤ L := Nat.cast_nonneg _
  obtain ⟨C,hC,hc⟩ := budget ho (sub_pos.mpr hδ)
  refine ⟨(6*L+1)*C*q^(6+(N+1)/2),by unfold q; positivity,?_⟩
  intro d m hm
  have he := (Nat.cast_le (α:=ℝ) |>.mpr (degree_loss K d)).trans
    (hc _ (monic_X_pow _).ne_zero)
  rw [natDegree_X_pow,Nat.cast_add,Nat.cast_one] at he
  calc
    _ = ((↑(6*d+1):ℝ)*L+1)*q^((6:ℝ)+m) := by
      rw [Real.rpow_add hq,Real.rpow_natCast,show q^(6:ℝ)=q^(6:ℕ) by norm_cast]
      unfold pinCost L q
      ring
    _ ≤ (6*L+1)*(C*q^((ε-δ)*d))*q^((6:ℝ)+m) := by
      apply mul_le_mul_of_nonneg_right _ (by unfold q; positivity)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 6*L+1))
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) d]
    _ ≤ _ := by
      rw [← mul_assoc,mul_assoc ((6*L+1)*C),← Real.rpow_add hq,
        mul_assoc ((6*L+1)*C),← Real.rpow_add hq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (q_ge_one K)
        (by linarith)) (by positivity)

omit [Fintype K] in
lemma residual_index (hN : 0 ≤ N) (hδ : 0 ≤ δ)
    (hb : (B.natDegree:ℝ) ≤ (s:ℝ)+N+2*δ*d) :
    ∃ m : ℕ, B.natDegree ≤ s+2*m ∧ (m:ℝ) ≤ (N+1)/2+δ*d := by
  let m := (B.natDegree-s+1)/2
  refine ⟨m,by unfold m; omega,?_⟩
  by_cases ht : B.natDegree ≤ s
  · rw [show m=0 by unfold m; omega,Nat.cast_zero]
    positivity
  have he : 2*(m:ℝ)+s ≤ B.natDegree+1 := by
    exact_mod_cast (show 2*m+s ≤ B.natDegree+1 by unfold m; omega)
  linarith

end DSWBlock

end

end zPartialLoss

section zSlack

/-! The larger of the two missing frequency ranges can be spent on the
determinant. The only spectral input here is LevelGap. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ}
variable {i j : ℕ} {N ε δ L M : ℝ}

lemma LocalReady.mono (h : LocalReady Q H i j L) (h' : L ≤ M) :
    LocalReady Q H i j M := by
  intro b hb hbi
  rcases h b hb hbi with g|g
  · exact Or.inl (Plane.FiniteBound.mono g h')
  exact Or.inr (Plane.FiniteBound.mono g h')

theorem block_slack (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε)
    (hδ : δ < ε) (hd₀ : 0 ≤ δ) (hn₀ : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → LevelGap Q →
    H ≠ 0 → IsCoprime Q H → i ≤ Q.natDegree → j ≤ Q.natDegree → Q.natDegree ≤ d →
    i+j+H.natDegree ≤ 2*d →
    (H.natDegree:ℝ) ≤ (max (Q.natDegree-i) (Q.natDegree-j):ℕ) + N + 2*δ*d →
    ∀ f : K[X] → ℂ, mass ((V K i).erase 0) (block ψ Q H j d f) ≤
      C*(Fintype.card K:ℝ)^(2*(1+ε)*d)*mass (V K j) f := by
  let A := (Fintype.card K:ℝ)^(3+(N+1)/2)
  have hq := zero_lt_one.trans_le (q_ge_one K)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨C,hC,hc⟩ := block_local hψ ho hA hε hδ
  refine ⟨C,hC,?_⟩
  intro Q H i j d hQ hg hn hH hi hj hd hh h
  refine hc Q H i j d hQ hg hn hH hi hj hd hh ?_
  let a := max (Q.natDegree-i) (Q.natDegree-j)
  let m := (H.natDegree-a+1)/2
  refine LocalReady.mono (ready_count (m := m) hn hH (by unfold m a; omega)) ?_
  rw [localRate,mul_right_comm A]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold A
  rw [← Real.rpow_add hq,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (q_ge_one K)
  change (H.natDegree:ℝ) ≤ a + N + 2*δ*d at h
  by_cases ht : H.natDegree ≤ a
  · have he : m = 0 := by unfold m; omega
    rw [he]
    push_cast
    linarith [mul_nonneg hd₀ (Nat.cast_nonneg (α := ℝ) d)]
  have he : 2*(m:ℝ)+a ≤ H.natDegree + 1 := by
    exact_mod_cast (show 2*m+a ≤ H.natDegree+1 by unfold m; omega)
  push_cast
  linarith

end DSWBlock

end

end zSlack

section zPartialBlock

/-! Absorption of the determinant supported at the controlled primes. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
open Plane
variable {K : Type} [Field K] [Fintype K] {Q H G B : K[X]} {ψ : K → ℂ}
  {i j d s m : ℕ} {ε δ N : ℝ}

theorem block_partial (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε)
    (hδ : δ < ε) (hd₀ : 0 ≤ δ) (hn₀ : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q H G B : K[X]) (i j d : ℕ), Q.Monic → LevelGap Q →
    H ≠ 0 → IsCoprime Q H → i ≤ Q.natDegree → j ≤ Q.natDegree → Q.natDegree ≤ d →
    i+j+H.natDegree ≤ 2*d → H=G*B → TameAt Q G →
    (B.natDegree:ℝ) ≤ (allowance Q i j:ℝ) + N + 2*δ*d →
    ∀ f : K[X] → ℂ, mass ((V K i).erase 0) (block ψ Q H j d f) ≤
      C*(Fintype.card K:ℝ)^(2*(1+ε)*d)*mass (V K j) f := by
  let e := (ε+δ)/2
  obtain ⟨A,hA,ha⟩ := residual_loss ho (show δ<e by unfold e; linarith) N
  obtain ⟨C,hC,hc⟩ := block_local hψ ho hA hε (show e<ε by unfold e; linarith)
  refine ⟨C,hC,?_⟩
  intro Q H G B i j d hQ hg hn hH hi hj hd hh h ht hb
  refine hc Q H i j d hQ hg hn hH hi hj hd hh ?_
  obtain ⟨m,hm,hb'⟩ := residual_index hn₀ hd₀ hb
  refine LocalReady.mono (partial_ready h ht hm hn hH (by omega) hd) ?_
  rw [localRate,mul_right_comm A,partialRate,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha d m hb') (by positivity)

end DSWBlock

end

end zPartialBlock
