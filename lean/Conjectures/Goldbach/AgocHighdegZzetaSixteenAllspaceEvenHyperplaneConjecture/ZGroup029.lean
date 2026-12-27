import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup001
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup028

-- SPDX-License-Identifier: Apache-2.0

section
-- Chord
/- The minimum separation of digit rows and the maximum size of their elements. -/
open Finset
open scoped Classical
namespace Sixteen.Front
noncomputable section

set_option maxRecDepth 4096 in
def pairDigit {m k : ℕ} {p : Fin 4} (d : Digit m p k) (a b : Oˣ) (i j : Fin 8) :=
  combine (singletonDigit d a i) (singletonDigit d b j)

variable {m k : ℕ} {p : Fin 4} {i j : Fin 8} {a b : Oˣ} {E H : ℝ}

set_option maxRecDepth 4096 in
lemma count_pair (d : Digit m p k) (ha : a ∈ coneE (frozenLevel m))
    (hb : b ∈ coneE (frozenLevel m)) (hij : i ≠ j) :
    (pairDigit d a b i j).card = k^2 := by
  rw [pairDigit,(direct_pair d ha hb hij).card,count_one,count_one,sq]

set_option maxRecDepth 4096 in
lemma mem_one {d : Digit m p k} {v : O} (h : v ∈ singletonDigit d a i) :
    ∃ x, d.put a i x = v := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact ⟨x,rfl⟩

set_option maxRecDepth 4096 in
lemma mem_pair {d : Digit m p k} {v : O} (h : v ∈ pairDigit d a b i j) :
    ∃ x y, d.put a i x + d.put b j y = v := by
  obtain ⟨⟨u,w⟩,hh,rfl⟩ := mem_image.mp h
  obtain ⟨x,hx⟩ := mem_one (mem_product.mp hh).1
  obtain ⟨y,hy⟩ := mem_one (mem_product.mp hh).2
  exact ⟨x,y,congrArg₂ (· + ·) hx hy⟩

set_option maxRecDepth 4096 in
lemma spare_direction (i : Fin 8) : ∃ j, i ≠ j := by
  by_cases h : i = 0
  · exact ⟨1, h ▸ by decide⟩
  exact ⟨0,h⟩

set_option maxRecDepth 4096 in
def ChordGap (C : ℝ) : Prop :=
  ∀ {m k : ℕ} {p : Fin 4} (d : Digit m p k) {a : Oˣ} {E : ℝ},
    a ∈ coneE (frozenLevel m) → E ≤ ‖wedgeEmb p (a:O)‖ →
    ∀ i, Separated p E (2*k*C) (singletonDigit d a i) ∧
     ∀ (b : Oˣ), b ∈ coneE (frozenLevel m) → E ≤ ‖wedgeEmb p (b:O)‖ →
     ∀ j, i ≠ j → Separated p E (2*k*C) (pairDigit d a b i j)

set_option maxRecDepth 4096 in
theorem chord_gap : ∃ C : ℝ, 1 ≤ C ∧ ChordGap C := by
  obtain ⟨C,hC,h⟩ := gap_pair
  refine ⟨C,hC,?_⟩
  intro m k p d a E ha ha' i
  constructor
  · intro u hu v hv hne
    obtain ⟨x,rfl⟩ := mem_one hu
    obtain ⟨y,rfl⟩ := mem_one hv
    obtain ⟨j,hij⟩ := spare_direction i
    have he := h d ha ha hij (w:=x) (x:=y) (y:=x) (z:=x) (fun e => hne (by rw [e]))
    rw [add_sub_add_right_eq_sub] at he
    exact ha'.trans he
  · intro b hb hb' j hij u hu v hv hne
    obtain ⟨x,y,rfl⟩ := mem_pair hu
    obtain ⟨z,w,rfl⟩ := mem_pair hv
    by_cases hx : x = z
    · have hy : y ≠ w := fun he => hne (by rw [hx,he])
      rw [add_comm,add_comm (d.put a i z)]
      exact hb'.trans (h d hb ha hij.symm hy)
    exact ha'.trans (h d ha hb hij hx)

set_option maxRecDepth 4096 in
lemma direction_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p i, ‖side p i‖ ≤ C := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun v : Fin 4 × Fin 8 => ‖side v.1 v.2‖)).bddAbove
  exact ⟨max 1 C,le_max_left _ _,fun p i =>
    (hC (Set.mem_range_self (p,i))).trans (le_max_right _ _)⟩

set_option maxRecDepth 4096 in
lemma one_size {D : ℝ} (hD : 0 ≤ D) (hd : ∀ p i, ‖side p i‖ ≤ D)
    (d : Digit m p k) (q : Fin 4)
    (h : ∀ x, unitLog (wedgeEmb q) (d.unit a x) ≤ H) :
    SizeAt q (D * Real.exp H) (singletonDigit d a i) := by
  intro v hv
  obtain ⟨x,rfl⟩ := mem_one hv
  rw [Digit.put,map_mul,norm_mul]
  exact mul_le_mul (hd q i)
    ((Real.log_le_iff_le_exp (norm_pos_iff.mpr ((d.unit a x).isUnit.map (wedgeEmb q)).ne_zero)).mp (h x))
    (norm_nonneg _) hD

set_option maxRecDepth 4096 in
lemma pair_size {D : ℝ} (hD : 0 ≤ D) (hd : ∀ p i, ‖side p i‖ ≤ D)
    (d : Digit m p k) (q : Fin 4)
    (h : ∀ x, unitLog (wedgeEmb q) (d.unit a x) ≤ H)
    (h' : ∀ x, unitLog (wedgeEmb q) (d.unit b x) ≤ H) :
    SizeAt q (2*(D * Real.exp H)) (pairDigit d a b i j) := by
  rw [two_mul]
  exact (one_size hD hd d q h).combine (one_size hD hd d q h')

end
end Sixteen.Front

end

section
-- Majorant
/- Positive combinations of Fourier tests from finite subsets. -/
open Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

abbrev Freq := AddChar O ℂ

def amp (A : Finset O) (ξ : Freq) := (𝔼 a ∈ A, ξ a)

def probe (A : Finset O) (ξ : Freq) := A.card * ‖amp A ξ‖ ^ 2

lemma probe_nn (A : Finset O) (ξ : Freq) : 0 ≤ probe A ξ := by
  unfold probe
  positivity

lemma probe_zero (ξ : Freq) : probe {0} ξ = 1 := by
  simp [probe,amp]

lemma Direct.probe {A B : Finset O} (h : Direct A B) (ξ : Freq) :
    Front.probe (combine A B) ξ = Front.probe A ξ * Front.probe B ξ := by
  have he : amp (combine A B) ξ = amp A ξ * amp B ξ :=
    h.symbol (AddMonoidHom.id O) ξ
  rw [Front.probe,Front.probe,Front.probe,h.card,Nat.cast_mul,he,norm_mul,mul_pow]
  ring

lemma Free.probe {L : Type} [Fintype L] [DecidableEq L] {W : L → Finset O} (h : Free W)
    (ξ : Freq) : Front.probe (stack W) ξ = ∏ i, Front.probe (W i) ξ := by
  have he : amp (stack W) ξ = ∏ i, amp (W i) ξ :=
    h.symbol (AddMonoidHom.id O) ξ
  simp only [Front.probe,h.count,Nat.cast_prod,he,norm_prod,prod_mul_distrib,prod_pow]

/-- A majorant which is valid for all characters, with a bound on its total weight. -/
def Admits (P : Finset O → Prop) (M : ℝ) (f : Freq → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (A : I → Finset O),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ M ∧ (∀ i, P (A i)) ∧
      ∀ ξ, f ξ ≤ ∑ i, w i * probe (A i) ξ

namespace Admits
variable {P Q R : Finset O → Prop} {M N : ℝ} {f g : Freq → ℝ}

lemma mono (h : Admits P M f) (hp : ∀ A, P A → Q A)
    (hm : M ≤ N) (hl : ∀ ξ, g ξ ≤ f ξ) : Admits Q N g := by
  obtain ⟨I,ht,w,A,hw,hm',ha,hf⟩ := h
  exact ⟨I,ht,w,A,hw,hm'.trans hm,fun i => hp _ (ha i),fun ξ => (hl ξ).trans (hf ξ)⟩

lemma basic {A : Finset O} (ha : P A) : Admits P 1 (probe A) := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => A,fun _ => zero_le_one,by simp,
    fun _ => ha,fun ξ => ?_⟩
  simp

lemma one (ha : P {0}) : Admits P 1 (fun _ => 1) :=
  (basic ha).mono (fun _ h => h) le_rfl fun ξ => (probe_zero ξ).ge

lemma empty : Admits P 0 (fun _ => 0) := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,by simp,fun i => i.elim,fun ξ => ?_⟩
  simp

lemma add (h : Admits P M f) (h' : Admits P N g) :
    Admits P (M+N) (fun ξ => f ξ + g ξ) := by
  obtain ⟨I,t,w,A,hw,hm,ha,hf⟩ := h
  obtain ⟨J,s,v,B,hv,hn,hb,hg⟩ := h'
  refine ⟨I ⊕ J,inferInstance,Sum.elim w v,Sum.elim A B,?_,?_,?_,?_⟩
  · exact fun i => Sum.rec hw hv i
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add hm hn
  · exact fun i => Sum.rec ha hb i
  · intro ξ
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact add_le_add (hf ξ) (hg ξ)

lemma mul (h : Admits P M f) (h' : Admits Q N g) (hf₀ : ∀ ξ, 0 ≤ f ξ)
    (hg₀ : ∀ ξ, 0 ≤ g ξ) (hd : ∀ A B, P A → Q B → Direct A B ∧ R (combine A B)) :
    Admits R (M*N) (fun ξ => f ξ * g ξ) := by
  obtain ⟨I,t,w,A,hw,hm,ha,hf⟩ := h
  obtain ⟨J,s,v,B,hv,hn,hb,hg⟩ := h'
  refine ⟨I × J,inferInstance,fun i => w i.1 * v i.2,fun i => combine (A i.1) (B i.2),
    fun i => mul_nonneg (hw _) (hv _),?_,fun i => (hd _ _ (ha _) (hb _)).2,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum,← sum_mul]
    exact mul_le_mul hm hn (sum_nonneg fun _ _ => hv _) ((sum_nonneg fun _ _ => hw _).trans hm)
  · intro ξ
    refine (mul_le_mul (hf ξ) (hg ξ) (hg₀ ξ) ((hf₀ ξ).trans (hf ξ))).trans_eq ?_
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [((hd _ _ (ha i) (hb j)).1.probe ξ)]
    ring

end Admits
end
end Sixteen.Front

end

section
-- TestProducts
open Finset
open scoped Classical BigOperators
namespace Sixteen.Front.Admits
noncomputable section

variable {P : Finset O → Prop} {M : ℝ} {f : Freq → ℝ}
  {J : Type}

lemma nonnegative (h : Admits P M f) : 0 ≤ M := by
  obtain ⟨I,t,w,A,hw,hm,_,_⟩ := h
  exact (sum_nonneg fun _ _ => hw _).trans hm

lemma scale (h : Admits P M f) {x : ℝ} (hx : 0 ≤ x) :
    Admits P (x*M) (fun ξ => x*f ξ) := by
  obtain ⟨I,t,w,A,hw,hm,ha,hf⟩ := h
  refine ⟨I,t,fun i => x*w i,A,fun _ => mul_nonneg hx (hw _),?_,ha,?_⟩
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hm hx
  · intro ξ
    simpa only [mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (hf ξ) hx

lemma total {m : J → ℝ} {g : J → Freq → ℝ}
    (S : Finset J) (h : ∀ i ∈ S, Admits P (m i) (g i)) :
    Admits P (∑ i ∈ S, m i) (fun ξ => ∑ i ∈ S, g i ξ) := by
  induction S using Finset.induction_on with
  | empty => simpa using (empty (P:=P))
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))

lemma average {g : J → Freq → ℝ} {S : Finset J} (hs : S.Nonempty)
    (h : ∀ i ∈ S, Admits P M (g i)) :
    Admits P M (fun ξ => 𝔼 i ∈ S, g i ξ) := by
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hw := (total (m:=fun _ => M) S h).scale (inv_nonneg.mpr hc.le : 0 ≤ (S.card:ℝ)⁻¹)
  rw [sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hc.ne'] at hw
  simpa only [expect_eq_sum_div_card,div_eq_inv_mul] using hw

set_option maxHeartbeats 600000 in
lemma product [Fintype J] [DecidableEq J]
    {m : J → ℝ} {g : J → Freq → ℝ} {Q : J → Finset O → Prop}
    (h : ∀ i, Admits (Q i) (m i) (g i))
    (hg : ∀ i ξ, 0 ≤ g i ξ)
    (hp : ∀ V, (∀ i, Q i (V i)) → Free V ∧ P (stack V)) :
    Admits P (∏ i, m i) (fun ξ => ∏ i, g i ξ) := by
  choose I t w A hw hm ha hf using h
  let _ : ∀ i, Fintype (I i) := t
  let V (b : ∀ i, I i) (i : J) := A i (b i)
  have hV (b) := hp (V b) fun i => ha i (b i)
  refine ⟨(∀ i, I i),inferInstance,fun b => ∏ i, w i (b i),fun b => stack (V b),
    fun b => prod_nonneg (fun i _ => hw i _),?_,fun b => (hV b).2,?_⟩
  · rw [← Fintype.prod_sum w]
    exact prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => hw i j) (fun i _ => hm i)
  · intro ξ
    refine (prod_le_prod₀ (fun i _ => hg i ξ) (fun i _ => hf i ξ)).trans_eq ?_
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [(hV b).1.probe,prod_mul_distrib]

end
end Sixteen.Front.Admits

end

section
-- RowTests
/- A fixed Fourier test which can use any two distinct directions at one height. -/
open Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {I : Type} [Fintype I] {m k : ℕ} {p : Fin 4}
  (d : Digit m p k) (a : I → Oˣ)

def rowValue (i : Fin 8) (ξ : Freq) := 𝔼 t, 𝔼 x, ξ (d.put (a t) i x)
def ray (i : Fin 8) (ξ : Freq) := 𝔼 t, probe (singletonDigit d (a t) i) ξ

def bank (ξ : Freq) :=
  (1 + ∑ i, ray d a i ξ) + ∑ i, ∑ j ∈ univ.erase i, ray d a i ξ * ray d a j ξ

lemma ray_nonneg (i : Fin 8) (ξ : Freq) : 0 ≤ ray d a i ξ :=
  expect_nonneg fun _ _ => probe_nn _ _

lemma bank_one (ξ : Freq) : 1 ≤ bank d a ξ := by
  refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_)
  · exact sum_nonneg (fun i _ => ray_nonneg d a i ξ)
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (ray_nonneg _ _ i ξ) (ray_nonneg _ _ j ξ)

lemma first_bank (i : Fin 8) (ξ : Freq) : ray d a i ξ ≤ bank d a ξ := by
  unfold bank
  refine (single_le_sum (s:=univ) (f:=fun i => ray d a i ξ)
    (fun i _ => ray_nonneg _ _ i ξ) (mem_univ i)).trans ?_
  exact le_trans (le_add_of_nonneg_left zero_le_one)
    (le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (ray_nonneg _ _ i ξ) (ray_nonneg _ _ j ξ)))

lemma second_bank {i j : Fin 8} (h : i ≠ j) (ξ : Freq) :
    ray d a i ξ * ray d a j ξ ≤ bank d a ξ := by
  have ht (i j) : 0 ≤ ray d a i ξ * ray d a j ξ :=
    mul_nonneg (ray_nonneg _ _ i ξ) (ray_nonneg _ _ j ξ)
  refine (single_le_sum (f:=fun j => ray d a i ξ * ray d a j ξ)
    (fun j _ => ht i j) (mem_erase.mpr ⟨h.symm,mem_univ j⟩)).trans ?_
  unfold bank
  refine le_trans ?_ (le_add_of_nonneg_left
    (add_nonneg zero_le_one (sum_nonneg fun i _ => ray_nonneg d a i ξ)))
  exact single_le_sum (fun i _ => sum_nonneg (fun j _ => ht i j)) (mem_univ i)

variable [Nonempty I]

lemma row_price (i : Fin 8) (ξ : Freq) :
    (k:ℝ) * ‖rowValue d a i ξ‖^2 ≤ ray d a i ξ := by
  let f t := amp (singletonDigit d (a t) i) ξ
  have he : rowValue d a i ξ = 𝔼 t, f t := expect_congr rfl fun t _ =>
    (symbol_one d (a t) i (AddMonoidHom.id O) ξ).symm
  have hh : ray d a i ξ = (k:ℝ) * 𝔼 t, ‖f t‖^2 := by
    unfold ray
    simp only [probe,count_one,f,mul_expect]
  rw [he,hh]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs := expect_mul_sq_le_sq_mul_sq univ (fun t => ‖f t‖) (fun _ => (1:ℝ))
  refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K:=ℂ)) 2).trans ?_
  simpa using hs

def Member (W : Finset O) : Prop :=
  W = {0} ∨ (∃ i t, W = singletonDigit d (a t) i) ∨
    (∃ i j r t, i ≠ j ∧ W = pairDigit d (a r) (a t) i j)

lemma ray_majorant (i : Fin 8) :
    Admits (fun W => ∃ t, W = singletonDigit d (a t) i) 1 (ray d a i) := by
  exact Admits.average (g:=fun t => probe (singletonDigit d (a t) i)) univ_nonempty
    fun t _ => Admits.basic ⟨t,rfl⟩

lemma bank_majorant (h : ∀ t, a t ∈ coneE (frozenLevel m)) :
    Admits (Member d a) 65 (bank d a) := by
  have h₁ (i) (_ : i ∈ univ) : Admits (Member d a) 1 (ray d a i) :=
    (ray_majorant _ _ i).mono (fun _ ⟨t,e⟩ => Or.inr (Or.inl ⟨i,t,e⟩)) le_rfl (fun _ => le_rfl)
  have h₂ (i) (_ : i ∈ univ) (j) (hj : j ∈ univ.erase i) :
      Admits (Member d a) (1*1) (fun ξ => ray d a i ξ * ray d a j ξ) := by
    have hij := (mem_erase.mp hj).1.symm
    refine (ray_majorant d a i).mul (ray_majorant d a j)
      (ray_nonneg _ _ _) (ray_nonneg _ _ _) ?_
    rintro _ _ ⟨r,rfl⟩ ⟨t,rfl⟩
    exact ⟨direct_pair d (h r) (h t) hij,Or.inr (Or.inr ⟨i,j,r,t,hij,rfl⟩)⟩
  have hs := ((Admits.one (P:=Member d a) (Or.inl rfl)).add (Admits.total univ h₁)).add
    (Admits.total univ fun i hi => Admits.total (univ.erase i) (h₂ i hi))
  refine hs.mono (fun _ h => h) ?_ (fun _ => le_rfl)
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,card_erase_of_mem (mem_univ _)]
  norm_num

end
end Sixteen.Front

end

section
-- Harvest
open Finset
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {n d : ℕ}

def budget (d : ℕ) (v : Fin 8 → ℝ) (R : ℝ) : Prop :=
  (∑ i, v i) ≤ 8*R ∧ ∀ i, v i ≤ 2^d*R

def live (v : Fin 8 → ℝ) : Finset (Fin 8) := univ.filter fun i => 0 < v i

def tariff (B : ℝ) (v : Fin 8 → ℝ) :=
  if 2 ≤ (live v).card then B else if (live v).Nonempty then B/2 else 0

lemma tariff_bounds {B : ℝ} (h : 0 ≤ B) (v : Fin 8 → ℝ) :
    0 ≤ tariff B v ∧ tariff B v ≤ B := by
  unfold tariff
  split
  · exact ⟨h,le_rfl⟩
  split <;> constructor <;> linarith

lemma budget.next {v : Fin 8 → ℝ} {R B : ℝ}
    (h : budget d v R) (hR : 0 ≤ R) (hd : d ≤ 2) (hB : 0 < B) :
    budget (d+1) v (tariff B v * (R/B)) := by
  unfold tariff
  have hm := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hd
  split
  · rw [mul_div_cancel₀ _ hB.ne']
    exact ⟨h.1,fun i => (h.2 i).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hR)⟩
  rename_i hs
  split
  · rename_i hi
    rw [show B/2*(R/B)=R/2 by field_simp]
    have hc : (live v).card = 1 := by have := card_pos.mpr hi; omega
    obtain ⟨i,hi⟩ := card_eq_one.mp hc
    have he : (∑ j, v j) ≤ v i := by
      rw [← sum_erase_add _ _ (mem_univ i)]
      refine add_le_of_nonpos_left (sum_nonpos ?_)
      intro j hj
      by_contra! h'
      have hj' : j ∈ live v := mem_filter.mpr ⟨mem_univ _,h'⟩
      exact (mem_erase.mp hj).1 (mem_singleton.mp (hi ▸ hj'))
    constructor
    · exact he.trans ((h.2 i).trans (by linarith only [mul_le_mul_of_nonneg_right hm hR]))
    · intro i
      rw [pow_succ]
      linarith only [h.2 i]
  · rename_i he
    have hz (i) : v i ≤ 0 := le_of_not_gt fun hi => he ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    simp only [budget,zero_mul,mul_zero]
    exact ⟨sum_nonpos fun i _ => hz i,hz⟩

def spent (s : Fin n → ℝ) (j : Fin n) := ∑ i ∈ univ.filter (· < j), s i

def widen (s : Fin n → ℝ) (r : ℕ) := if h : r < n then s ⟨r,h⟩ else 0

lemma prior_widen (s : Fin n → ℝ) (j : Fin n) : prior (widen s) j.val = spent s j := by
  unfold prior spent
  symm
  refine sum_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ h => Fin.ext h) ?_ ?_
  · intro x hx
    have h := mem_range.mp hx
    exact ⟨⟨x,h.trans j.isLt⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  · intro i _
    simp only [widen,dite_eq_left i.isLt]

lemma harvest (s : Fin n → ℝ) {H B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ B) (ht : ∑ i, s i ≤ H) (d : ℕ) :
    ((d:ℝ)+1) * (∑ i, s i * (H - spent s i)^d) ≤ (H+B)^(d+1) := by
  have hu : prior (widen s) n ≤ H := by
    rw [sum_fin_eq_sum_range] at ht
    exact ht
  rw [sum_fin_eq_sum_range]
  refine sweep d n (widen s) _ ?_ hB hu ?_
  · intro i hi
    simpa only [widen,dite_eq_left hi] using hs ⟨i,hi⟩
  · intro i hi
    have he : prior (widen s) i = spent s ⟨i,hi⟩ := prior_widen s ⟨i,hi⟩
    rw [he,dite_eq_left hi,widen,dite_eq_left hi]

end
end Sixteen.Front

end

section
-- Rate
open Finset
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {n d : ℕ} {v w : Fin 8 → ℝ} {M R : ℝ}

lemma budget.mono (h : budget d v M) (h' : ∀ i, w i ≤ v i) (hr : M ≤ R) :
    budget d w R := by
  refine ⟨(sum_le_sum (fun i _ => h' i)).trans (h.1.trans ?_),
    fun i => (h' i).trans ((h.2 i).trans ?_)⟩ <;> exact mul_le_mul_of_nonneg_left hr (by positivity)

lemma budget.sum {I : Type} [Fintype I] {f : I → Fin 8 → ℝ} {g : I → ℝ}
    (h : ∀ j, budget d (f j) (g j)) :
    budget d (fun i => ∑ j, f j i) (∑ j, g j) := by
  constructor
  · rw [sum_comm,mul_sum]
    exact sum_le_sum fun j _ => (h j).1
  · intro i
    rw [mul_sum]
    exact sum_le_sum fun j _ => (h j).2 i

lemma spent_le (s : Fin n → ℝ) (hs : ∀ j, 0 ≤ s j) (i) :
    spent s i ≤ ∑ j, s j :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hs j)

def rate (C B : ℝ) (d : ℕ) := C / (B*((d:ℝ)+1))

set_option maxHeartbeats 600000 in
lemma budget.harvest {V : Fin n → Fin 8 → ℝ} {B C H : ℝ} (hd : d ≤ 2)
    (hB : 0 < B) (hC : 0 ≤ C) (hv : ∀ i, v i ≤ ∑ j, V j i)
    (ht : ∑ j, tariff B (V j) ≤ H)
    (hh : ∀ j, budget d (V j) (C*(H-spent (fun r => tariff B (V r)) j)^d)) :
    budget (d+1) v (rate C B d * (H+B)^(d+1)) := by
  let s j := tariff B (V j)
  have hs (j) : 0 ≤ s j ∧ s j ≤ B := tariff_bounds hB.le _
  have h₁ (j) := (hh j).next
    (mul_nonneg hC (pow_nonneg (sub_nonneg.mpr ((spent_le s (fun i => (hs i).1) j).trans ht)) _))
    hd hB
  refine (budget.sum h₁).mono hv ?_
  have h₂ := Front.harvest s hB.le hs ht d
  have he : (∑ i, s i * (C*(H-spent s i)^d/B)) =
      rate C B d * (((d:ℝ)+1) * (∑ i, s i * (H-spent s i)^d)) := by
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold rate
    field_simp
  refine he.trans_le (mul_le_mul_of_nonneg_left h₂ ?_)
  unfold rate
  positivity

/- Subtract the threshold before aggregating multiple slices. -/
def excess (γ m : ℝ) (z : ℂ) : ℝ := max (‖z‖ - γ*m) 0

lemma sum_excess {I : Type} [Fintype I] (g : I → ℂ) (f : I → ℝ) (γ : ℝ) :
    excess γ (∑ i, f i) (∑ i, g i) ≤ ∑ i, excess γ (f i) (g i) := by
  refine max_le ?_ (sum_nonneg fun _ _ => le_max_right _ _)
  rw [mul_sum]
  refine (sub_le_sub (norm_sum_le _ _) (le_refl _)).trans ?_
  rw [← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_left _ _

end
end Sixteen.Front

end

section
-- Samples
/- A sample can repeat a unit, so that successive digit averages are independent. -/
open Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {I : Type} [Fintype I] {m k n : ℕ} {p : Fin 4}

def sumPhase (a : I → Oˣ) (ξ : Freq) (i : Fin 8) :=
  ∑ t, ξ (direction i * (a t:O))

def margin (a : I → Oˣ) (γ : ℝ) (ξ : Freq) (i : Fin 8) :=
  excess γ (Fintype.card I) (sumPhase a ξ i)

def reflected (l : Digit m p k) (a : I → Oˣ) (x : Fin k) (t : I) := l.unit (a t) x

def rowSample (l : Digit m p k) (a : I → Oˣ) (w : Fin k × I) :=
  reflected l a w.1 w.2

variable (l : Digit m p k) (a : I → Oˣ) (γ : ℝ) (ξ : Freq)

lemma margin_row (i : Fin 8) :
    margin (rowSample l a) γ ξ i ≤ ∑ x, margin (reflected l a x) γ ξ i := by
  have h := sum_excess (fun x => sumPhase (reflected l a x) ξ i)
    (fun _ => (Fintype.card I:ℝ)) γ
  simp only [margin,sumPhase,rowSample,Fintype.sum_prod_type,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul]
  simpa only [sumPhase,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using h

variable {J : Fin n → Type} [∀ j, Fintype (J j)]

def unionSample (u : ∀ j, J j → Oˣ) (w : Σ j, J j) := u w.1 w.2

lemma margin_union (u : ∀ j, J j → Oˣ) (i : Fin 8) :
    margin (unionSample u) γ ξ i ≤ ∑ j, margin (u j) γ ξ i := by
  simp only [margin,sumPhase,unionSample,Fintype.sum_sigma,Fintype.card_sigma,Nat.cast_sum]
  exact sum_excess _ _ γ

def grow (u : ∀ j, J j → Oˣ) (w : Σ j, Fin k × J j) :=
  unionSample (fun j => rowSample l (u j)) w

lemma margin_grow (u : ∀ j, J j → Oˣ) (i : Fin 8) :
    margin (grow l u) γ ξ i ≤ ∑ j, margin (rowSample l (u j)) γ ξ i :=
  margin_union _ _ _ _

lemma grow_card (_u : ∀ j, J j → Oˣ) (_l : Digit m p k) :
    Fintype.card (Σ j, Fin k × J j) = k * ∑ j, Fintype.card (J j) := by
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,mul_sum]

variable [Nonempty I]

lemma live_row [NeZero k] (i : Fin 8) (h : i ∈ live (margin (rowSample l a) γ ξ)) :
    γ < ‖rowValue l a i ξ‖ := by
  have he : rowValue l a i ξ = sumPhase (rowSample l a) ξ i / Fintype.card (Fin k × I) := by
    rw [rowValue,expect_comm]
    simp only [expect_eq_sum_div_card,sumPhase,Fintype.sum_prod_type,
      Fintype.card_prod,Nat.cast_mul,card_univ,← sum_div,
      rowSample,reflected,Digit.put]
    ring
  have ht := (mem_filter.mp h).2
  rw [margin,excess,lt_max_iff] at ht
  have h' := sub_pos.mp (ht.resolve_right (lt_irrefl _))
  rw [he,norm_div,Complex.norm_natCast,lt_div_iff₀ (by positivity)]
  exact h'

lemma bank_gain [NeZero k] {B : ℝ} (hB : Real.exp B ≤ k * γ^2) (hγ : 0 ≤ γ) :
    Real.exp (2*tariff B (margin (rowSample l a) γ ξ)) ≤ bank l a ξ := by
  have h (i : Fin 8) (hi : i ∈ live (margin (rowSample l a) γ ξ)) :
      Real.exp B ≤ ray l a i ξ :=
    hB.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hγ (live_row l a γ ξ i hi).le _) (by positivity)).trans (row_price l a i ξ))
  unfold tariff
  split
  · rename_i hs
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hs
    rw [two_mul,Real.exp_add]
    exact (mul_le_mul (h i hi) (h j hj) (Real.exp_pos _).le
      (ray_nonneg _ _ _ _)).trans (second_bank _ _ hij _)
  split
  · rename_i hs
    obtain ⟨i,hi⟩ := hs
    rw [show 2*(B/2) = B by ring]
    exact (h i hi).trans (first_bank _ _ _ _)
  rw [mul_zero,Real.exp_zero]
  exact bank_one _ _ _

end
end Sixteen.Front

end

section
-- Branch
/- Prefix tests need a short gap before the first lower-dimensional slice.
    The length of the gap is paid once, independent of the chosen slice. -/
open Finset Real
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {n k G : ℕ} {B : ℝ} {s y : Fin n → ℝ} {f : Fin n → Fin k → ℝ}

def lead (G : ℕ) (i j : Fin n) : Prop := i.val+G < j.val

lemma prefix_price (G : ℕ) (j : Fin n) (hB : 0 ≤ B) (hs : ∀ i, s i ≤ B) :
    spent s j ≤ (∑ i ∈ univ.filter (fun i => lead G i j), s i) + G*B := by
  let T := univ.filter (fun i => i < j ∧ ¬lead G i j)
  let S := univ.filter (fun i => lead G i j)
  have he : univ.filter (· < j) = S ∪ T := by
    ext i
    unfold S T
    rw [mem_filter,mem_union,mem_filter,mem_filter]
    simp only [mem_univ,true_and,lead,Fin.lt_def]
    constructor
    · intro h; exact or_iff_not_imp_left.mpr (fun hn => ⟨h,hn⟩)
    · rintro (h|⟨h,_⟩) <;> omega
  have hd : Disjoint S T := by
    rw [disjoint_left]
    exact fun i hi ht => (mem_filter.mp ht).2.2 (mem_filter.mp hi).2
  have hc : T.card ≤ G := by
    refine le_trans (card_le_card_of_injOn (fun i : Fin n => j.val-1-i.val)
      (t:=range G) ?_ ?_) (card_range _).le
    · intro i hi
      have h := (mem_filter.mp hi).2
      rw [lead,Fin.lt_def] at h
      exact mem_range.mpr (by dsimp; omega)
    · intro a ha b hb hab
      have hx := (mem_filter.mp ha).2.1
      have hy := (mem_filter.mp hb).2.1
      apply Fin.ext
      dsimp at hab
      omega
  rw [spent,he,sum_union hd]
  refine add_le_add le_rfl ?_
  exact (sum_le_sum (g:=fun _ => B) (fun i _ => hs i)).trans (by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hB)

def trunk (G : ℕ) (y : Fin n → ℝ) (j : Fin n) :=
  ∏ i ∈ univ.filter (fun i => lead G i j), y i

def treeSum (G : ℕ) (y : Fin n → ℝ) (f : Fin n → Fin k → ℝ) :=
  (∏ i, y i) + ∑ j, ∑ x, trunk G y j * f j x

def heat (x : ℝ) := log x / 2

lemma unheat {x : ℝ} (h : 0 < x) : exp (2*heat x) = x := by
  rw [heat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log h]

lemma heat_nonneg {x : ℝ} (h : 1 ≤ x) : 0 ≤ heat x :=
  div_nonneg (log_nonneg h) (by norm_num)

lemma heat_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    heat x ≤ heat y := div_le_div_of_nonneg_right (log_le_log hx h) (by norm_num)

lemma by_heat {x t : ℝ} (h : exp (2*t) ≤ x) : t ≤ heat x := by
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),← Real.exp_le_exp,
    unheat ((exp_pos _).trans_le h)]
  exact h

theorem tree_account (G : ℕ) (hB : 0 ≤ B) (hs : ∀ i, s i ≤ B)
    (hy : ∀ i, 1 ≤ y i) (hf : ∀ j x, 1 ≤ f j x) (h : ∀ i, exp (2*s i) ≤ y i) :
    1 ≤ treeSum G y f ∧ (∑ i, s i) ≤ heat (treeSum G y f)+G*B ∧
    ∀ j x, heat (f j x) ≤ heat (treeSum G y f)+G*B-spent s j := by
  have hw (j x) : 0 ≤ trunk G y j * f j x :=
    mul_nonneg (prod_nonneg fun i _ => zero_le_one.trans (hy i)) (zero_le_one.trans (hf j x))
  have ht : (∏ i, y i) ≤ treeSum G y f :=
    le_add_of_nonneg_right (sum_nonneg fun j _ => sum_nonneg fun x _ => hw j x)
  have hs' (S : Finset (Fin n)) : exp (2*∑ i ∈ S, s i) ≤ ∏ i ∈ S, y i := by
    rw [mul_sum,Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => h i)
  refine ⟨(one_le_prod₀ fun i _ => hy i).trans ht,
    (by_heat ((hs' univ).trans ht)).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro j x
  have hc : trunk G y j * f j x ≤ treeSum G y f := by
    refine le_trans ?_ (le_add_of_nonneg_left (prod_nonneg fun i _ => zero_le_one.trans (hy i)))
    exact (single_le_sum (fun x _ => hw j x) (mem_univ x)).trans
      (single_le_sum (fun i _ => sum_nonneg fun l _ => hw i l) (mem_univ j))
  have hu : (∑ i ∈ univ.filter (fun i => lead G i j), s i) + heat (f j x) ≤
      heat (treeSum G y f) := by
    refine by_heat ?_
    rw [mul_add,Real.exp_add,unheat (zero_lt_one.trans_le (hf j x))]
    exact (mul_le_mul_of_nonneg_right (hs' _) (zero_le_one.trans (hf j x))).trans hc
  linarith only [hu,prefix_price G j hB hs]

end
end Sixteen.Front

end

section
-- Charges
open Finset Real
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

def Priced {I : Type} [Fintype I] (a : I → Oˣ) (d : ℕ) (γ C : ℝ) (f : Freq → ℝ) : Prop :=
  ∀ ξ, 1 ≤ f ξ ∧ ((∀ u, ‖ξ u‖ = 1) → budget d (margin a γ ξ) (C * heat (f ξ) ^ d))

variable {m n k d : ℕ} {γ C B : ℝ} {p : Fin 4}
    {J : Fin n → Type} [∀ i, Fintype (J i)]

lemma priced_unit (u : Oˣ) (hγ : 0 ≤ γ) :
    Priced (fun _ : Unit => u) 0 γ 1 (fun _ => 1) := by
  intro ξ
  refine ⟨le_rfl,fun hu => ?_⟩
  have h (i) : margin (fun _ : Unit => u) γ ξ i ≤ 1 := by
    simp only [margin,excess,sumPhase,Fintype.card_unit,Nat.cast_one,Fintype.sum_unique,
      mul_one,hu]
    exact max_le (sub_le_self _ hγ) zero_le_one
  constructor
  · exact (sum_le_sum (s:=univ) fun i _ => h i).trans (by simp)
  · intro i
    simpa using h i

def sweepFactor (G : ℕ) (B : ℝ) := exp (2*((G:ℝ)*B+B))

def sweepTest (l : Digit m p k) (u : ∀ i, J i → Oˣ)
    (G : ℕ) (B : ℝ) (f : Fin n → Fin k → Freq → ℝ) (ξ : Freq) :=
  sweepFactor G B * treeSum G (fun i => bank l (u i) ξ) (fun i x => f i x ξ)

lemma charge_height {x : ℝ} (G : ℕ) (hx : 1 ≤ x) :
    heat (sweepFactor G B*x) = heat x + (G:ℝ)*B + B := by
  rw [heat,heat,sweepFactor,log_mul (exp_pos _).ne' (zero_lt_one.trans_le hx).ne',log_exp]
  ring

variable [NeZero k] [∀ i, Nonempty (J i)]

set_option maxHeartbeats 800000 in
theorem priced_sweep (G : ℕ) (l : Digit m p k) (u : ∀ i, J i → Oˣ)
    {f : Fin n → Fin k → Freq → ℝ}
    (hγ : 0 ≤ γ) (hd : d ≤ 2) (hC : 0 ≤ C) (hB : 0 < B)
    (he : exp B ≤ k*γ^2)
    (h : ∀ i x, Priced (reflected l (u i) x) d γ C (f i x)) :
    Priced (grow l u) (d+1) γ (rate (k*C) B d) (sweepTest l u G B f) := by
  intro ξ
  let s i := tariff B (margin (rowSample l (u i)) γ ξ)
  let y i := bank l (u i) ξ
  let F i x := f i x ξ
  have hs (i) : 0 ≤ s i ∧ s i ≤ B := tariff_bounds hB.le _
  obtain ⟨h₁,h₂,h₃⟩ := tree_account (s:=s) (y:=y) (f:=F) G hB.le
    (fun i => (hs i).2) (fun i => bank_one _ _ _)
    (fun i x => (h i x ξ).1) (fun i => bank_gain _ _ _ _ he hγ)
  change 1 ≤ sweepFactor G B*treeSum G y F ∧ _
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by positivity)) h₁,fun hu => ?_⟩
  rw [sweepTest,charge_height G h₁]
  refine budget.harvest hd hB (by positivity : 0 ≤ k*C) (margin_grow l γ ξ u) h₂ ?_
  intro j
  let H := heat (treeSum G y F)+G*B-spent s j
  have hv (x) : budget d (margin (reflected l (u j) x) γ ξ) (C * H^d) :=
    ((h j x ξ).2 hu).mono (fun _ => le_rfl) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (heat_nonneg (h j x ξ).1) (h₃ j x) d) hC)
  refine (budget.sum hv).mono (margin_row l (u j) γ ξ) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]

end
end Sixteen.Front

end
