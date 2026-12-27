import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Frame
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Potential

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign
open Chart GlobalTree

variable {n k : ℕ} {x : Fin n → Stage} {w : Grands x (Jet.Vec (k+1))}

def minimum (y : Stage) : ℝ :=
  if Odd y.n then
    if (Shape.live (limbs y)).card ≤ 1 then 27/10 else 20/9
  else 5/2

def raised (y : Stage) : ℝ :=
  if Odd y.n then minimum y else
    if (Shape.live (limbs y)).card = 1 then 5 else 10/3

theorem minimum_raised (y : Stage) : minimum y ≤ raised y := by
  unfold raised minimum
  split_ifs <;> norm_num

theorem slots_few {y : Stage} (hp : y.shape.Pruned) (ho : Odd y.n)
    (hl : (Shape.live (limbs y)).card ≤ 1) : (slots (limbs y)).card = 1 := by
  have hp' : (Shape.node y.n (limbs y)).Pruned := hp
  have hr : Odd (slots (limbs y)).card := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using
      (slots_card_odd hp').mpr (by simpa only [Fintype.card_fin] using ho)
  rcases hl.eq_or_lt with he|he
  · exact slots_one_of_main hp' ho he
  have hh : (slots (limbs y)).card ≤ y.n := by
    simpa only [Fintype.card_fin] using card_le_univ (slots (limbs y))
  have hb := hp'.bound
  rw [Nat.odd_iff] at hr ho
  omega

theorem minimum_fee {y : Stage} (hp : y.shape.Pruned) :
    minimum y ≤ fee (slots (limbs y)).card := by
  have hp' : (Shape.node y.n (limbs y)).Pruned := hp
  by_cases ho : Odd y.n
  · rw [minimum,ite_eq_left ho]
    split <;> rename_i hl
    · rw [slots_few hp ho hl]
      norm_num [fee]
    · rw [fee_branch hp' ho (by omega)]
  rw [minimum,ite_eq_right ho,fee_even hp' (Nat.not_odd_iff_even.mp ho)]
  norm_num

theorem Permit.make {y : Stage} {s : Fin y.n → Bool} {ω : ℝ}
    (h : Flags (limbs y) (fun j => (y.kid j).entry.b Jet.q) s) (hω : minimum y ≤ ω) :
    Permit y s ω := by
  refine ⟨h,?_,?_,?_⟩
  · intro he
    rwa [minimum,ite_eq_right (Nat.not_odd_iff_even.mpr he)] at hω
  · intro ho
    rw [minimum,ite_eq_left ho] at hω
    split at hω <;> linarith
  · intro ho hl
    rwa [minimum,ite_eq_left ho,ite_eq_left hl] at hω

def Chosen (x : Fin n → Stage) (w : Grands x (Jet.Vec (k+1))) : Prop :=
  ∃ (s : Grands x Bool) (t : Fin n → Bool) (χ : ℝ) (ω : Fin n → ℝ),
    SignedRow (endpoint x) w (fees x) χ ω s t ∧
      RuleData x s t χ ω ∧ ∀ i, Permit (x i) (s i) (ω i)

theorem ordinary_case (hp : (Shape.node n (nodes x)).Pruned) (hi : Inputs x w)
    (hm : (n = 1 ∨ n = 3) → (Shape.live (nodes x)).card ≠ 1)
    (h1 : n = 3 → (Shape.high (nodes x)).card ≠ 1)
    (h2 : n = 3 → (Shape.live (nodes x)).card = 2 → (Shape.high (nodes x)).card ≠ 2)
    (h3 : n = 3 → (Shape.live (nodes x)).card = 2 → (Shape.high (nodes x)).card ≠ 3) :
    Chosen x w := by
  obtain ⟨s,t,h,hh⟩ := ordinary_pruned (m:=fun i => (x i).n) (shapeAt x) (endpoint x) w (fees x)
    hp.child hi.point hi.zero
  refine ⟨_,_,_,_,h,?_,fun i => Permit.make (hh i) (minimum_fee (hp.child i))⟩
  exact ⟨le_rfl,fun hn hl => (hm hn hl).elim,fun hn ha => (h1 hn ha).elim,
    fun hn hl ha => (h3 hn hl ha).elim,fun hn hl ha => (h2 hn hl ha).elim,
    fun hn hl ha => (h2 hn hl ha).elim⟩

theorem mirror_case (hp : (Shape.node n (nodes x)).Pruned) (hi : Inputs x w)
    (hn : n = 1 ∨ n = 3) (hl : (Shape.live (nodes x)).card = 1) : Chosen x w := by
  obtain ⟨u,hu⟩ := card_eq_one.mp hl
  have ha (i : Fin n) : (x i).shape.Active ↔ i = u := by
    change (nodes x i).Active ↔ i = u
    rw [← Shape.mem_live,hu,mem_singleton]
  obtain ⟨s,h,hh,hg,ht⟩ := reflective_pruned (m:=fun i => (x i).n) (shapeAt x)
    (endpoint x) w (fees x) u hp hn ha hi.point hi.zero
  refine ⟨_,_,_,_,h,?_,fun i => Permit.make (hh i) (minimum_fee (hp.child i))⟩
  refine ⟨by norm_num,?_,fun _ _ => by norm_num,?_,fun _ _ _ => by norm_num,?_⟩
  · refine fun _ _ => ⟨le_rfl,?_,hg,ht⟩
    intro i
    simp [mirrorTurns,ha]
  · intro _ h2
    omega
  · intro _ h2
    omega

end Arbor.OrientSign
end
end

section
noncomputable section
namespace Arbor.GrandBoost

open scoped InnerProductSpace

variable {k : ℕ}

theorem choose_sign {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r s : E) :
    ∃ e : Bool, ‖r + bandSign e • s‖^2 ≤ ‖r‖^2 + ‖s‖^2 := by
  have h := parallelogram_law_with_norm ℝ r s
  by_cases ht : ‖r+s‖^2 ≤ ‖r‖^2 + ‖s‖^2
  · exact ⟨true, by simpa only [bandSign_true,one_smul] using ht⟩
  · refine ⟨false, ?_⟩
    rw [bandSign_false,neg_one_smul ℝ,← sub_eq_add_neg]
    linarith only [ht,h]

theorem add_le_twice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r s : E) :
    ‖r+s‖^2 ≤ 2*‖r‖^2 + 2*‖s‖^2 := by
  linarith only [parallelogram_law_with_norm ℝ r s, sq_nonneg ‖r-s‖]

theorem sub_le_twice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r s : E) :
    ‖r-s‖^2 ≤ 2*‖r‖^2 + 2*‖s‖^2 := by
  linarith only [parallelogram_law_with_norm ℝ r s, sq_nonneg ‖r+s‖]

theorem first_sq_le (r : Jet.Vec (k+1)) : (r 0)^2 ≤ ‖r‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs,sq_abs]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def First (x : ℝ) (r : Jet.Vec (k+1)) : Prop :=
  ∃ b, Fund.Range b (r 0) ∧ x = b + Fund.q * r 0

def Cost (r : Jet.Vec (k+1)) (R : ℝ) : Prop :=
  ‖r‖^2 ≤ (r 0)^2 + R - 3/2*|r 0|

variable {x y g h R S R' S' : ℝ} {r s u v : Jet.Vec (k+1)}

theorem First.bounds (a : First x r) :
    -2 ≤ r 0 ∧ r 0 ≤ 1 ∧ Fund.q * r 0 ≤ x ∧ x ≤ 1 + Fund.q * r 0 := by
  rcases a with ⟨b, (⟨rfl,hb,hc⟩|⟨rfl,hb,hc⟩), rfl⟩ <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem First.mem (a : First x r) : x ∈ Set.Icc (0:ℝ) 1 := by
  rcases a with ⟨b, (⟨rfl,hb,hc⟩|⟨rfl,hb,hc⟩), rfl⟩ <;>
    unfold Fund.q <;> constructor <;> linarith only [hb,hc]

theorem Cost.lb (a : Cost r R) : 3/2*|r 0| ≤ R := by
  unfold Cost at a
  linarith only [a, first_sq_le r]

theorem Cost.nonneg (a : Cost r R) : 0 ≤ R :=
  le_trans (by positivity) a.lb

theorem cost_four_thirds (ar : First x r) (hr : Cost r R) : ‖r‖^2 ≤ 4/3*R := by
  obtain ⟨hlo,hhi,-⟩ := ar.bounds
  have ha : |r 0| ≤ 2 := abs_le.mpr ⟨hlo,by linarith⟩
  have hs : (r 0)^2 ≤ 2 * |r 0| := by
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have ht := hr.lb
  unfold Cost at hr
  linarith only [hs,ht,hr]

theorem joint_cost (hr : Cost r R) (hs : Cost s S) (ht : |r 0 + s 0| ≤ 3) :
    ‖r + s‖^2 ≤ 2*R + 2*S := by
  have h0 : (r 0 + s 0)^2 ≤ 3 * (|r 0| + |s 0|) := by
    rw [← sq_abs,sq]
    exact mul_le_mul ht (abs_add_le _ _) (abs_nonneg _) (by norm_num)
  have h1 : (r 0 - s 0)^2 ≤ ‖r-s‖^2 := first_sq_le (r-s)
  unfold Cost at hr hs
  linarith only [h0,h1,hr,hs,parallelogram_law_with_norm ℝ r s]

theorem first_sum (ar : First x r) (as' : First y s) (hm : 2 ≤ 2*x+y) :
    |r 0 + s 0| ≤ 3 := by
  obtain ⟨-,hu,-,h1⟩ := ar.bounds
  obtain ⟨hl,hv,-,h2⟩ := as'.bounds
  unfold Fund.q at h1 h2
  exact abs_le.mpr ⟨by linarith only [hl,h1,h2,hm],by linarith only [hu,hv]⟩

theorem fold_left (ar : First x r) (as' : First y s) (hr : Cost r R) (hs : Cost s R')
    (hu : ‖u‖^2 ≤ 2*S) (hv : ‖v‖^2 ≤ 2*S')
    (hgx : g ≤ x) (hh : 0 ≤ h) (hm : 2-x-y ≤ g-h) :
    ∃ e : Bool, x + bandSign false * g + (y + bandSign e * h) ≤ 2 ∧
      ‖r + bandSign false • u + (s + bandSign e • v)‖^2 ≤ 4*(R+S+R'+S') := by
  obtain ⟨e,he⟩ := choose_sign (r+s-u) v
  refine ⟨e,?_,?_⟩
  · cases e <;> simp only [bandSign_false,bandSign_true] <;> linarith only [hh,hm,ar.mem.2,as'.mem.2]
  · rw [bandSign_false,neg_one_smul ℝ,show r + -u + (s+bandSign e • v) =
          r+s-u + bandSign e • v by abel]
    have hj := joint_cost hr hs (first_sum ar as' (by linarith only [hgx,hh,hm]))
    linarith only [sub_le_twice (r+s) u,hj,hu,hv,he,sq_nonneg ‖v‖]

theorem fold_two_high (ar : First x r) (as' : First y s) (hr : Cost r R) (hs : Cost s R')
    (hu : ‖u‖^2 ≤ 2*S) (hv : ‖v‖^2 ≤ 2*S')
    (hg : g ∈ Set.Icc (0:ℝ) x) (hh : h ∈ Set.Icc (0:ℝ) y) :
    ∃ e f : Bool, x + bandSign e * g + (y + bandSign f * h) ≤ 2 ∧
      ‖r + bandSign e • u + (s + bandSign f • v)‖^2 ≤ 4*(R+S+R'+S') := by
  by_cases hm : 2-x-y ≤ g-h
  · obtain ⟨e,hx,he⟩ := fold_left ar as' hr hs hu hv hg.2 hh.1 hm
    exact ⟨false,e,hx,he⟩
  by_cases hn : 2-y-x ≤ h-g
  · obtain ⟨e,hx,he⟩ := fold_left as' ar hs hr hv hu hh.2 hg.1 hn
    refine ⟨e,false,?_,?_⟩
    · rw [add_comm]; exact hx
    · rw [add_comm (r + bandSign e • u)]; linarith only [he]
  obtain ⟨e,he⟩ := choose_sign (r+s) (u-v)
  refine ⟨e,!e,?_,?_⟩
  · cases e <;> simp only [bandSign_false,bandSign_true,Bool.not_true,Bool.not_false] <;>
      linarith only [hm,hn]
  · rw [bandSign_not,neg_smul,show r + bandSign e • u + (s + -(bandSign e • v)) =
        r+s + bandSign e • (u-v) by rw [smul_sub]; abel]
    linarith only [cost_four_thirds ar hr,cost_four_thirds as' hs,add_le_twice r s,
      sub_le_twice u v, he, hu, hv, hr.nonneg, hs.nonneg]

end Arbor.GrandBoost
end
end

section
noncomputable section
namespace Arbor.GrandBoost

open OrientSign
variable {k : ℕ}

section Entry

variable {I : Type*} [Fintype I] {c : I → ℝ} {v : I → Jet.Vec (k+1)} {u : I → ℝ}

def val (p : Group c v u) (a b : Bool) := bandSign b * p.x + bandSign a * p.g
def vec (p : Group c v u) (a b : Bool) := bandSign b • p.r + bandSign a • p.u
def cash (p : Group c v u) := p.R + p.S

theorem val_true (p : Group c v u) (a : Bool) : val p a true = p.x + bandSign a * p.g := by
  simp only [val, bandSign_true, one_mul]

theorem vec_true (p : Group c v u) (a : Bool) : vec p a true = p.r + bandSign a • p.u := by
  simp only [vec, bandSign_true, one_smul]

theorem val_flip (p : Group c v u) (a b : Bool) : val p (!a) (!b) = -val p a b := by
  simp only [val,bandSign_not]; ring

theorem vec_flip (p : Group c v u) (a b : Bool) : vec p (!a) (!b) = -vec p a b := by
  simp only [vec,bandSign_not,neg_smul, neg_add]

theorem costS (p : Group c v u) : 0 ≤ p.S := by
  linarith only [sq_nonneg ‖p.u‖,p.folded]

theorem cash_nonneg (p : Group c v u) : 0 ≤ cash p := add_nonneg (Cost.nonneg p.point.2) (costS p)

theorem val_nonneg (p : Group c v u) (a : Bool) (ho : Odd (Fintype.card I)) :
    0 ≤ val p a true := by
  cases a <;> simp only [val,bandSign_true,bandSign_false] <;>
    linarith only [p.bound ho,p.range.1,p.span.1]

theorem both_small (p : Group c v u)
    (hb : ∀ i, c i = 0) (hv : ∀ i, v i = 0) (a b : Bool) :
    val p a b = 0 ∧ vec p a b = 0 := by
  unfold val vec
  rw [← p.value, ← p.vector]
  simp only [hb,hv,mul_zero,smul_zero,Finset.sum_const_zero, and_self]

theorem pay_odd (p : Group c v u) (ho : Odd (Fintype.card I)) (a : Bool) :
    fee (Fintype.card I) * ‖vec p a true‖^2 ≤ (20/3)*cash p := by
  rw [vec_true, fee]
  by_cases he : Fintype.card I = 1
  · rw [ite_eq_left he,(p.small he.le).2,smul_zero,add_zero]
    unfold cash
    linarith only [cost_four_thirds p.point.1 p.point.2,costS p]
  · rw [ite_eq_right he, ite_eq_left ho]
    unfold cash
    linarith only [p.uniform a]

theorem cost_vec (p : Group c v u) (a b : Bool) :
    ‖∑ j, bandSign (p.flags a b j) • v j‖^2 = ‖vec p a b‖^2 := by
  unfold vec
  rw [← p.vector,norm_smul,Real.norm_eq_abs,abs_bandSign,one_mul]

end Entry

section Row

variable {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
  {B : ∀ i, J i → ℝ} {w : ∀ i, J i → Jet.Vec (k+1)} {T : ∀ i, J i → ℝ}
  (p : ∀ i, Group (B i) (w i) (T i))

theorem row (a b : I → Bool) {χ : ℝ} {ω : I → ℝ}
    (hc : (∑ i, bandSign (b i) * grandBit (Fintype.card (J i))) =
      grandBit (∑ i, Fintype.card (J i)))
    (hx : (∑ i, val (p i) (a i) (b i)) ∈
      Set.Icc (grandBit (∑ i, Fintype.card (J i))-1) (2*grandBit (∑ i, Fintype.card (J i))))
    (he : (χ + Fund.rate*Fund.q^2) * ‖∑ i, vec (p i) (a i) (b i)‖^2 +
      (∑ i, ω i * ‖vec (p i) (a i) (b i)‖^2) ≤ Fund.rate * ∑ i, cash (p i)) :
    SignedRow B w T χ ω (fun i => (p i).flags (a i) (b i)) (fun i => (p i).turn (a i) (b i)) := by
  constructor
  · exact fun i => (p i).count _ _
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hc
    by_cases h : Odd (Fintype.card (J i))
    · rw [(p i).turn_odd _ _ h]
    · simp [grandBit,h]
  · exact fun i => (p i).anchor _ _
  · exact fun i => (p i).inside _ _
  · simp only [Group.value]
    exact hx
  · simp only [Group.vector,cost_vec]
    rw [show (∑ i, ∑ j, T i j) = ∑ i, cash (p i) from
      Finset.sum_congr rfl fun i _ => (p i).cost.symm]
    exact he

theorem row_even (a b : I → Bool) {χ : ℝ} {ω : I → ℝ}
    (hb : grandBit (∑ i, Fintype.card (J i)) = 0)
    (hc : (∑ i, bandSign (b i) * grandBit (Fintype.card (J i))) = 0)
    (hx : |∑ i, val (p i) (a i) (b i)| ≤ 1)
    (he : (χ + Fund.rate*Fund.q^2) * ‖∑ i, vec (p i) (a i) (b i)‖^2 +
      (∑ i, ω i * ‖vec (p i) (a i) (b i)‖^2) ≤ Fund.rate * ∑ i, cash (p i)) :
    ∃ s t, SignedRow B w T χ ω s t ∧
      (∑ i, bandSign (t i) * (∑ j, bandSign (s i j) * B i j)) =
        - |∑ i, val (p i) (a i) (b i)| := by
  rcases le_total (∑ i, val (p i) (a i) (b i)) 0 with h|h
  · refine ⟨_,_,row p a b (hc.trans hb.symm) ?_ he, ?_⟩
    · rw [hb,Set.mem_Icc]
      constructor <;> linarith only [(abs_le.mp hx).1,h]
    · rw [abs_of_nonpos h,neg_neg]
      simp only [Group.value,val]
  · refine ⟨_,_,row p (fun i => !(a i)) (fun i => !(b i)) ?_ ?_ ?_,?_⟩
    · simp only [bandSign_not,neg_mul,Finset.sum_neg_distrib,hc,hb,neg_zero]
    · simp only [val_flip,Finset.sum_neg_distrib,hb,Set.mem_Icc]
      constructor <;> linarith only [(abs_le.mp hx).2,h]
    · simp only [vec_flip,Finset.sum_neg_distrib,norm_neg]
      exact he
    · rw [abs_of_nonneg h]
      simp only [Group.value,val,bandSign_not,neg_mul,← neg_add,Finset.sum_neg_distrib]

end Row

end Arbor.GrandBoost
end
end

section
noncomputable section
namespace Arbor.GrandBoost
open OrientSign
variable {k : ℕ} {I : Type*}

def trio {α : Type*} (e : Fin 3 ≃ I) (a b c : α) : I → α :=
  fun i => ![a,b,c] (e.symm i)

@[simp] theorem trio_zero {α : Type*} (e : Fin 3 ≃ I) (a b c : α) :
    trio e a b c (e 0) = a := by simp [trio]
@[simp] theorem trio_one {α : Type*} (e : Fin 3 ≃ I) (a b c : α) :
    trio e a b c (e 1) = b := by simp [trio]
@[simp] theorem trio_two {α : Type*} (e : Fin 3 ≃ I) (a b c : α) :
    trio e a b c (e 2) = c := by simp [trio]

variable [Fintype I]

theorem sum_trio {M : Type*} [AddCommMonoid M] (e : Fin 3 ≃ I) (f : I → M) :
    ∑ i, f i = f (e 0) + f (e 1) + f (e 2) := by
  rw [← e.sum_comp f, Fin.sum_univ_three]

lemma odd_sum {a b c : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    grandBit (a+b+c) = 1 := by
  rw [grandBit,ite_eq_left ((ha.add_odd hb).add_odd hc)]

lemma odd_sum_left {a b c : ℕ} (ha : Odd a) (hb : ¬Odd b) (hc : ¬Odd c) :
    grandBit (a+b+c) = 1 := by
  have h := ha.add_even (Nat.not_odd_iff_even.mp hb)
  rw [grandBit,ite_eq_left (h.add_even (Nat.not_odd_iff_even.mp hc))]

lemma even_sum_right {a b c : ℕ} (ha : Odd a) (hb : Odd b) (hc : ¬Odd c) :
    grandBit (a+b+c) = 0 := by
  have h := (ha.add_odd hb).add (Nat.not_odd_iff_even.mp hc)
  rw [grandBit,ite_eq_right (Nat.not_odd_iff_even.mpr h)]

section Single
variable {c : I → ℝ} {v : I → Jet.Vec (k+1)} {u : I → ℝ}

def High (p : Group c v u) (d : ℝ) : Prop := d ≤ 20/9 ∨ (p.u = 0 ∧ d ≤ 5)

theorem High.pay {p : Group c v u} {d : ℝ} (hh : High p d) (a : Bool) :
    d * ‖vec p a true‖^2 ≤ (20/3)*cash p := by
  rw [vec_true]
  rcases hh with h|⟨hu,h⟩
  · unfold cash
    linarith only [p.uniform a,mul_le_mul_of_nonneg_right h (sq_nonneg ‖p.r + bandSign a • p.u‖)]
  · rw [hu, smul_zero, add_zero]
    unfold cash
    linarith only [cost_four_thirds p.point.1 p.point.2,costS p,
      mul_le_mul_of_nonneg_right h (sq_nonneg ‖p.r‖)]

theorem trivial_fold (p : Group c v u) (a b : Bool)
    (hb : ∀ i, c i = 0) (hv : ∀ i, v i = 0) :
    val p a b = 0 ∧ vec p a b = 0 := both_small p hb hv a b

end Single

variable {J : I → Type*} [∀ i, Fintype (J i)]
  {B : ∀ i, J i → ℝ} {w : ∀ i, J i → Jet.Vec (k+1)} {T : ∀ i, J i → ℝ}
  (p : ∀ i, Group (B i) (w i) (T i)) (e : Fin 3 ≃ I) {ω : I → ℝ}

theorem two_high_O
    (h0 : Odd (Fintype.card (J (e 0)))) (h1 : Odd (Fintype.card (J (e 1))))
    (h2 : Odd (Fintype.card (J (e 2))))
    (hB : ∀ i, B (e 2) i = 0) (hw : ∀ i, w (e 2) i = 0)
    (pay0 : High (p (e 0)) (ω (e 0))) (pay1 : High (p (e 1)) (ω (e 1))) :
    ∃ s t, SignedRow B w T 1 ω s t ∧ t (e 0) = true ∧ t (e 1) = true ∧ t (e 2) = false := by
  let l := p (e 0)
  let m := p (e 1)
  let o := p (e 2)
  obtain ⟨a,b,hx,hh⟩ := fold_two_high (g := l.g) (h := m.g)
    l.point.1 m.point.1 l.point.2 m.point.2 l.folded m.folded
    ⟨l.span.1,l.bound h0⟩ ⟨m.span.1,m.bound h1⟩
  let u := trio e a b true
  let v := trio e true true false
  have ht : grandBit (∑ i, Fintype.card (J i)) = 1 := by
    rw [sum_trio e]
    exact odd_sum h0 h1 h2
  have hval := trivial_fold (p (e 2)) true false hB hw
  refine ⟨_,_,row p u v ?_ ?_ ?_,?_,?_,?_⟩
  · rw [ht,sum_trio e]
    norm_num [v,grandBit,h0,h1,h2]
  · rw [ht,sum_trio e]
    simp only [u,v,trio_zero,trio_one,trio_two]
    change val l a true + val m b true + val o true false ∈ Set.Icc (1-1:ℝ) (2*1)
    rw [hval.1, add_zero, Set.mem_Icc, sub_self, mul_one]
    refine ⟨add_nonneg (val_nonneg l a h0) (val_nonneg m b h1), ?_⟩
    simpa only [val_true] using hx
  · simp only [sum_trio e,u,v,trio_zero,trio_one,trio_two,hval.2,add_zero,norm_zero]
    have ea := pay0.pay a
    have eb := pay1.pay b
    have hj : ‖vec l a true + vec m b true‖^2 ≤ 4*(cash l+cash m) := by
      rw [vec_true,vec_true,cash,cash]
      linarith only [hh]
    have ho : 0 ≤ Fund.rate * cash o := mul_nonneg Fund.rate_pos.le (cash_nonneg o)
    have hi := mul_le_mul_of_nonneg_left hj (show 0 ≤ 1+Fund.rate*Fund.q^2 by
      have := Fund.rate_pos; positivity)
    have hf := congrArg (fun z : ℝ => z * (cash l + cash m)) Fund.rate_identity
    change ω (e 0) * ‖vec l a true‖^2 ≤ _ at ea
    change ω (e 1) * ‖vec m b true‖^2 ≤ _ at eb
    linarith only [ea,eb,hi,hf,ho]
  · simp only [u,v,trio_zero,(p (e 0)).turn_odd _ _ h0]
  · simp only [u,v,trio_one,(p (e 1)).turn_odd _ _ h1]
  · simp only [u,v,trio_two,(p (e 2)).turn_odd _ _ h2]

end Arbor.GrandBoost
end
end

section
noncomputable section
namespace Arbor.GrandBoost
open OrientSign
variable {k : ℕ}

section Coin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem choose_both (p q a b : E) (A B : ℝ) :
    ∃ t : Bool, A * ‖p + bandSign t • q‖^2 + B * ‖a + bandSign t • b‖^2 ≤
      A * (‖p‖^2 + ‖q‖^2) + B * (‖a‖^2 + ‖b‖^2) := by
  by_cases h : A * ‖p+q‖^2 + B * ‖a+b‖^2 ≤ A * (‖p‖^2 + ‖q‖^2) + B * (‖a‖^2 + ‖b‖^2)
  · exact ⟨true, by simpa only [bandSign_true,one_smul] using h⟩
  · refine ⟨false,?_⟩
    rw [bandSign_false,neg_one_smul ℝ,neg_one_smul ℝ,← sub_eq_add_neg,← sub_eq_add_neg]
    have ha := congrArg (A * ·) (parallelogram_law_with_norm ℝ p q)
    have hb := congrArg (B * ·) (parallelogram_law_with_norm ℝ a b)
    linarith only [h,ha,hb]

theorem choose_independent (p q w a b : E) (A B : ℝ) (ha : 0 ≤ A) :
    ∃ t z : Bool, A * ‖p + bandSign t • q + bandSign z • w‖^2 + B * ‖a + bandSign t • b‖^2 ≤
      A * (‖p‖^2 + ‖q‖^2 + ‖w‖^2) + B * (‖a‖^2 + ‖b‖^2) := by
  obtain ⟨t,ht⟩ := choose_both p q a b A B
  obtain ⟨z,hz⟩ := choose_sign (p + bandSign t • q) w
  exact ⟨t,z,by linarith only [ht,mul_le_mul_of_nonneg_left hz ha]⟩

end Coin

def oneA : ℝ := 67/50 + Fund.rate * Fund.q^2

theorem oneA_bounds : 0 ≤ oneA ∧ oneA ≤ 6681/1000 := by
  norm_num [oneA,Fund.rate,Fund.q]

theorem rate32 : (1281:ℝ)/40 ≤ Fund.rate := by norm_num [Fund.rate,Fund.q]

section One

variable {I : Type*} [Fintype I] {c : I → ℝ} {v : I → Jet.Vec (k+1)} {u : I → ℝ}
  (p : Group c v u) {d : ℝ}

theorem High.paired (hd : High p d) :
    d * (‖p.r‖^2 + ‖p.u‖^2) ≤ 5 * ‖p.r‖^2 + 20/9 * ‖p.u‖^2 := by
  rcases hd with h|⟨hu,h⟩
  · have h1 : d ≤ 5 := by linarith only [h]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖p.r‖),
      mul_le_mul_of_nonneg_right h (sq_nonneg ‖p.u‖)]
  · rw [hu,norm_zero]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖p.r‖)]

theorem one_free_cost {Q : ℝ} (hd : High p d) {U V : Jet.Vec (k+1)}
    (h : Q ≤ oneA * (2*‖p.r‖^2 + 2*‖p.u‖^2 + 2*‖U‖^2 + 2*‖V‖^2) +
      d * (‖p.r‖^2 + ‖p.u‖^2)) :
    Q + 53/20*(‖U‖^2+‖V‖^2) ≤
    Fund.rate * (cash p + (‖U‖^2+‖V‖^2)/2) := by
  have h1 := mul_le_mul_of_nonneg_right oneA_bounds.2
    (show 0 ≤ 2*‖p.r‖^2 + 2*‖p.u‖^2 + 2*‖U‖^2 + 2*‖V‖^2 by positivity)
  have hc := cash_nonneg p
  have h2 := mul_le_mul_of_nonneg_right rate32
    (show 0 ≤ cash p + (‖U‖^2+‖V‖^2)/2 by positivity)
  have h3 := hd.paired p
  unfold cash at *
  linarith only [h,h1,h2,h3,cost_four_thirds p.point.1 p.point.2,p.folded,
    Cost.nonneg p.point.2,costS p,sq_nonneg ‖U‖,sq_nonneg ‖V‖]

theorem one_fixed_cost (hd : High p d) {U V : Jet.Vec (k+1)} {Q : ℝ}
    (h : Q ≤ oneA * (‖p.r-p.u‖^2 + ‖U-V‖^2) + d * ‖p.r-p.u‖^2) :
    Q + 53/20*(‖U‖^2+‖V‖^2) ≤
    Fund.rate * (cash p + (‖U‖^2+‖V‖^2)/2) := by
  have h1 := mul_le_mul_of_nonneg_right oneA_bounds.2
    (show 0 ≤ ‖p.r-p.u‖^2 + ‖U-V‖^2 by positivity)
  have hc := cash_nonneg p
  have h2 := mul_le_mul_of_nonneg_right rate32
    (show 0 ≤ cash p + (‖U‖^2+‖V‖^2)/2 by positivity)
  have h3 := hd.pay false
  rw [vec_true,bandSign_false,neg_one_smul ℝ,← sub_eq_add_neg] at h3
  have h4 := p.uniform false
  rw [bandSign_false,neg_one_smul ℝ,← sub_eq_add_neg] at h4
  unfold cash at *
  linarith only [h,h1,h2,h3,h4,hc,sub_le_twice U V,sq_nonneg ‖U‖,sq_nonneg ‖V‖]

def oneCost (d : ℝ) (U V : Jet.Vec (k+1)) (a b c' : Bool) : ℝ :=
  oneA * ‖vec p a true + bandSign b • U + bandSign c' • V‖^2 +
  d * ‖vec p a true‖^2 + 53/20*(‖U‖^2+‖V‖^2)

def oneGoal (U V : Jet.Vec (k+1)) : ℝ :=
  Fund.rate * (cash p + (‖U‖^2+‖V‖^2)/2)

theorem one_ordered (hd : High p d) (ho : Odd (Fintype.card I))
    (U V : Jet.Vec (k+1)) {y z : ℝ} (hz : 0 ≤ z) (hy : y ≤ 1) (hyz : z ≤ y) :
    ∃ a b c' : Bool, val p a true + bandSign b*y + bandSign c'*z ∈ Set.Icc (0:ℝ) 2 ∧
      oneCost p d U V a b c' ≤ oneGoal p U V := by
  have hx := p.range.2
  have hg := p.span.1
  have hgx := p.bound ho
  have ha := oneA_bounds.1
  by_cases h : y-z ≤ p.x-p.g
  · obtain ⟨b,hb⟩ := choose_sign (p.r-p.u) (U-V)
    refine ⟨false,b,!b,?_,?_⟩
    · cases b <;> simp only [val_true,bandSign_true,bandSign_false,Bool.not_true,Bool.not_false,
        Set.mem_Icc] <;> constructor <;> linarith only [h,hx,hg,hz,hy,hyz]
    · unfold oneCost oneGoal
      apply one_fixed_cost p hd
      rw [vec_true,bandSign_false,neg_one_smul ℝ,← sub_eq_add_neg,bandSign_not,neg_smul, add_assoc,← sub_eq_add_neg,← smul_sub]
      exact add_le_add (mul_le_mul_of_nonneg_left hb ha) le_rfl
  by_cases h' : p.x + y + p.g - z ≤ 2
  · obtain ⟨a,he⟩ := choose_both (p.r+U) (p.u-V) p.r p.u oneA d
    refine ⟨a,true,!a,?_,?_⟩
    · cases a <;> simp only [val_true,bandSign_true,bandSign_false,Bool.not_true,Bool.not_false,
        Set.mem_Icc] <;> constructor <;> linarith only [h,h',hx,hg,hgx,hz,hy,hyz]
    · unfold oneCost oneGoal
      apply one_free_cost p hd
      rw [vec_true,bandSign_true,one_smul,bandSign_not,neg_smul,show
        p.r + bandSign a • p.u + U + -(bandSign a • V) =
          p.r + U + bandSign a • (p.u - V) by rw [smul_sub]; abel]
      exact he.trans (add_le_add (mul_le_mul_of_nonneg_left
        (by linarith only [add_le_twice p.r U, sub_le_twice p.u V]) ha) le_rfl)
  obtain ⟨a,b,he⟩ := choose_independent p.r (p.u-U) V p.r p.u oneA d ha
  refine ⟨a,!a,b,?_,?_⟩
  · cases a <;> cases b <;>
      simp only [val_true,bandSign_true,bandSign_false,Set.mem_Icc,Bool.not_true,Bool.not_false] <;>
        constructor <;> linarith only [h,h',hx,hg,hgx,hz,hy,hyz]
  · unfold oneCost oneGoal
    apply one_free_cost p hd
    rw [vec_true,bandSign_not,neg_smul,add_assoc p.r,← sub_eq_add_neg,← smul_sub]
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_left
      (by linarith only [sq_nonneg ‖p.r‖,sq_nonneg ‖V‖,sub_le_twice p.u U]) ha) le_rfl)

theorem one_cost (hd : High p d) (ho : Odd (Fintype.card I))
    (U V : Jet.Vec (k+1)) {y z : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    ∃ a b c' : Bool, val p a true + bandSign b*y + bandSign c'*z ∈ Set.Icc (0:ℝ) 2 ∧
      oneCost p d U V a b c' ≤ oneGoal p U V := by
  rcases le_total z y with h|h
  · exact one_ordered p hd ho U V hz.1 hy.2 h
  obtain ⟨a,b,c',hx,he⟩ := one_ordered p hd ho V U hy.1 hz.2 h
  refine ⟨a,c',b,by rwa [add_right_comm] at hx,?_⟩
  rw [oneCost,oneGoal,add_right_comm (vec p a true),add_comm (‖U‖^2)]
  exact he

end One
end Arbor.GrandBoost
end
end

section
noncomputable section
namespace Arbor.GrandBoost
open OrientSign

variable {k : ℕ} {I : Type*} [Fintype I]

theorem even_reduce {c : I → ℝ} {v : I → Jet.Vec (k+1)} {u : I → ℝ}
    (p : Group c v u) (hc : ¬Odd (Fintype.card I)) (a b : Bool) :
    val p a b = bandSign a * p.g ∧ vec p a b = bandSign a • p.u ∧ cash p = p.S := by
  obtain ⟨hx,hr,hR⟩ := p.even_zero hc
  simp only [val,vec,cash,hx,hr,hR,mul_zero,smul_zero,zero_add,and_self]

theorem unit_vec (V : Jet.Vec (k+1)) (a : Bool) : ‖bandSign a • V‖ = ‖V‖ := by
  simp only [norm_smul,Real.norm_eq_abs,abs_bandSign,one_mul]

variable {J : I → Type*} [∀ i, Fintype (J i)]
  {B : ∀ i, J i → ℝ} {w : ∀ i, J i → Jet.Vec (k+1)} {T : ∀ i, J i → ℝ}
  (p : ∀ i, Group (B i) (w i) (T i)) (e : Fin 3 ≃ I) {ω : I → ℝ}

theorem one_high
    (h0 : Odd (Fintype.card (J (e 0)))) (h1 : ¬Odd (Fintype.card (J (e 1))))
    (h2 : ¬Odd (Fintype.card (J (e 2))))
    (pay0 : High (p (e 0)) (ω (e 0))) (pay1 : ω (e 1) ≤ 53/20) (pay2 : ω (e 2) ≤ 53/20) :
    ∃ s t, SignedRow B w T (67/50) ω s t ∧ t (e 0) = true := by
  let l := p (e 0)
  let m := p (e 1)
  let n := p (e 2)
  obtain ⟨a,b,d,hx,he⟩ := one_cost l pay0 h0 m.u n.u m.span n.span
  let u := trio e a b d
  let v : I → Bool := fun _ => true
  have ht : grandBit (∑ i, Fintype.card (J i)) = 1 := by
    rw [sum_trio e]
    exact odd_sum_left h0 h1 h2
  obtain ⟨hv1,hw1,hs1⟩ := even_reduce m h1 b true
  obtain ⟨hv2,hw2,hs2⟩ := even_reduce n h2 d true
  refine ⟨_,_,row p u v ?_ ?_ ?_,?_⟩
  · rw [ht,sum_trio e]
    norm_num [v,grandBit,h0,h1,h2]
  · rw [ht,sum_trio e]
    simp only [u,v,trio_zero,trio_one,trio_two,sub_self,mul_one]
    rw [hv1,hv2]
    exact hx
  · simp only [sum_trio e,u,v,trio_zero,trio_one,trio_two]
    rw [hw1,hw2,hs1,hs2,unit_vec m.u,unit_vec n.u]
    change oneA*‖vec l a true + bandSign b • m.u + bandSign d • n.u‖^2 +
      (ω (e 0)*‖vec l a true‖^2 + ω (e 1)*‖m.u‖^2 + ω (e 2)*‖n.u‖^2) ≤
      Fund.rate * (cash l + m.S + n.S)
    unfold oneCost oneGoal at he
    have hc : (‖m.u‖^2+‖n.u‖^2)/2 ≤ m.S+n.S := by linarith only [m.folded,n.folded]
    linarith only [he,mul_le_mul_of_nonneg_left hc Fund.rate_pos.le,
      mul_le_mul_of_nonneg_right pay1 (sq_nonneg ‖m.u‖),
      mul_le_mul_of_nonneg_right pay2 (sq_nonneg ‖n.u‖)]
  · exact (p (e 0)).turn_odd _ _ h0

end Arbor.GrandBoost
end
end

section
noncomputable section
namespace Arbor.GrandBoost
open OrientSign

variable {k : ℕ} {I : Type*} [Fintype I]

def activeA : ℝ := 2 + Fund.rate * Fund.q^2

theorem activeA_bounds : 0 ≤ activeA ∧ activeA ≤ 147/20 := by norm_num [activeA, Fund.rate, Fund.q]

theorem young (r v : Jet.Vec (k+1)) :
    ‖r - v‖^2 ≤ 5/2*‖r‖^2 + 5/3*‖v‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le r v) 2
  linarith only [h,sq_nonneg (3*‖r‖ - 2*‖v‖)]

def EvenCredit (v : Jet.Vec (k+1)) (S d : ℝ) : Prop :=
  d ≤ 10/3 ∨ (‖v‖^2 ≤ 4/3*S ∧ d ≤ 5)

theorem EvenCredit.pay {v : Jet.Vec (k+1)} {S d : ℝ}
    (hc : EvenCredit v S d) (hv : ‖v‖^2 ≤ 2*S) :
    49/4 * ‖v‖^2 + d*‖v‖^2 ≤ 32*S := by
  rcases hc with h|⟨hu,h⟩
  · linarith only [hv,sq_nonneg ‖v‖,mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)]
  · linarith only [hu,sq_nonneg ‖v‖,mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)]

section Active
variable {c : I → ℝ} {v : I → Jet.Vec (k+1)} {u : I → ℝ}
  (p : Group c v u) {d l : ℝ}

def activeCost (d l : ℝ) (V : Jet.Vec (k+1)) (a b : Bool) : ℝ :=
  activeA * ‖vec p a true + bandSign b • V‖^2 + d * ‖vec p a true‖^2 + l * ‖V‖^2

theorem active_cost (hd : High p d) (ho : Odd (Fintype.card I))
    {V : Jet.Vec (k+1)} {S y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hv : ‖V‖^2 ≤ 2*S) (hc : EvenCredit V S l) :
    ∃ a b : Bool, |val p a true + bandSign b*y| ≤ 1 ∧
      activeCost p d l V a b ≤ Fund.rate * (cash p + S) := by
  have h0 := activeA_bounds.1
  have h1 := activeA_bounds.2
  have hx := p.range.2
  have hg := p.span.1
  have hgx := p.bound ho
  have hm := cash_nonneg p
  have hs : 0 ≤ S := by linarith only [hv,sq_nonneg ‖V‖]
  have hsp := hc.pay hv
  have hi := mul_le_mul_of_nonneg_right rate32 (add_nonneg hm hs)
  by_cases ha : p.x-p.g+y ≤ 1
  · obtain ⟨b,hb⟩ := choose_sign (vec p false true) V
    refine ⟨false,b,?_,?_⟩
    · cases b <;> simp only [val_true,bandSign_false,bandSign_true,abs_le] <;>
        constructor <;> linarith only [ha,hgx,hy.1,hy.2]
    · unfold activeCost
      have hu : ‖vec p false true‖^2 ≤ 3 * cash p := by
        rw [vec_true]; exact p.uniform false
      have hh := mul_le_mul_of_nonneg_left hb h0
      have hr := mul_le_mul_of_nonneg_right h1
        (show 0 ≤ ‖vec p false true‖^2+‖V‖^2 by positivity)
      linarith only [hh,hr,hu,hi,hd.pay false,hm,hs,hsp,sq_nonneg ‖V‖]
  obtain ⟨a,he⟩ := choose_both (p.r-V) p.u p.r p.u activeA d
  refine ⟨a,false,?_,?_⟩
  · cases a <;> simp only [val_true,bandSign_false,bandSign_true,abs_le] <;>
      constructor <;> linarith only [ha,hx,hg,hgx,hy.1,hy.2]
  · unfold activeCost
    rw [vec_true, bandSign_false,neg_one_smul ℝ,
      show p.r + bandSign a • p.u + -V = p.r - V + bandSign a • p.u by abel]
    have hh := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ ‖p.r-V‖^2 + ‖p.u‖^2 by positivity)
    have hy' := young p.r V
    have hpr := cost_four_thirds p.point.1 p.point.2
    have hru := hd.paired p
    unfold cash at *
    linarith only [hh,he,hy',hpr,hru,p.folded,hi,hsp,costS p,Cost.nonneg p.point.2,hs]

end Active

variable {J : I → Type*} [∀ i, Fintype (J i)]
  {B : ∀ i, J i → ℝ} {w : ∀ i, J i → Jet.Vec (k+1)} {T : ∀ i, J i → ℝ}
  (p : ∀ i, Group (B i) (w i) (T i)) (e : Fin 3 ≃ I) {ω : I → ℝ}

theorem active_low
    (h0 : Odd (Fintype.card (J (e 0)))) (h1 : Odd (Fintype.card (J (e 1))))
    (h2 : ¬Odd (Fintype.card (J (e 2))))
    (hB : ∀ i, B (e 1) i = 0) (hw : ∀ i, w (e 1) i = 0)
    (pay0 : High (p (e 0)) (ω (e 0))) (pay2 : EvenCredit (p (e 2)).u (p (e 2)).S (ω (e 2))) :
    ∃ s t, SignedRow B w T 2 ω s t := by
  let l := p (e 0)
  let m := p (e 1)
  let n := p (e 2)
  obtain ⟨a,b,hx,he⟩ := active_cost l pay0 h0 n.span n.folded pay2
  let u := trio e a true b
  let v := trio e true false true
  have ht : grandBit (∑ i, Fintype.card (J i)) = 0 := by
    rw [sum_trio e]
    exact even_sum_right h0 h1 h2
  obtain ⟨hv1,hw1⟩ := trivial_fold m true false hB hw
  obtain ⟨hv2,hw2,hs2⟩ := even_reduce n h2 b true
  have hpar : (∑ i, bandSign (v i) * grandBit (Fintype.card (J i))) = 0 := by
    rw [sum_trio e]; norm_num [v,grandBit,h0,h1,h2]
  have hval : |∑ i, val (p i) (u i) (v i)| ≤ 1 := by
    rw [sum_trio e]
    simp only [u,v,trio_zero,trio_one,trio_two]
    rw [hv1,hv2,add_zero]
    exact hx
  have henergy : (2 + Fund.rate*Fund.q^2) * ‖∑ i, vec (p i) (u i) (v i)‖^2 +
      (∑ i, ω i * ‖vec (p i) (u i) (v i)‖^2) ≤ Fund.rate * ∑ i, cash (p i) := by
    simp only [sum_trio e,u,v,trio_zero,trio_one,trio_two]
    rw [hw1,hw2,hs2,unit_vec n.u,add_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    unfold activeCost activeA at he
    linarith only [he,mul_nonneg Fund.rate_pos.le (cash_nonneg m)]
  obtain ⟨s,t,h,-⟩ := row_even p u v ht hpar hval henergy
  exact ⟨s,t,h⟩

end Arbor.GrandBoost
end
end

section
noncomputable section
namespace Arbor.GrandBoost
open OrientSign

def pairA : ℝ := 6/5 + Fund.rate * Fund.q^2

theorem pairA_bounds : 0 ≤ pairA ∧ pairA ≤ 6541/1000 := by
  norm_num [pairA,Fund.rate,Fund.q]

private theorem pair_core_le (w r u : ℝ) :
    6541/1000*(w-r-u)^2+20/9*(w-u)^2+3*r^2 ≤
    1601/100*u^2+39/2*w^2-29*w*r+31/2*r^2 := by
  linarith only [sq_nonneg ((65221/9000)*u+(6541/1000+20/9)*w-6541/1000*r),
    sq_nonneg (w-r),sq_nonneg w,sq_nonneg r]

private theorem pair_le_pos {w r : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hr : |r| ≤ 2) :
    39/2*w^2-29*w*r+31/2*r^2 ≤ 48*(|w|+|r|) := by
  have hrr := abs_nonneg r
  have h := mul_le_mul_of_nonneg_left (neg_le_abs r) hw0
  have h1 := mul_le_mul_of_nonneg_left hr hw0
  have h2 := mul_le_mul_of_nonneg_right hw1 hrr
  have h3 := mul_le_mul_of_nonneg_right hr hrr
  have h4 := mul_le_mul_of_nonneg_left hw1 hw0
  rw [abs_of_nonneg hw0]
  rw [← sq_abs r, sq |r|]
  linarith only [h,h1,h2,h3,h4,hrr,hw0]

private theorem pair_le_neg {w r : ℝ} (hw : |w| ≤ 2) (hr : |r| ≤ 2) (hw0 : w ≤ 0)
    (horder : r-w ≤ 49/20) : 39/2*w^2-29*w*r+31/2*r^2 ≤ 48*(|w|+|r|) := by
  rcases le_total r 0 with hr0|hr0
  · have h1 := mul_le_mul_of_nonneg_right hw (abs_nonneg w)
    have h2 := mul_le_mul_of_nonneg_right hr (abs_nonneg r)
    have h3 := mul_nonneg_of_nonpos_of_nonpos hw0 hr0
    rw [← sq_abs r,sq |r|,← sq_abs w,sq |w|]
    linarith only [h1,h2,h3,abs_nonneg r,abs_nonneg w]
  · have h1 := mul_le_mul_of_nonneg_right horder (neg_nonneg.mpr hw0)
    have h2 := mul_le_mul_of_nonneg_right horder hr0
    have h3 := mul_nonpos_of_nonpos_of_nonneg hw0 hr0
    rw [abs_of_nonpos hw0,abs_of_nonneg hr0]
    linarith only [h1,h2,h3,hr0,hw0]

theorem pair_head {w r : ℝ} (hw : w ∈ Set.Icc (-2:ℝ) 1)
    (hr : r ∈ Set.Icc (-2:ℝ) 1) (horder : r-w ≤ 49/20) (u : ℝ) :
    6541/1000*(w-r-u)^2+20/9*(w-u)^2+3*r^2 ≤
    (1601/50)*(3/2*|w|+3/2*|r|+u^2/2) := by
  have hw' : |w| ≤ 2 := abs_le.mpr ⟨hw.1,by linarith only [hw.2]⟩
  have hr' : |r| ≤ 2 := abs_le.mpr ⟨hr.1,by linarith only [hr.2]⟩
  have hb : 39/2*w^2-29*w*r+31/2*r^2 ≤ 48*(|w|+|r|) := by
    rcases le_total w 0 with h|h
    · exact pair_le_neg hw' hr' h horder
    · exact pair_le_pos h hw.2 hr'
  linarith only [pair_core_le w r u, hb,abs_nonneg w,abs_nonneg r]

theorem pair_tail (w r u : ℝ) :
    6541/1000*(w-r-u)^2+20/9*(w-u)^2+3*r^2 ≤ (1601/50)*(w^2+r^2+u^2/2) := by
  have h1 : 6541/1000*(w-r-u)^2 ≤ 169/20*(w-u)^2 + 29*r^2 := by
    linarith only [sq_nonneg (1909*(w-u)+6541*r),sq_nonneg r]
  have h2 : (w-u)^2 ≤ 3*(w^2+u^2/2) := by
    linarith only [sq_nonneg (2*w+u)]
  linarith only [h1,h2,sq_nonneg w,sq_nonneg r,sq_nonneg u]

variable {k : ℕ}

theorem pair_vector {x y R S : ℝ} {w r : Jet.Vec (k+1)}
    (hw : Point x w R) (hr : Point y r S) (hxy : y ≤ x) (u : Jet.Vec (k+1)) :
    6541/1000*‖w-r-u‖^2+20/9*‖w-u‖^2+3*‖r‖^2 ≤
    (1601/50)*(R+S+‖u‖^2/2) := by
  have hw' : First x w := hw.1
  have hr' : First y r := hr.1
  obtain ⟨w₁,w₂,-,wx⟩ := hw'.bounds
  obtain ⟨r₁,r₂,ry,-⟩ := hr'.bounds
  unfold Fund.q at wx ry
  have hh := pair_head (w := w 0) (r := r 0) ⟨w₁,w₂⟩ ⟨r₁,r₂⟩ (by linarith only [wx,ry,hxy]) (u 0)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    pair_tail (w i.succ) (r i.succ) (u i.succ))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at ht
  have hwr := hw.2
  have hrr := hr.2
  simp only [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
    at hwr hrr ⊢
  linarith only [hwr,hrr,hh,ht]

end Arbor.GrandBoost
end
end

section
noncomputable section
namespace Arbor.GrandBoost
open OrientSign
variable {k : ℕ}

def PairRate {I : Type*} [Fintype I] {c : I → ℝ} {w : I → Jet.Vec (k+1)} {T : I → ℝ}
    (p : Group c w T) (d : ℝ) : Prop := d ≤ 20/9 ∨ (p.u = 0 ∧ d ≤ 3)

theorem PairRate.le {I : Type*} [Fintype I] {c : I → ℝ} {w : I → Jet.Vec (k+1)}
    {T : I → ℝ} {p : Group c w T} {d : ℝ} (hd : PairRate p d) : d ≤ 3 := by
  rcases hd with h|⟨_,h⟩
  · linarith only [h]
  exact h

theorem PairRate.high {I : Type*} [Fintype I] {c : I → ℝ} {w : I → Jet.Vec (k+1)}
    {T : I → ℝ} {p : Group c w T} {d : ℝ} (hd : PairRate p d) : High p d := by
  rcases hd with h|⟨hu,h⟩
  · exact Or.inl h
  exact Or.inr ⟨hu,by linarith only [h]⟩

theorem choose_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q a b f g : E) (A B C : ℝ) :
    ∃ t : Bool, A * ‖p + bandSign t • q‖^2 + B * ‖a + bandSign t • b‖^2 +
      C * ‖f + bandSign t • g‖^2 ≤
      A * (‖p‖^2 + ‖q‖^2) + B * (‖a‖^2 + ‖b‖^2) + C * (‖f‖^2+‖g‖^2) := by
  by_cases h : A * ‖p+q‖^2 + B * ‖a+b‖^2 + C * ‖f+g‖^2 ≤
      A * (‖p‖^2 + ‖q‖^2) + B * (‖a‖^2 + ‖b‖^2) + C * (‖f‖^2+‖g‖^2)
  · exact ⟨true,by simpa only [bandSign_true,one_smul] using h⟩
  · refine ⟨false,?_⟩
    simp only [bandSign_false,neg_one_smul ℝ,← sub_eq_add_neg]
    have ha := congrArg (A * ·) (parallelogram_law_with_norm ℝ p q)
    have hb := congrArg (B * ·) (parallelogram_law_with_norm ℝ a b)
    have hc := congrArg (C * ·) (parallelogram_law_with_norm ℝ f g)
    linarith only [h,ha,hb,hc]

variable {I J : Type*} [Fintype I] [Fintype J]
  {c : I → ℝ} {w : I → Jet.Vec (k+1)} {T : I → ℝ}
  {d : J → ℝ} {v : J → Jet.Vec (k+1)} {S : J → ℝ}
  (p : Group c w T) (q : Group d v S) {l m : ℝ}

theorem pair_fixed (hl : PairRate p l) (hm : PairRate q m) (hxy : q.x ≤ p.x) :
    pairA * (‖p.r-q.r-p.u‖^2+‖q.u‖^2) + l*‖p.r-p.u‖^2 +
    m*(‖q.r‖^2+‖q.u‖^2) ≤ Fund.rate*(cash p+cash q) := by
  have h1 := mul_le_mul_of_nonneg_right pairA_bounds.2
      (show 0 ≤ ‖p.r-q.r-p.u‖^2+‖q.u‖^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right rate32 (add_nonneg (cash_nonneg p) (cash_nonneg q))
  have h3 := mul_le_mul_of_nonneg_right hm.le (show 0 ≤ ‖q.r‖^2+‖q.u‖^2 by positivity)
  have h4 : 6541/1000 * ‖p.r-q.r-p.u‖^2 + l*‖p.r-p.u‖^2 + 3*‖q.r‖^2 ≤
      1601/50 * (p.R + q.R + ‖p.u‖^2/2) := by
    rcases hl with h|⟨hu,h⟩
    · linarith only [pair_vector p.point q.point hxy p.u,mul_le_mul_of_nonneg_right h
        (sq_nonneg ‖p.r-p.u‖)]
    rw [hu,sub_zero,sub_zero,norm_zero]
    linarith only [cost_four_thirds p.point.1 p.point.2,cost_four_thirds q.point.1 q.point.2,
      sub_le_twice p.r q.r,mul_le_mul_of_nonneg_right h (sq_nonneg ‖p.r‖),
      Cost.nonneg p.point.2,Cost.nonneg q.point.2]
  unfold cash at *
  linarith only [h1,h2,h3,h4,p.folded,q.folded,costS p,costS q,
    Cost.nonneg p.point.2,Cost.nonneg q.point.2]

theorem pair_free (hl : PairRate p l) (hm : PairRate q m) :
    pairA * (‖p.r-q.r‖^2 + ‖p.u-q.u‖^2) + l*(‖p.r‖^2+‖p.u‖^2) +
    m*(‖q.r‖^2+‖q.u‖^2) ≤ Fund.rate*(cash p+cash q) := by
  have h1 := mul_le_mul_of_nonneg_right pairA_bounds.2
    (show 0 ≤ ‖p.r-q.r‖^2+‖p.u-q.u‖^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right rate32 (add_nonneg (cash_nonneg p) (cash_nonneg q))
  unfold cash at *
  linarith only [h1,h2,hl.high.paired p,hm.high.paired q,
    sub_le_twice p.r q.r,sub_le_twice p.u q.u,cost_four_thirds p.point.1 p.point.2,
    cost_four_thirds q.point.1 q.point.2,p.folded,q.folded,costS p,costS q,
    Cost.nonneg p.point.2,Cost.nonneg q.point.2]

def pairCost (l m : ℝ) (a b : Bool) :=
  pairA * ‖vec p a true - vec q b true‖^2 +
  l*‖vec p a true‖^2 + m*‖vec q b true‖^2

theorem pair_ordered (hp : Odd (Fintype.card I)) (hq : Odd (Fintype.card J))
    (hl : PairRate p l) (hm : PairRate q m) (hxy : q.x ≤ p.x) :
    ∃ a b : Bool, |val p a true - val q b true| ≤ 1 ∧
      pairCost p q l m a b ≤ Fund.rate*(cash p+cash q) := by
  have hx := p.range.2
  have hg := p.span.1
  have hh := q.span.1
  have hgx := p.bound hp
  have hhy := q.bound hq
  by_cases h : p.g + q.g - (p.x-q.x) ≤ 1
  · obtain ⟨b,hb⟩ := choose_both (p.r-q.r-p.u) (-q.u) q.r q.u pairA m
    refine ⟨false,b,?_,?_⟩
    · cases b <;> simp only [val_true,bandSign_true,bandSign_false,abs_le] <;>
        constructor <;> linarith only [h,hx,hg,hh,hgx,hhy]
    · rw [pairCost,vec_true,vec_true,bandSign_false,neg_one_smul ℝ,← sub_eq_add_neg]
      rw [smul_neg,norm_neg] at hb
      rw [show p.r-p.u-(q.r + bandSign b • q.u) =
          p.r-q.r-p.u + -(bandSign b • q.u) by abel]
      linarith only [hb,pair_fixed p q hl hm hxy]
  obtain ⟨a,ha⟩ := choose_three (p.r-q.r) (p.u-q.u) p.r p.u q.r q.u pairA l m
  refine ⟨a,a,?_,?_⟩
  · cases a <;> simp only [val_true,bandSign_true,bandSign_false,abs_le] <;>
      constructor <;> linarith only [h,hx,hg,hh,hgx,hhy,hxy]
  · rw [pairCost,vec_true,vec_true,show p.r + bandSign a • p.u - (q.r + bandSign a • q.u) =
        p.r - q.r + bandSign a • (p.u-q.u) by rw [smul_sub]; abel]
    exact ha.trans (pair_free p q hl hm)

theorem pair_cost (hp : Odd (Fintype.card I)) (hq : Odd (Fintype.card J))
    (hl : PairRate p l) (hm : PairRate q m) :
    ∃ a b : Bool, |val p a true - val q b true| ≤ 1 ∧
      pairCost p q l m a b ≤ Fund.rate*(cash p+cash q) := by
  rcases le_total q.x p.x with h|h
  · exact pair_ordered p q hp hq hl hm h
  obtain ⟨a,b,hx,he⟩ := pair_ordered q p hq hp hm hl h
  refine ⟨b,a,by rwa [abs_sub_comm],?_⟩
  rw [pairCost,norm_sub_rev,add_right_comm,add_comm (cash p)]
  exact he

end Arbor.GrandBoost
end
end

section
noncomputable section
namespace Arbor.GrandBoost
open OrientSign
variable {k : ℕ} {I : Type*} [Fintype I]
  {J : I → Type*} [∀ i, Fintype (J i)]
  {B : ∀ i, J i → ℝ} {w : ∀ i, J i → Jet.Vec (k+1)} {T : ∀ i, J i → ℝ}
  (p : ∀ i, Group (B i) (w i) (T i)) (e : Fin 3 ≃ I) {ω : I → ℝ}

theorem two_high_L
    (h0 : Odd (Fintype.card (J (e 0)))) (h1 : Odd (Fintype.card (J (e 1))))
    (h2 : ¬Odd (Fintype.card (J (e 2))))
    (hB : ∀ i, B (e 2) i = 0) (hw : ∀ i, w (e 2) i = 0)
    (pay0 : PairRate (p (e 0)) (ω (e 0))) (pay1 : PairRate (p (e 1)) (ω (e 1))) :
    ∃ s t, SignedRow B w T (6/5) ω s t := by
  let l := p (e 0)
  let m := p (e 1)
  let n := p (e 2)
  obtain ⟨a,b,hx,he⟩ := pair_cost l m h0 h1 pay0 pay1
  let u := trio e a (!b) true
  let v := trio e true false true
  have ht : grandBit (∑ i, Fintype.card (J i)) = 0 := by
    rw [sum_trio e]
    exact even_sum_right h0 h1 h2
  obtain ⟨hv2,hw2⟩ := trivial_fold n true true hB hw
  have hv1 : val m (!b) false = -val m b true := val_flip m b true
  have hw1 : vec m (!b) false = -vec m b true := vec_flip m b true
  have hpar : (∑ i, bandSign (v i) * grandBit (Fintype.card (J i))) = 0 := by
    rw [sum_trio e]; norm_num [v,grandBit,h0,h1,h2]
  have hval : |∑ i, val (p i) (u i) (v i)| ≤ 1 := by
    rw [sum_trio e]
    simp only [u,v,trio_zero,trio_one,trio_two]
    rw [hv1,hv2,add_zero,← sub_eq_add_neg]
    exact hx
  have henergy : (6/5 + Fund.rate*Fund.q^2) * ‖∑ i, vec (p i) (u i) (v i)‖^2 +
      (∑ i, ω i * ‖vec (p i) (u i) (v i)‖^2) ≤ Fund.rate * ∑ i, cash (p i) := by
    simp only [sum_trio e,u,v,trio_zero,trio_one,trio_two]
    rw [hw1,hw2,add_zero,← sub_eq_add_neg,norm_neg,norm_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,add_zero]
    unfold pairCost pairA at he
    linarith only [he,mul_nonneg Fund.rate_pos.le (cash_nonneg n)]
  obtain ⟨s,t,h,-⟩ := row_even p u v ht hpar hval henergy
  exact ⟨s,t,h⟩

end Arbor.GrandBoost
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign
open Chart GlobalTree GrandBoost

variable {n k : ℕ}
abbrev Kept (x : Fin n → Stage) (i : Fin n) := ↥(slots (limbs (x i)))

variable {x : Fin n → Stage} {w : Grands x (Jet.Vec (k+1))}
variable (hi : Inputs x w)

def folded (i : Fin n) : Group (fun j : Kept x i => endpoint x i j.val)
    (fun j => w i j.val) (fun j => fees x i j.val) :=
  group _ _ _ (fun j => hi.point i j.val)

theorem kept_odd (hp : (Shape.node n (nodes x)).Pruned) (i : Fin n) :
    Odd (Fintype.card (Kept x i)) ↔ Odd (nodes x i).arity := by
  have hp' : (Shape.node (x i).n (limbs (x i))).Pruned := hp.child i
  rw [slots_card_odd hp', Fintype.card_fin]
  rfl

theorem folded_min (hp : (Shape.node n (nodes x)).Pruned) (i : Fin n)
    (h : Odd (nodes x i).arity) : PairRate (folded hi i) (minimum (x i)) := by
  change Odd (x i).n at h
  rw [minimum,ite_eq_left h]
  split <;> rename_i hl
  · have hc : Fintype.card (Kept x i) ≤ 1 := by
      rw [Fintype.card_coe]
      exact (slots_few (y:=x i) (hp.child i) h hl).le
    exact .inr ⟨((folded hi i).small hc).2,by norm_num⟩
  exact .inl le_rfl

theorem folded_even (i : Fin n) (h : ¬Odd (nodes x i).arity) :
    minimum (x i) ≤ 53/20 := by
  change ¬Odd (x i).n at h
  rw [minimum,ite_eq_right h]
  norm_num

include hi in
theorem folded_dead (i : Fin n) (h : ¬(nodes x i).Active) :
    (∀ j : Kept x i, endpoint x i j.val = 0) ∧ (∀ j : Kept x i, w i j.val = 0) := by
  have hv (j : Kept x i) : ¬(shapeAt x i j.val).Active :=
    fun ha => h (Shape.active_node.mpr (.inr ⟨j.val,ha⟩))
  exact ⟨fun j => (hi.zero i j.val (hv j)).1,fun j => (hi.zero i j.val (hv j)).2.1⟩

theorem folded_credit (hp : (Shape.node n (nodes x)).Pruned)
    (i : Fin n) (h : ¬Odd (nodes x i).arity) :
    EvenCredit (folded hi i).u (folded hi i).S (raised (x i)) := by
  have he := mt (kept_odd hp i).mp h
  change ¬Odd (x i).n at h
  rw [raised,ite_eq_right h]
  split <;> rename_i hl
  · obtain ⟨j,hj⟩ := card_eq_one.mp hl
    have ha : j ∈ Shape.live (limbs (x i)) := by rw [hj]; simp
    let a : Kept x i := ⟨j,live_slot (Shape.mem_live.mp ha)⟩
    have hz (l : Kept x i) (hne : l ≠ a) :
        endpoint x i l.val = 0 ∧ w i l.val = 0 := by
      have hn : ¬(shapeAt x i l.val).Active := by
        intro h0
        have hh : l.val ∈ Shape.live (limbs (x i)) := Shape.mem_live.mpr h0
        rw [hj,mem_singleton] at hh
        exact hne (Subtype.ext hh)
      exact ⟨(hi.zero _ _ hn).1,(hi.zero _ _ hn).2.1⟩
    have hf := (folded hi i).single (fun j => hi.point i j.val) a hz he
    exact Or.inr ⟨hf.norm_le,le_rfl⟩
  exact Or.inl le_rfl

include hi in
theorem accept_slots (hp : (Shape.node n (nodes x)).Pruned)
    {s : ∀ i, Kept x i → Bool} {t : Fin n → Bool} {χ : ℝ} {ω : Fin n → ℝ}
    (hr : SignedRow (fun i (j : Kept x i) => endpoint x i j.val)
      (fun i j => w i j.val) (fun i j => fees x i j.val) χ ω s t)
    (hf : ∀ i, minimum (x i) ≤ ω i)
    (hb : ∀ d, RuleData x d t χ ω) : Chosen x w := by
  have hp' (i) : (Shape.node (x i).n (limbs (x i))).Pruned := hp.child i
  have hx (i) (j) := (hi.point i j).basic.1
  have ha := hr.restore_slots (B:=endpoint x) (w:=w) (T:=fees x) hp' hx hi.zero
  refine ⟨_,_,_,_,ha,hb _,?_⟩
  intro i
  apply Permit.make _ (hf i)
  exact toFlags (hp' i) (hx i) (fun j h => (hi.zero i j h).1) (restore_pair (hp' i) (s i))
    (ha.count i) (ha.anchor i)

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign
open Chart GlobalTree GrandBoost

variable {n k : ℕ} {x : Fin n → Stage} {w : Grands x (Jet.Vec (k+1))}

theorem one_case (hp : (Shape.node n (nodes x)).Pruned) (hi : Inputs x w)
    (hn : n = 3) (hl : (Shape.live (nodes x)).card ≠ 1)
    (hh : (Shape.high (nodes x)).card = 1) : Chosen x w := by
  obtain ⟨e,h0,h1,h2⟩ := trio_one hp hn hh
  obtain ⟨s,t,hr,_⟩ := one_high (ω:=fun i => minimum (x i)) (folded hi) e
    ((kept_odd hp _).mpr h0) (mt (kept_odd hp _).mp h1) (mt (kept_odd hp _).mp h2)
    (folded_min hi hp _ h0).high (folded_even _ h1) (folded_even _ h2)
  apply accept_slots hi hp hr (fun _ => le_rfl)
  intro d
  exact ⟨by norm_num, fun _ hx => (hl hx).elim, fun _ _ => le_rfl,
    fun _ _ h => by omega,fun _ _ h => by omega,fun _ _ h => by omega⟩

theorem both_case (hp : (Shape.node n (nodes x)).Pruned) (hi : Inputs x w)
    (hn : n = 3) (hl : (Shape.live (nodes x)).card = 2)
    (hh : (Shape.high (nodes x)).card = 3) : Chosen x w := by
  obtain ⟨e,h0,h1,h2,h3,h4,h5⟩ := trio_both hp hn hl hh
  obtain ⟨hz,hv⟩ := folded_dead hi _ h5
  obtain ⟨s,t,hr,ht0,ht1,ht2⟩ := two_high_O (ω:=fun i => minimum (x i)) (folded hi) e
    ((kept_odd hp _).mpr h0) ((kept_odd hp _).mpr h1) ((kept_odd hp _).mpr h2)
    hz hv (folded_min hi hp _ h0).high (folded_min hi hp _ h1).high
  apply accept_slots hi hp hr (fun _ => le_rfl)
  intro d
  refine ⟨le_rfl, fun _ hh' => by omega, fun _ hh' => by omega, ?_,
    fun _ _ hh' => by omega,fun _ _ hh' => by omega⟩
  intro _ _ _ i
  change t i = decide (nodes x i).Active
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j
  · exact ht0.trans (decide_eq_true h3).symm
  · exact ht1.trans (decide_eq_true h4).symm
  · exact ht2.trans (decide_eq_false h5).symm

theorem pair_case (hp : (Shape.node n (nodes x)).Pruned) (hi : Inputs x w)
    (hn : n = 3) (hl : (Shape.live (nodes x)).card = 2)
    (hh : (Shape.high (nodes x)).card = 2)
    (ho : (Shape.ones (nodes x)).card ≠ 1) : Chosen x w := by
  obtain ⟨e,h0,h1,h2,h3⟩ := trio_pair hp hn hl hh ho
  obtain ⟨hz,hv⟩ := folded_dead hi _ h3
  obtain ⟨s,t,hr⟩ := two_high_L (ω:=fun i => minimum (x i)) (folded hi) e
    ((kept_odd hp _).mpr h0) ((kept_odd hp _).mpr h1) (mt (kept_odd hp _).mp h2)
    hz hv (folded_min hi hp _ h0) (folded_min hi hp _ h1)
  apply accept_slots hi hp hr (fun _ => le_rfl)
  intro d
  exact ⟨by norm_num,fun _ h => by omega,fun _ h => by omega,fun _ _ h => by omega,
    fun _ _ _ => le_rfl,fun _ _ _ h => (ho h).elim⟩

theorem active_case (hp : (Shape.node n (nodes x)).Pruned) (hi : Inputs x w)
    (hn : n = 3) (hl : (Shape.live (nodes x)).card = 2)
    (hh : (Shape.high (nodes x)).card = 2)
    (ho : (Shape.ones (nodes x)).card = 1) : Chosen x w := by
  obtain ⟨e,h0,h1,h2,h3⟩ := trio_active hp hn hl hh ho
  obtain ⟨hz,hv⟩ := folded_dead hi _ h3
  have hp0 : High (folded hi (e 0)) (raised (x (e 0))) := by
    change Odd (x (e 0)).n at h0
    rw [raised,ite_eq_left h0]
    exact (folded_min hi hp _ h0).high
  obtain ⟨s,t,hr⟩ := active_low (ω:=fun i => raised (x i)) (folded hi) e
    ((kept_odd hp _).mpr h0) ((kept_odd hp _).mpr h1) (mt (kept_odd hp _).mp h2)
    hz hv hp0 (folded_credit hi hp _ h2)
  apply accept_slots hi hp hr (fun i => minimum_raised _)
  intro d
  refine ⟨by norm_num,fun _ h => by omega,fun _ _ => by norm_num,fun _ _ h => by omega,
    fun _ _ _ => by norm_num,fun _ _ _ _ => ⟨le_rfl,?_⟩⟩
  intro i he
  rw [raised,ite_eq_right (Nat.not_odd_iff_even.mpr he)]
  split
  · norm_num
  · rename_i hh0
    exact ⟨le_rfl,fun ha => (hh0 ha).elim⟩

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
namespace Arbor.OrientSign
open Chart GlobalTree

variable {n k : ℕ} {x : Fin n → Stage} {w : Grands x (Jet.Vec (k+1))}

theorem choose_all (hp : (Shape.node n (nodes x)).Pruned) (hi : Inputs x w) :
    Chosen x w := by
  by_cases h : (n = 1 ∨ n = 3) ∧ (Shape.live (nodes x)).card = 1
  · exact mirror_case hp hi h.1 h.2
  have hm := fun hn hl => h ⟨hn,hl⟩
  by_cases hn : n = 3
  · by_cases h1 : (Shape.high (nodes x)).card = 1
    · exact one_case hp hi hn (hm (.inr hn)) h1
    by_cases hl : (Shape.live (nodes x)).card = 2
    · by_cases h2 : (Shape.high (nodes x)).card = 2
      · by_cases ho : (Shape.ones (nodes x)).card = 1
        · exact active_case hp hi hn hl h2 ho
        exact pair_case hp hi hn hl h2 ho
      by_cases h3 : (Shape.high (nodes x)).card = 3
      · exact both_case hp hi hn hl h3
      exact ordinary_case hp hi hm (fun _ => h1) (fun _ _ => h2) (fun _ _ => h3)
    exact ordinary_case hp hi hm (fun _ => h1) (fun _ a => (hl a).elim) (fun _ a => (hl a).elim)
  exact ordinary_case hp hi hm (fun a => (hn a).elim) (fun a => (hn a).elim) (fun a => (hn a).elim)

theorem select (request : Request) : Select (managed request) := by
  intro n k x _ hp _ w hi
  obtain ⟨s,t,χ,ω,hr,hd,hf⟩ := choose_all hp hi
  exact ⟨s,t,χ,ω,hr,zero_le_one.trans hd.basic,fun i => (hf i).nonneg,
    hd,True.intro,hf⟩

end Arbor.OrientSign
end
end
