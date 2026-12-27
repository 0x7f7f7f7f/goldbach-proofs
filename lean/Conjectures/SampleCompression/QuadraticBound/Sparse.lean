import Conjectures.SampleCompression.QuadraticBound.Prediction
import Conjectures.SampleCompression.QuadraticBound.TeachingCode

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Teaching.Sparse
open SampleCompression.Potential SampleCompression.Prefix SampleCompression.RootEdges
  Prediction TraceEntropy Positive Finset OneInclusion OneInclusion.Row
variable {n m d : ℕ} {H Z : Type*}

def pack (x : Mask n) : Row n := (unpack_surjective x).choose

@[simp] theorem unpack_pack (x : Mask n) : unpack (pack x) = x :=
  (unpack_surjective x).choose_spec

theorem unpack_injective : Function.Injective (unpack (n := n)) := by
  intro x y h
  induction x with
  | nil => cases y; rfl
  | cons a x ih =>
    cases y with
    | cons b y =>
      have hb : a = b := by simpa [unpack] using congrFun h 0
      have ht : unpack x = unpack y := by
        funext i
        simpa [unpack] using congrFun h i.succ
      rw [hb, ih ht]

@[simp] theorem pack_unpack (x : Row n) : pack (unpack x) = x :=
  unpack_injective (unpack_pack _)

def flip (x c : Mask n) : Mask n := fun i => xor (x i) (c i)

theorem flip_flip (x c : Mask n) : flip (flip x c) c = x := by
  funext i
  unfold flip
  cases x i <;> cases c i <;> rfl

theorem vc_flip (Y : H → Mask n) (hv : VC Y d) (c : Mask n) :
    VC (fun h => flip (Y h) c) d := by
  intro s hs
  apply hv s
  intro y
  obtain ⟨x, ⟨h,hx⟩,ha⟩ := hs (pack (flip (unpack y) c))
  refine ⟨pack (Y h), ⟨h,unpack_pack _⟩, (unpack_agree _ _ _).mpr ?_⟩
  intro i hi
  have he := (unpack_agree _ _ _).mp ha i hi
  rw [hx, unpack_pack] at he
  rw [unpack_pack]
  unfold flip at he
  cases hc : c i <;> simpa [hc] using he

theorem width_unpack (x : Row n) : width (unpack x) = size x := by
  apply (Nat.cast_injective (R := ℝ))
  rw [width_sum]
  induction x with
  | nil => simp [size]
  | cons a x ih =>
    rw [Fin.sum_univ_succ]
    simp only [unpack, Fin.cons_succ, Fin.cons_zero, ih, size, Nat.cast_add]
    cases a <;> simp [add_comm]

theorem flip_size (x c : Mask n) :
    (size (pack (flip x c)) : ℝ) = Prediction.distance x c := by
  rw [← width_unpack, unpack_pack, width_sum]
  apply sum_congr rfl
  intro i _
  unfold flip mismatch
  cases x i <;> cases c i <;> rfl

theorem pack_read (s : Row n) (x y : Mask n)
    (he : RootEdges.read id (unpack s) x = RootEdges.read id (unpack s) y) :
    (selected s).read (pack x) = (selected s).read (pack y) := by
  have agree : Agree s (pack x) (pack y) := by
    rw [unpack_agree, unpack_pack, unpack_pack]
    intro i hi
    simpa [RootEdges.read, hi] using congrFun he i
  generalize pack x = a at *
  generalize pack y = b at *
  clear he x y
  induction s with
  | nil => cases a; cases b; rfl
  | cons e s ih =>
    cases a with
    | cons u a =>
      cases b with
      | cons v b =>
        rw [Agree] at agree
        cases e
        · exact ih _ _ agree.2
        · exact congrArg₂ cons (agree.1 rfl) (ih _ _ agree.2)

theorem mem_ones (x : Row n) (i : Fin n) :
    i ∈ ones x ↔ unpack x i = true := by
  induction x with
  | nil => exact i.elim0
  | cons b x ih =>
    cases i using Fin.cases with
    | zero => simp [zero_ones, unpack]
    | succ i => simp [succ_ones, unpack, ih]

def displaced (x c : Mask n) := pack (flip x c)

def chosen (x c : Mask n) (κ : ℕ) : Mask n :=
  if size (displaced x c) ≤ κ then c else x

theorem small (x c : Mask n) (κ : ℕ) : size (displaced x (chosen x c κ)) ≤ κ := by
  unfold chosen
  split
  · assumption
  · have h : (size (displaced x x) : ℝ) = 0 := by
      rw [displaced, flip_size]
      simp [Prediction.distance, mismatch]
    rw [Nat.cast_eq_zero] at h
    simp [h]

def family (Y : H → Mask n) (c : Mask n) (κ : ℕ) (u : Row n) :=
  size u ≤ κ ∧ ∃ h, unpack u = flip (Y h) c

def entry (A : Design) (Y : H → Mask n) (hv : VC Y A.d) (c : H → Mask n) (h : H) :
    A.Entry n where
  F := family Y (chosen (Y h) (c h) A.κ) A.κ
  vc := vc_subfamily (vc_flip Y hv _) (fun _ hy => hy.2)
  sparse := fun _ hy => hy.1
  x := displaced (Y h) (chosen (Y h) (c h) A.κ)
  hx := ⟨small _ _ _, h, unpack_pack _⟩

theorem entry_eq (A : Design) (Y : H → Mask n) (hv : VC Y A.d)
    (c : H → Mask n) (i j : H) (hy : Y i = Y j) (hc : c i = c j) :
    entry A Y hv c i = entry A Y hv c j := by
  unfold entry
  congr 1 <;> rw [hy,hc]

theorem family_eq (A : Design) (Y : H → Mask n) (hv : VC Y A.d)
    (c : H → Mask n) (i j : H) (hc : c i = c j)
    (hi : size (displaced (Y i) (c i)) ≤ A.κ) (hj : size (displaced (Y j) (c j)) ≤ A.κ) :
    (entry A Y hv c i).F = (entry A Y hv c j).F := by
  change family Y (chosen (Y i) (c i) A.κ) _ = family Y (chosen (Y j) (c j) A.κ) _
  rw [chosen, ite_eq_left hi, chosen, ite_eq_left hj, hc]

theorem entry_read (A : Design) (Y : H → Mask n) (hv : VC Y A.d)
    (c : H → Mask n) (i : H) (hi : size (displaced (Y i) (c i)) ≤ A.κ) :
    (entry A Y hv c i).x = pack (flip (Y i) (c i)) := by
  change displaced (Y i) (chosen (Y i) (c i) A.κ) = _
  rw [chosen, ite_eq_left hi]
  rfl

variable [Fintype H] [DecidableEq Z]

def informationWeight (q : Law H) (z : H → Z) (Y : H → Mask n) (i : H) :=
  q.prob i * info q z Y i

def trainingWeight (q : Law H) (z : H → Z) (Y : H → Mask n) (i : H) :=
  q.prob i + informationWeight q z Y i

theorem information_nonneg (q : Law H) (z : H → Z) (Y : H → Mask n) (i : H) :
    0 ≤ informationWeight q z Y i := mul_nonneg (q.nonneg i) (info_nonneg _ _ _ _)

theorem training_nonneg (q : Law H) (z : H → Z) (Y : H → Mask n) (i : H) :
    0 ≤ trainingWeight q z Y i := add_nonneg (q.nonneg i) (information_nonneg _ _ _ _)

def primary (κ : ℕ) (Y c : H → Mask n) (i : H) :=
  κ < size (displaced (Y i) (c i))

def exceptionCharge (q : Law H) (z : H → Z) (Y c : H → Mask n) (κ : ℕ) :=
  ∑ i, if κ < size (displaced (Y i) (c i)) then informationWeight q z Y i else 0

def allowance (n m d κ : ℕ) (H₀ : ℝ) :=
  (((n:ℝ)-m) * (d * (1 + H₀))) / (((m:ℝ)+1)*((κ:ℝ)+1))

theorem sparse_predictor [Fintype Z] (q : Law H) (z : H → Z)
    (Y : H → Mask n) (hv : VC Y d) (hm : m ≤ n) (κ : ℕ) :
    ∃ (g : Mask n) (c : H → Mask n),
      width g = m ∧
      determines (fun i => (z i, RootEdges.read Y g i)) c ∧
      exceptionCharge q z Y c κ ≤ allowance n m d κ (cond q z Y) := by
  let w := trainingWeight q z Y
  obtain ⟨g, hg, h⟩ := common_predictor hv z w (training_nonneg _ _ _) hm
  let c := prediction Y z w g
  refine ⟨g, c, hg, ?_, ?_⟩
  · intro i j he
    obtain ⟨hz, hr⟩ := Prod.mk.inj he
    unfold c prediction
    rw [hz, hr]
  have hsum : ∑ i, w i = 1 + cond q z Y := by
    unfold w trainingWeight informationWeight
    rw [sum_add_distrib, q.total, info_sum]
  rw [hsum] at h
  have hle : ((κ:ℝ)+1) * exceptionCharge q z Y c κ ≤
      ∑ i, w i * Prediction.distance (Y i) (c i) := by
    rw [exceptionCharge, mul_sum]
    apply sum_le_sum
    intro i _
    rw [← flip_size, mul_comm ((κ:ℝ)+1)]
    split
    next hi =>
      have hx : (κ:ℝ)+1 ≤ (size (displaced (Y i) (c i)) : ℝ) := by
        exact_mod_cast (show κ+1 ≤ _ from hi)
      exact mul_le_mul (le_add_of_nonneg_left (q.nonneg i)) hx
        (by positivity) (training_nonneg _ _ _ _)
    next =>
      rw [zero_mul]
      exact mul_nonneg (training_nonneg _ _ _ _) (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < ((m:ℝ)+1)*((κ:ℝ)+1))).mpr
  rw [mul_comm, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (m:ℝ)+1)).trans h

end SampleCompression.Teaching.Sparse
end
