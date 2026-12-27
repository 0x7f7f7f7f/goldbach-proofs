import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastSlice

/-!
用剩余行的同向步代替图上的割。只有代价恰好不变的步需要新读数分辨，
而这种步的整数绝对值和必为偶数。
-/
noncomputable section
namespace ContrastEven

open ContrastFrames ContrastExchange Finset
open scoped Classical

variable {m k : ℕ}

def size (x : Row m) := ∑ i, |x i|

def box (x y z : Row m) :=
  ∀ i, x i ≤ z i ∧ z i ≤ y i ∨ y i ≤ z i ∧ z i ≤ x i

def along (x y d : Row m) :=
  ∀ i, 0 ≤ d i ∧ d i ≤ y i - x i ∨ y i - x i ≤ d i ∧ d i ≤ 0

/-- 每个使旧坐标增长的差都容许一步。新坐标只需看见其中的偶长度步。 -/
def cover (R : Row m → Prop) (f : Row m →+ ℤ) (B : Row m →+ Row k) :=
  ∀ x y, R x → R y → f x < f y →
    ∃ d, along x y d ∧ f d = 1 ∧ (Even (size d) → B d ≠ 0) ∧
      ∀ z, R z → R (z+d) ∧ R (z-d)

theorem positive (x : Row m) : 0 ≤ size x := sum_nonneg fun _ _ => abs_nonneg _

theorem exchange {x y d : Row m} (h : along x y d) :
    size (x+d) + size (y-d) ≤ size x + size y := by
  unfold size
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hh := h i
  simp only [Pi.add_apply, Pi.sub_apply, abs_eq_max_neg]
  omega

theorem slide {x y z d : Row m} (hd : along x y d) (h : box x (y-d) z) :
    box x y z ∧ box x y (z+d) ∧ along z y d := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩ <;>
    have a := hd i <;> have b := h i <;> simp only [Pi.sub_apply] at b
  · omega
  · simp only [Pi.add_apply]; omega
  omega

theorem parity {x d : Row m} (e : size (x+d) = size x) : Even (size d) := by
  have even (i : Fin m) : ∃ t : ℤ, |d i| + |x i| - |(x+d) i| = t+t := by
    refine ⟨(|d i| + |x i| - |(x+d) i|) / 2, ?_⟩
    simp only [Pi.add_apply,abs_eq_max_neg]
    omega
  choose t ht using even
  use ∑ i, t i
  have he := sum_congr (s₁ := univ) rfl (fun i _ => ht i)
  simp only [sum_sub_distrib,sum_add_distrib] at he
  unfold size at e
  rwa [e,add_sub_cancel_right] at he

variable {R : Row m → Prop} {f : Row m →+ ℤ} {B : Row m →+ Row k}
  {M : ℤ} {x y : Row m}

theorem endpoints (h : ∃ z, R z) (f : Row m →+ ℤ) :
    ∃ M x y, R x ∧ R y ∧ size x = M ∧ size y = M ∧
      (∀ z, R z → M ≤ size z) ∧
      ∀ z, R z → size z = M → f x ≤ f z ∧ f z ≤ f y := by
  obtain ⟨w,hw⟩ := h
  have low (t) : (∃ z, R z ∧ size z = t) → 0 ≤ t := by
    rintro ⟨z,_,rfl⟩
    exact positive _
  obtain ⟨M,⟨v,hv,ev⟩,hm⟩ := Int.exists_least_of_bdd
    (P := fun t => ∃ z, R z ∧ size z = t) ⟨0,low⟩ ⟨_,w,hw,rfl⟩
  let s := {z | R z ∧ size z = M}
  let I := ↥(Finset.Icc (-M) M)
  have fin : s.Finite := by
    refine (Set.finite_range (fun t : Fin m → I => fun i => (t i).val)).subset ?_
    intro z hz
    have small (i) : z i ∈ Finset.Icc (-M) M := by
      rw [mem_Icc,← abs_le,← (show size z = M from hz.2)]
      exact single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (mem_univ _)
    exact ⟨fun i => ⟨_,small i⟩,rfl⟩
  have ne : fin.toFinset.Nonempty := ⟨v,fin.mem_toFinset.mpr ⟨hv,ev⟩⟩
  obtain ⟨x,hx,hl⟩ := exists_min_image fin.toFinset f ne
  obtain ⟨y,hy,hr⟩ := exists_max_image fin.toFinset f ne
  obtain ⟨rx,ex⟩ := fin.mem_toFinset.mp hx
  obtain ⟨ry,ey⟩ := fin.mem_toFinset.mp hy
  refine ⟨M,x,y,rx,ry,ex,ey,fun z hz => hm _ ⟨z,hz,rfl⟩,fun z hz ez => ?_⟩
  exact ⟨hl _ (fin.mem_toFinset.mpr ⟨hz,ez⟩),hr _ (fin.mem_toFinset.mpr ⟨hz,ez⟩)⟩

/-- 远离最优区间一个单位，必须至少多付一个单位代价。 -/
theorem outside (rules : cover R f B) (rx : R x) (ry : R y) (ex : size x = M) (ey : size y = M)
    (base : ∀ z, R z → M ≤ size z) (bounds : ∀ z, R z → size z = M → f x ≤ f z ∧ f z ≤ f y)
    (t : ℤ) (z : Row m) (hz : R z) : M + gap (f x) (f y) t ≤ size z + |t-f z| := by
  suffices both : ∀ n : ℕ, ∀ a, R a → size a ≤ M + (n : ℤ) →
      f x - f a ≤ size a - M ∧ f a - f y ≤ size a - M by
    have lo := base z hz
    have q := both (size z - M).toNat z hz (by omega)
    unfold gap
    simp only [abs_eq_max_neg]
    omega
  intro n
  induction n with
  | zero =>
    intro a ha h
    have ge := base a ha
    have q := bounds a ha (by omega)
    omega
  | succ n ih =>
    intro a ha h
    have ge := base a ha
    constructor
    · by_cases lt : f a < f x
      · obtain ⟨d,hd,ed,_,step⟩ := rules a x ha rx lt
        have hx := (step x rx).2
        have ha' := (step a ha).1
        have e := exchange hd
        have g := base _ hx
        have strict : M < size (x-d) := by
          by_contra! bad
          have small := (bounds _ hx (by omega)).1
          rw [map_sub] at small
          omega
        have res := (ih _ ha' (by omega)).1
        rw [map_add] at res
        omega
      omega
    by_cases lt : f y < f a
    · obtain ⟨d,hd,ed,_,step⟩ := rules y a ry ha lt
      have hy := (step y ry).1
      have ha' := (step a ha).2
      have e := exchange hd
      have g := base _ hy
      have strict : M < size (y+d) := by
        by_contra! bad
        have large := (bounds _ hy (by omega)).2
        rw [map_add] at large
        omega
      have res := (ih _ ha' (by omega)).2
      rw [map_sub] at res
      omega
    omega

end ContrastEven
