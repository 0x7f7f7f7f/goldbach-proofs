import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.Common

namespace GS03Support
noncomputable section
open Finset TH
open scoped Classical

variable {N L H : ℕ} {o : ℕ → ℕ}

def fill (L H : ℕ) (o : ℕ → ℕ) (v : ℕ → Seq) (x : ℕ) : ℝ :=
  ∑ j ∈ range (2*H), slide (o j) L (v j) x

def reflIdx (H j : ℕ) := 2*H-1-j

lemma revIdx {j : ℕ} (hj : j < 2*H) :
    reflIdx H j < 2*H ∧ reflIdx H (reflIdx H j) = j := by
  unfold reflIdx
  omega

lemma sum_reflIdx {α : Type} [AddCommMonoid α] (f : ℕ → α) :
    (∑ j ∈ range (2*H), f j) = ∑ j ∈ range (2*H), f (reflIdx H j) := by
  refine sum_bij (fun j _ => reflIdx H j) (fun j hj => mem_range.mpr (revIdx (mem_range.mp hj)).1)
    ?_ ?_ ?_
  · intro i hi j hj e
    simpa only [(revIdx (mem_range.mp hi)).2, (revIdx (mem_range.mp hj)).2] using congrArg (reflIdx H) e
  · intro i hi
    exact ⟨_,mem_range.mpr (revIdx (mem_range.mp hi)).1,(revIdx (mem_range.mp hi)).2⟩
  · intro i hi
    rw [(revIdx (mem_range.mp hi)).2]

lemma slide_rev (ho : Seating N L H o) {j : ℕ} (hj : j < 2*H)
    (u : Seq) (x : ℕ) (hx : x ∈ Icc 1 N) :
    slide (o (reflIdx H j)) L u (N+1-x) = slide (o j) L (rev L u) x := by
  have he : o j + L + o (reflIdx H j) = N := ho.symm j hj
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
  unfold slide rev
  split_ifs with h h'
  · congr 1; omega
  · omega
  · omega
  · rfl

lemma fill_rev (ho : Seating N L H o) (v : ℕ → Seq) {x : ℕ} (hx : x ∈ Icc 1 N) :
    fill L H o v (N+1-x) = fill L H o (fun j => rev L (v (reflIdx H j))) x := by
  unfold fill
  rw [sum_reflIdx]
  exact sum_congr rfl fun j hj => slide_rev ho (mem_range.mp hj) _ _ hx

lemma fill_on (ho : Seating N L H o) (u : ℕ → Seq) {i x : ℕ}
    (hi : i < 2*H) (hx : o i < x ∧ x ≤ o i + L) :
    fill L H o u x = u i (x-o i) := by
  unfold fill
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · exact ite_eq_left hx
  intro j hj hji
  have hj' := mem_range.mp hj
  unfold slide
  split
  · rcases lt_or_gt_of_ne hji with hl|hl
    · have := ho.sep j i hl hi
      omega
    · have := ho.sep i j hl hj'
      omega
  · rfl

lemma slide_mass (p L : ℕ) (u : Seq) (x : ℕ) :
    mass (slide p L u) x = mass u (min L (x-p)) := by
  unfold mass
  have hh : (Ioc p (min x (p+L))) ⊆ Icc 1 x := by
    intro y hy; simp only [mem_Ioc,mem_Icc] at *; omega
  rw [← sum_subset (f := slide p L u) hh (by
    intro y hy hn
    simp only [mem_Ioc,mem_Icc] at hy hn
    exact ite_eq_right (by omega))]
  refine sum_bij (fun y _ => y-p) ?_ ?_ ?_ ?_
  · intro y hy; simp only [mem_Ioc,mem_Icc] at *; omega
  · intro y hy z hz; simp only [mem_Ioc] at *; omega
  · intro y hy
    simp only [mem_Icc] at hy
    exact ⟨p+y,mem_Ioc.mpr (by omega), by omega⟩
  · intro y hy
    simp only [mem_Ioc] at hy
    exact ite_eq_left (by omega)

end
end GS03Support

namespace GS03Support
noncomputable section
open Finset TH
open scoped Classical

variable {N L H q : ℕ} {o : ℕ → ℕ}

lemma seating_exists (hh : 1 ≤ H) (hN : 2*H*L ≤ N) (hg : N+2 ≤ 2*H*L + 2*H) :
    ∃ o : ℕ → ℕ, Seating N L H o := by
  let u := (N-2*H*L)/2
  have hu : u ≤ H-1 := by unfold u; omega
  let a (i : ℕ) := i*L + min i u
  have hstep (i : ℕ) : a i + L ≤ a (i+1) ∧ a (i+1) ≤ a i + L + 1 := by
    unfold a; rw [Nat.succ_mul]; omega
  have hm (i : ℕ) (hi : i < H) : a i + L ≤ H*L + u := by
    have he := Nat.mul_le_mul_right L (show i+1 ≤ H by omega)
    rw [Nat.succ_mul] at he
    unfold a; omega
  have h₁ : 2*(H*L + u) ≤ N ∧ N ≤ 2*(H*L+u)+1 := by
    rw [mul_assoc] at hN hg
    unfold u; rw [mul_assoc]; omega
  let o (i : ℕ) := if i < H then a i else N-L-a (2*H-1-i)
  have hfit (j : ℕ) (hj : j < 2*H) : o j + L ≤ N := by
    unfold o
    split
    · have := hm j (by omega)
      omega
    · have := hm (2*H-1-j) (by omega)
      omega
  have step (i : ℕ) (hi : i+1 < 2*H) :
      o i + L ≤ o (i+1) ∧ o (i+1) ≤ o i + L + 1 := by
    by_cases hl : i+1 < H
    · simpa only [o,ite_eq_left hl,ite_eq_left (show i < H by omega)] using hstep i
    by_cases hc : i < H
    · have he : 2*H-1-(i+1) = i := by omega
      have ha : a i + L = H*L + u := by
        rw [← (show i+1=H by omega),Nat.succ_mul]
        unfold a; omega
      rw [show o i = a i from ite_eq_left hc,show o (i+1) = N-L-a (2*H-1-(i+1)) from ite_eq_right hl,he]
      omega
    · have he : 2*H-1-i = (2*H-1-(i+1))+1 := by omega
      have hu' := hm (2*H-1-i) (by omega)
      have ht := hstep (2*H-1-(i+1))
      rw [← he] at ht
      simp only [o,ite_eq_right hc,ite_eq_right hl]
      omega
  refine ⟨o,⟨by simp [o,a,show 0 < H by omega],hfit,?_,fun i hi => (step i hi).2,?_⟩⟩
  · intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      have ht := (step j hj).1
      by_cases e : i = j
      · rwa [e]
      · have := ih (by omega) (by omega)
        omega
  · intro i hi
    have he : 2*H-1-(2*H-1-i) = i := by omega
    unfold o
    rw [he]
    split_ifs with h h'
    · omega
    · have := hm i h; omega
    · have := hm (2*H-1-i) (by omega); omega
    · omega

lemma mass_diff {G : Seq} {v : ℝ} (hs : ∀ i ∈ Icc 1 N, |G i| ≤ v)
    {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ N) :
    |mass G y - mass G x| ≤ ((y:ℝ)-x)*v := by
  have he : Icc 1 x ∪ Ioc x y = Icc 1 y := by
    ext i; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  rw [mass,mass,← he,sum_union (by
    rw [disjoint_left]
    intro j hj hk
    simp only [mem_Icc,mem_Ioc] at *
    omega),add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => v) (fun j hj =>
    hs j (by simp only [mem_Icc,mem_Ioc] at *; omega))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hxy]

end
end GS03Support

namespace GS03Support
noncomputable section
open Finset TH
open scoped Classical

def value (q : ℕ) (U : Finset ℕ) (i : ℕ) : ℝ := (if i ∈ U then (q:ℝ) else 0) - 1

variable {N q L H d : ℕ} {o : ℕ → ℕ} {g : Seq}

lemma mass_congr {a b : Seq} (h : ∀ i ∈ Icc 1 N, a i = b i) {x : ℕ} (hx : x ≤ N) :
    mass a x = mass b x := sum_congr rfl fun i hi =>
  h i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans hx⟩)

lemma C_congr {a b : Seq} (h : ∀ i ∈ Icc 1 N, a i = b i) (k : ℕ) :
    C a N k = C b N k := by
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_Icc] at hi
  rw [h i (mem_Icc.mpr (by omega)), h (i+k) (mem_Icc.mpr (by omega))]

lemma train_dir (ho : Seating N L H o) (g : Seq) (p : Bool) {x : ℕ} (hx : x ∈ Icc 1 N) :
    dir N (train L H d o g) p x = fill L H o (fun _ => dir L (three d g) p) x := by
  cases p
  · rfl
  · exact fill_rev ho (fun _ => three d g) hx

lemma train_abs (ho : Seating N L H o) (g : Seq)
    (hg : ∀ i ∈ Icc 1 d, |g i| ≤ (1:ℝ)/4) (p : Bool) {x : ℕ} (hx : x ∈ Icc 1 N) :
    |dir N (train L H d o g) p x| ≤ 1 := by
  have h₁ (u y : ℕ) : |slide u d g y| ≤ 1/4 := by
    unfold slide
    split
    · exact hg _ (mem_Icc.mpr (by omega))
    · norm_num
  have h₂ (y : ℕ) : |three d g y| ≤ 1 :=
    (abs_sub _ _).trans ((add_le_add (h₁ 0 y) (h₁ (2*d) y)).trans (by norm_num))
  rw [train_dir ho _ _ hx]
  by_cases h : ∃ i < 2*H, o i < x ∧ x ≤ o i+L
  · obtain ⟨i,hi,hx⟩ := h
    rw [fill_on ho _ hi hx]
    cases p <;> exact h₂ _
  · have hz : fill L H o (fun _ => dir L (three d g) p) x = 0 :=
      sum_eq_zero fun j hj => ite_eq_right (fun hx => h ⟨j,mem_range.mp hj,hx⟩)
    rw [hz,abs_zero]; norm_num

end
end GS03Support
