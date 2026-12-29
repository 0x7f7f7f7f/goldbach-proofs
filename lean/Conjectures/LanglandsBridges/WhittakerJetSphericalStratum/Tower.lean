import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Coordinates
import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Dimension

/-! A triangular system with constant linear blocks and polynomial remainders. -/
noncomputable section
open scoped Classical
namespace WJS

abbrev Grid (M : ℕ) (I : Type) := Fin M × I
variable {M : ℕ} {I k : Type} [Field k]

def row (x : Grid M I → k) (j : Fin M) := fun i => x (j,i)
def cut (x : Grid M I → k) (j : ℕ) := fun w : Grid M I => if w.1.val < j then x w else 0
def put (x : Grid M I → k) (j : ℕ) (u : I → k) :=
  fun w : Grid M I => if w.1.val = j then u w.2 else x w
def drop (x : Grid M I → k) (j : ℕ) := fun w : Grid M I => if w.1.val = j then 0 else x w
def tower (L : ℕ → Endo I k) (F : ℕ → (Grid M I → k) → I → k) : Set (Grid M I → k) :=
  {x | (∀ w, w.1.val = 0 → x w = 0) ∧
    ∀ j : Fin M, 0 < j.val → L j.val (row x j) = F j.val (cut x j.val)}

lemma regular_cut (j : ℕ) : Regular fun x : Grid M I → k => cut x j := by
  intro w
  by_cases h : w.1.val < j
  · simpa only [cut,ite_eq_left h] using (poly_var (k := k) w)
  · simpa only [cut,ite_eq_right h] using (poly_const (U := Grid M I) (0 : k))

lemma regular_row (j : Fin M) : Regular fun x : Grid M I → k => row x j :=
  fun i => poly_var (j,i)

lemma regular_put {U : Type} {f : (U → k) → Grid M I → k} {u : (U → k) → I → k}
    (j : ℕ) (hf : Regular f) (hu : Regular u) : Regular fun x => put (f x) j (u x) := by
  intro w
  by_cases h : w.1.val = j
  · simpa only [put,ite_eq_left h] using hu w.2
  · simpa only [put,ite_eq_right h] using hf w

lemma drop_cut (x : Grid M I → k) : drop x (M-1) = cut x (M-1) := by
  funext w
  by_cases h : w.1.val = M-1
  · simp [drop,cut,h]
  · simp [drop,cut,h,show w.1.val < M-1 by omega]

lemma put_drop (x : Grid M I → k) (j : ℕ) (u : I → k) :
    put (drop x j) j u = put x j u := by
  funext w
  by_cases h : w.1.val = j <;> simp [put,drop,h]

lemma drop_put (x : Grid M I → k) (j : ℕ) (u : I → k) :
    drop (put x j u) j = drop x j := by
  funext w
  by_cases h : w.1.val = j <;> simp [put,drop,h]

omit [Field k] in
lemma row_put (x : Grid M I → k) (j : Fin M) (u : I → k) :
    row (put x j.val u) j = u := by funext i; simp [row,put]

lemma cut_put (x : Grid M I → k) (j : Fin M) (u : I → k) :
    cut (put x (M-1) u) j.val = cut x j.val := by
  funext w
  by_cases h : w.1.val < j.val
  · simp [cut,put,h,show w.1.val ≠ M-1 by omega]
  · simp [cut,h]

namespace Tower
variable {L : ℕ → Endo I k} {F : ℕ → (Grid M I → k) → I → k}
  {x : Grid M I → k}

lemma fibre (hM : 2 ≤ M) (hx : x ∈ tower L F) (u : I → k) :
    put x (M-1) u ∈ tower L F ↔ L (M-1) u = F (M-1) (cut x (M-1)) := by
  let j : Fin M := ⟨M-1,by omega⟩
  have hr : row (put x (M-1) u) j = u := row_put x j u
  constructor
  · intro h
    have he := h.2 j (show 0 < M-1 by omega)
    rw [hr,cut_put] at he
    exact he
  · intro h
    constructor
    · intro w hw
      rw [put,ite_eq_right (show w.1.val ≠ M-1 by omega)]
      exact hx.1 w hw
    · intro i hi
      rw [cut_put]
      by_cases he : i = j
      · subst i
        rw [hr]
        exact h
      · have hn : i.val ≠ M-1 := fun hh => he (Fin.ext hh)
        have he' : row (put x (M-1) u) i = row x i := by funext b; simp [row,put,hn]
        rw [he']
        exact hx.2 i hi

variable [Fintype I]

lemma closed (L : ℕ → Endo I k) (hF : ∀ j, Regular (F j)) : ClosedSet (tower L F) := by
  refine Set.Subset.antisymm ?_ (MvPolynomial.zeroLocus_vanishingIdeal_le _)
  intro z hz
  constructor
  · intro w hw
    exact (poly_var w).vanish (S := tower L F) (fun _ hx => hx.1 w hw) hz
  · intro i hi
    funext b
    apply sub_eq_zero.mp
    exact (((linear_poly (L i.val)).comp (regular_row i) b).sub
      ((hF i.val).comp (regular_cut i.val) b)).vanish (S := tower L F)
      (fun y hy => sub_eq_zero.mpr (congrFun (hy.2 i hi) b)) hz

def base (L : ℕ → Endo I k) (F : ℕ → (Grid M I → k) → I → k) :=
  (fun x => drop x (M-1)) '' tower L F

def center (L : ℕ → Endo I k) (F : ℕ → (Grid M I → k) → I → k) (x : Grid M I → k) :=
  (coords (L (M-1))).solve (F (M-1) x)

lemma center_reg (L : ℕ → Endo I k) (hF : ∀ j, Regular (F j)) : Regular (center L F) :=
  (linear_poly _).comp (hF _)

lemma fiber_iff (hM : 2 ≤ M) (hx : x ∈ base L F) (u : I → k) :
    put x (M-1) u ∈ tower L F ↔ u - center L F x ∈ LinearMap.ker (L (M-1)) := by
  obtain ⟨y,hy,rfl⟩ := hx
  let j : Fin M := ⟨M-1,by omega⟩
  have he : L (M-1) (row y j) = F (M-1) (cut y (M-1)) := hy.2 j (show 0 < M-1 by omega)
  dsimp only
  rw [put_drop,fibre hM hy,LinearMap.mem_ker,map_sub,sub_eq_zero,center,drop_cut,
    ← he,Coordinates.solve_image]

lemma center_mem (hM : 2 ≤ M) (hx : x ∈ base L F) :
    put x (M-1) (center L F x) ∈ tower L F := by
  rw [fiber_iff hM hx,sub_self]
  exact Submodule.zero_mem _

lemma closed_base (L : ℕ → Endo I k) (hM : 2 ≤ M) (hF : ∀ j, Regular (F j)) :
    ClosedSet (base L F) := by
  refine Set.Subset.antisymm ?_ (MvPolynomial.zeroLocus_vanishingIdeal_le _)
  intro z hz
  have hreg : Regular (fun y => put y (M-1) (center L F y)) :=
    regular_put _ (fun w => poly_var w) (center_reg L hF)
  refine ⟨_,hreg.closed (closed L hF) (fun _ h => center_mem hM h) hz,?_⟩
  dsimp only
  rw [drop_put]
  funext w
  by_cases hw : w.1.val = M-1
  · rw [drop,ite_eq_left hw]
    symm
    apply (poly_var w).vanish _ hz
    rintro _ ⟨y,_,rfl⟩
    simp [drop,hw]
  · simp [drop,hw]

lemma translate (L : ℕ → Endo I k) (hM : 2 ≤ M) (hF : ∀ j, Regular (F j)) :
    ∃ f : I → MvPolynomial (Grid M I) k, ∀ y ∈ base L F, ∀ u,
      (put y (M-1) u ∈ tower L F ↔
       (fun i => u i - MvPolynomial.eval y (f i)) ∈ LinearMap.ker (L (M-1))) := by
  have h := center_reg L hF
  unfold Regular Poly at h
  choose f hf using h
  refine ⟨f,fun y hy u => ?_⟩
  simp only [hf]
  exact fiber_iff hM hy u

end Tower
end WJS
