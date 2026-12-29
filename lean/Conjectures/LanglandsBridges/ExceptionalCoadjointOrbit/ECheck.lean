import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EBlocks
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EicCommon

noncomputable section
open scoped Classical
namespace ECO.Rank8

def special : Vec 8 := ![1,0,1,0,1,1,1,1]

inductive Row where
  | cart (q : Fin 8)
  | neg (v : Vec 8)
  | extra

def rows (d : ℕ) : List Row :=
  if d = 1 then (List.finRange 8).map Row.cart
  else (eBlock (d - 1)).map Row.neg ++ (if d = 6 then [Row.extra] else [])

def entry : Row → Vec 8 → ℤ
  | .cart q, u => -EIC.ip u (e q)
  | .neg v, u => if ∃ q : Fin 8, u - v = e q then EIC.sign ℤ u v else 0
  | .extra, u => if u = special then 1 else 0

-- The coefficient of each column in an integer linear combination of rows.
def combine : List ℤ → List Row → Vec 8 → ℤ
  | m :: ms, r :: rs, u => m * entry r u + combine ms rs u
  | _, _, _ => 0

-- One row of the left inverse for each column, checked modulo five.
def verify (cols : List (Vec 8)) (rs : List Row) :
    List (Vec 8) → List (List ℤ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | v :: vs, l :: ls =>
    decide (∀ u ∈ cols, combine l rs u % 5 = if u = v then 1 else 0) && verify cols rs vs ls

private theorem verified {cols vs : List (Vec 8)} {rs : List Row} {ls : List (List ℤ)}
    (h : verify cols rs vs ls = true) {v : Vec 8} (hv : v ∈ vs) :
    ∃ l : List ℤ, ∀ u ∈ cols, combine l rs u % 5 = if u = v then 1 else 0 := by
  induction vs generalizing ls with
  | nil => simp at hv
  | cons w ws ih =>
    cases ls with
    | nil => simp [verify] at h
    | cons l ls =>
      rw [verify, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hv with rfl | hm
      · exact ⟨l, h.1⟩
      · exact ih h.2 hm

variable {k : Type} [Field k]

private theorem combine_zero (S : Finset (Vec 8)) (x : Vec 8 → k) {rs : List Row}
    (h : ∀ r ∈ rs, ∑ u ∈ S, (entry r u : k) * x u = 0) (l : List ℤ) :
    ∑ u ∈ S, (combine l rs u : k) * x u = 0 := by
  induction l generalizing rs with
  | nil => simp [combine]
  | cons m ms ih =>
    cases rs with
    | nil => simp [combine]
    | cons r rs =>
      have hr := h r (List.mem_cons_self ..)
      have hs := ih (rs := rs) (fun s hs => h s (List.mem_cons_of_mem r hs))
      simp only [combine, Int.cast_add, Int.cast_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum, hr, hs, mul_zero, add_zero]

theorem block_zero [CharP k 5] {d : ℕ} {ls : List (List ℤ)}
    (h : verify (eBlock d) (rows d) (eBlock d) ls = true) (x : Vec 8 → k)
    (hx : ∀ r ∈ rows d, ∑ u ∈ (eBlock d).toFinset, (entry r u : k) * x u = 0)
    {v : Vec 8} (hv : v ∈ eBlock d) : x v = 0 := by
  obtain ⟨l, hl⟩ := verified h hv
  have hc := combine_zero _ x hx l
  have hm (z : ℤ) : (z : k) = ((z % 5 : ℤ) : k) := CharP.intCast_eq_intCast_mod k 5
  rw [Finset.sum_eq_single_of_mem v (List.mem_toFinset.mpr hv)] at hc
  · rw [hm, hl v hv, ite_eq_left rfl,
      Int.cast_one, one_mul] at hc
    exact hc
  · intro u hu huv
    rw [hm, hl u (List.mem_toFinset.mp hu),
      ite_eq_right huv, Int.cast_zero, zero_mul]

end ECO.Rank8
