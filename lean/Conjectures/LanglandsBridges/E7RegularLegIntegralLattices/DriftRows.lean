import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Outside

noncomputable section
namespace ERL.Saturation

variable {K : Type} [Field K]

def mat (c : K) (v : J → K) : J → K :=
  ![v 1,
    v 2,
    v 3,
    -v 4 - v 5,
    -v 6 - v 7,
    -v 7,
    -v 8,
    -v 8 - v 9,
    -v 11,
    -v 10 - v 11,
    -v 12 - v 13,
    -v 13 - v 14,
    -v 15,
    -v 15 - v 16,
    -v 16,
    -v 17,
    -v 17 + v 18,
    v 19,
    -v 19 + v 20,
    -v 21 + v 22,
    -c * v 0 - v 22,
    v 23,
    c * v 1 - v 23,
    -c * v 2 - v 24,
    c * v 3 + v 25,
    -c * v 4 + v 26,
    c * v 6]

private def entries : J → I → Option (J × Bool) :=
  ![![none, none, none, none, none, some (1, true), none],
    ![none, none, none, none, some (2, true), none, none],
    ![some (3, true), none, none, none, none, none, none],
    ![none, some (5, false), some (4, false), none, none, none, none],
    ![none, some (7, false), none, some (6, false), none, none, none],
    ![none, none, some (7, false), none, none, none, none],
    ![none, some (8, false), none, none, none, none, none],
    ![some (9, false), none, none, some (8, false), none, none, none],
    ![some (11, false), none, none, none, none, none, none],
    ![none, none, none, some (11, false), some (10, false), none, none],
    ![none, none, none, some (13, false), none, some (12, false), none],
    ![none, none, some (14, false), none, some (13, false), none, none],
    ![none, none, none, some (15, false), none, none, none],
    ![none, none, some (16, false), none, none, some (15, false), none],
    ![none, none, none, none, some (16, false), none, none],
    ![none, none, some (17, false), none, none, none, none],
    ![some (18, true), none, none, none, none, some (17, false), none],
    ![some (19, true), none, none, none, none, none, none],
    ![none, some (20, true), none, none, none, some (19, false), none],
    ![none, some (22, true), none, none, some (21, false), none, none],
    ![none, none, none, none, none, some (22, false), some (0, false)],
    ![none, some (23, true), none, none, none, none, none],
    ![none, none, none, none, some (23, false), none, some (1, true)],
    ![some (24, false), none, none, none, none, none, some (2, false)],
    ![none, none, some (25, true), none, none, none, some (3, true)],
    ![none, none, none, some (26, true), none, none, some (4, false)],
    ![none, none, none, none, none, none, some (6, true)]]

private def opRoot (r : I) : L := if r = 6 then beta else -e r

private def verified (a b : L) : Option (J × Bool) → Bool
  | none => decide (¬ (D (b-a) (b-a) = 1 ∧ (b-a) 6 = 1))
  | some (j, p) => decide (b-a = key j) && (p == decide (D a (b-a) % 2 = 0))

set_option maxHeartbeats 10000000 in
private theorem check_entries : ∀ i : J, ∀ r : I,
    verified (opRoot r) (key i) (entries i r) = true := by decide +kernel

private def decode (v : J → K) : Option (J × Bool) → K
  | none => 0
  | some (j, p) => if p then v j else -v j

private theorem decode_eq (n : L → K) (a b : L) (m : Option (J × Bool))
    (hm : verified a b m = true) :
    sign K a (b-a) * readOut n (b-a) = decode (n ∘ key) m := by
  rcases m with _|⟨j,p⟩
  · have ho : ¬out (b-a) := by
      simpa only [verified, decide_eq_true_eq, out, Rt] using hm
    rw [readOut, ite_eq_right ho, mul_zero]
    rfl
  · simp only [verified, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    rw [readOut, ite_eq_left (hm.1.symm ▸ outside j), sign, decode, hm.2, Function.comp_apply]
    simp [hm.1]

private theorem apply_row (c : K) (v : J → K) (i : J) :
    (∑ r : Fin 6, decode v (entries i r.castSucc)) + c * decode v (entries i 6) = mat c v i := by
  fin_cases i <;> simp [Fin.sum_univ_succ, entries, decode, mat] <;> ring

theorem drift_mat (c : K) (n : L → K) :
    drift c n ∘ key = mat c (n ∘ key) := by
  funext i
  have h (r : I) := decode_eq n _ _ _ (check_entries i r)
  rw [Function.comp_apply, drift, ← apply_row]
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    have hr : opRoot r.castSucc = -e r.castSucc := by
      rw [opRoot, ite_eq_right]
      exact Fin.castSucc_ne_last r
    have he := h r.castSucc
    rwa [hr, sub_neg_eq_add] at he
  · exact congrArg (c * ·) (h 6)

end ERL.Saturation
