import Conjectures.Collatz.InverseUniformGrowth.G037
section
 

noncomputable section
namespace MathFind.Signed
open MathFind.Bridge Finset Real
open scoped Classical

abbrev Layout := List (ℕ × ℕ)

def span (p : Layout) := (p.map Prod.fst).sum

def agrees : Layout → Word → Prop
  | [], _ => True
  | (t,r)::p, w => ones (w.take t) = r ∧ agrees p (w.drop t)

def rowMass (t r : ℕ) : ℝ := (Nat.choose t r : ℝ) * (3/4)^t * (1/3)^r

def layoutMass (p : Layout) := (p.map (fun a => rowMass a.1 a.2)).prod

theorem row_mass (t r : ℕ) :
    avg t (fun w => mark (ones w = r)) = rowMass t r := by
  induction t generalizing r with
  | zero => cases r <;> simp [avg,mark,ones,rowMass]
  | succ t ih =>
    rw [avg]
    cases r with
    | zero =>
      simp only [ones,Nat.succ_ne_zero,show mark False = 0 by simp [mark],avg_const,ih]
      simp [rowMass,pow_succ]
      ring
    | succ r =>
      simp only [ones,Nat.succ_inj,ih]
      simp only [rowMass,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

theorem mark_and (P Q : Prop) : mark (P ∧ Q) = mark P * mark Q := by
  by_cases h : P <;> simp [mark,h]

theorem merged_mass (p : Layout) :
    avg (span p) (fun w => mark (agrees p w)) = layoutMass p := by
  induction p with
  | nil => simp [span,avg,mark,agrees,layoutMass]
  | cons tr p ih =>
    obtain ⟨t,r⟩ := tr
    have ht : span ((t,r)::p) = t + span p := by simp [span]
    have hp : layoutMass ((t,r)::p) = rowMass t r * layoutMass p := by simp [layoutMass]
    rw [ht,hp,avg_cat]
    have he (u : Word) (hu : u.length = t) :
        avg (span p) (fun v => mark (agrees ((t,r)::p) (u++v))) =
          layoutMass p * mark (ones u = r) := by
      have hh (v : Word) :
          mark (agrees ((t,r)::p) (u++v)) = mark (ones u = r) * mark (agrees p v) := by
        rw [agrees,← hu,List.take_left,List.drop_left,mark_and]
      simp_rw [hh]
      rw [avg_mul,ih,mul_comm]
    rw [avg_eqOn t (g:=fun u => layoutMass p * mark (ones u = r)) he,
        avg_mul,row_mass,mul_comm]

def refinedMass (d : ℕ) (p : Layout) (c : Cell) :=
  atom d (span p) (fun w => mark (agrees p w)) c

theorem refine_nonneg (d : ℕ) (p : Layout) (c : Cell) :
    0 ≤ refinedMass d p c := atom_nonneg _ _ _ _ (fun _ => mark_nonneg _)

theorem refine_sum (d : ℕ) (p : Layout) :
    ∑ c ∈ cells d (span p), refinedMass d p c = layoutMass p :=
  (atom_sum d _ _).trans (merged_mass p)

theorem refine_absent {d : ℕ} {p : Layout} {c : Cell} (hc : c ∉ cells d (span p)) :
    refinedMass d p c = 0 := by
  unfold refinedMass atom
  refine (avg_eqOn _ (g := fun _ => 0) ?_).trans (avg_const _ _)
  intro w hw
  have ht : sig d (span p) w ≠ c := fun h => hc (h ▸ cell_mem d hw)
  rw [ite_eq_right ht]

theorem refine_cap (d : ℕ) (p : Layout) (t : Finset Cell) :
    ∑ c ∈ t, refinedMass d p c ≤ layoutMass p := by
  let u := cells d (span p)
  refine le_trans ?_ (refine_sum d p).le
  have he : ∑ c ∈ t with c ∈ u, refinedMass d p c = ∑ c ∈ t, refinedMass d p c :=
    sum_filter_of_ne (fun _ _ h => Classical.byContradiction fun hn => h (refine_absent hn))
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg (fun c hc => (mem_filter.mp hc).2)
    (fun _ _ _ => refine_nonneg _ _ _)


 
def conditional (d : ℕ) (p : Layout) (c : Cell) :=
  refinedMass d p c / layoutMass p

theorem cond_nonneg (d : ℕ) (p : Layout) (c : Cell) :
    0 ≤ conditional d p c := by
  have hp : 0 ≤ layoutMass p :=
    (sum_nonneg (s:=cells d (span p)) (fun i _ => refine_nonneg d p i)).trans
      (refine_sum d p).le
  exact div_nonneg (refine_nonneg _ _ _) hp

theorem cond_cap (d : ℕ) (p : Layout) (t : Finset Cell) :
    ∑ c ∈ t, conditional d p c ≤ 1 := by
  unfold conditional
  rw [← sum_div]
  have h := refine_cap d p t
  rcases (sum_nonneg (fun i _ => refine_nonneg _ _ i)).trans h |>.eq_or_lt with h0 | hp
  · rw [← h0,div_zero]
    norm_num
  · exact (div_le_iff₀ hp).mpr (by rwa [one_mul])

end MathFind.Signed
end
end
