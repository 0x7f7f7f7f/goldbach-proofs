import Conjectures.TriangleLogSaving.Rv01.CRowGrid

noncomputable section
namespace TriangleRv01.Low
open Osc Finset Real
open scoped Classical
variable {c : Case}

/-- A row uses all kept labels which fit below the global cutoff. The
coefficient at p vanishes in the lower model unless its digit is zero. -/
def held (c : Case) (r : ℕ) :=
  Finset.univ.filter fun i : Index c => c.keep (Many.part i) ∧ r*Many.part i ≤ c.K

def support (c : Case) (r : ℕ) := (held c r).image Many.part

lemma held_mem {r : ℕ} {i : Index c} :
    i ∈ held c r ↔ c.keep (Many.part i) ∧ r*Many.part i ≤ c.K := by simp [held]

lemma card_held (d : Room c) (r : ℕ) : ((held c r).card:ℝ) ≤ Real.exp (2*c.Z) := by
  have he : support c r ⊆ Finset.Icc 1 ⌊Real.exp (2*c.Z)⌋₊ := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    exact mem_Icc.mpr ⟨Many.part_pos _,Nat.le_floor
      ((Real.log_le_iff_le_exp (Many.part_pos' _)).mp
        (d.kept (Many.smooth_part i) (held_mem.mp hi).1))⟩
  have ht := card_le_card he
  rw [support,card_image_of_injective _ Many.part_inj,Nat.card_Icc] at ht
  exact le_trans (Nat.cast_le.mpr (show (held c r).card ≤ ⌊Real.exp (2*c.Z)⌋₊ by omega))
    (Nat.floor_le (Real.exp_pos _).le)

lemma code_part (i : Index c) : Many.encode c.p (depth c) (Many.part i) = i := by
  ext l
  simp [Many.encode,Many.part_fact,Fin.ofNat,Nat.mod_eq_of_lt (i l).isLt]

namespace Setup
variable (e : Setup c) (x : Point c)

def coeff (j : ℝ) (n : ℕ) :=
  (e.main.full x).term (slide c j) (Many.encode c.p (depth c) n)

def component (j : ℝ) (r : ℕ) (i : Index c) : ℂ :=
  if r*Many.part i ≤ c.K then (e.main.short x).term (slide c j) i else 0

def mainAt (j : ℝ) := (e.main.full x).val (slide c j)
def slopeAt (j : ℝ) := (e.main.full x).first (slide c j)
def eta (r : ℕ) := Osc.shade c.G e.center r
def spin (j : ℝ) (r : ℕ) := e.eta r * cis (j*freq c.H r)
def tag (j : ℝ) (r : ℕ) := e.spin j r * ∑ i, e.component x j r i

lemma eta_norm (r : ℕ) : ‖e.eta r‖ = 1 := Osc.shade_norm _ _ _
lemma spin_norm (j : ℝ) (r : ℕ) : ‖e.spin j r‖ = 1 := by
  rw [spin,norm_mul,e.eta_norm,cis_norm,one_mul]

lemma component_eq (j : ℝ) (r : ℕ) (i : Index c) :
    e.component x j r i =
      if i ∈ held c r then (e.main.full x).term (slide c j) i else 0 := by
  simp only [component,Tape.short_term,held_mem]
  split_ifs <;> simp_all

lemma component_ne {r : ℕ} {j : ℝ} {i : Index c}
    (hi : e.component x j r i ≠ 0) : i ∈ held c r := by
  by_contra h
  exact hi (by rw [e.component_eq,ite_eq_right h])

lemma trans_held (g : Rising.Grid c.K) (j : ℝ) (r : ℕ) (F : ℝ → Vec) :
    Rising.translate g (support c) (e.coeff x) j r F =
      ∑ i ∈ held c r, (e.main.full x).term (slide c j) i • F (freq c.H (r*Many.part i)) := by
  rw [Rising.translate,support,sum_image (Many.part_inj.injOn)]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff,code_part]
  rfl

lemma trans_component (g : Rising.Grid c.K) (j : ℝ) {r : ℕ} (hr : 0 < r)
    (F : ℝ → Vec) :
    Rising.translate g (support c) (e.coeff x) j r F =
      ∑ i, e.component x j r i • F (freq c.H r-Real.log (Many.part i)/c.H) := by
  rw [e.trans_held]
  simp only [e.component_eq,ite_smul,zero_smul,← sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun i _ => ?_
  rw [freq,loc,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hr.ne')
    (Nat.cast_ne_zero.mpr (Many.part_pos i).ne'),freq,loc,add_div,sub_add_eq_sub_sub]

variable (d : Room c)
include d

lemma active_low {r : ℕ} (hr : 0 < r) (hu : r < stop c) (i : Index c)
    (hi : c.keep (Many.part i)) : r*Many.part i ≤ c.K := by
  have hr' := (d.before hr).mp hu
  have he := d.kept (Many.smooth_part _) hi
  apply log_bound (Nat.mul_pos hr (Many.part_pos _)) _ d.K_pos
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hr.ne')
    (Nat.cast_ne_zero.mpr (Many.part_pos i).ne')]
  unfold finish at hr'
  linarith

lemma low_component {r : ℕ} (hr : 0 < r) (hu : r < stop c) (j : ℝ) (i : Index c) :
    e.component x j r i = (e.main.short x).term (slide c j) i := by
  rw [component,Tape.short_term]
  by_cases hi : c.keep (Many.part i)
  · rw [ite_eq_left (active_low d hr hu i hi)]
  simp [hi]

lemma trans_low (g : Rising.Grid c.K) (j : ℝ) {r : ℕ} (hr : 0 < r)
    (hu : r < stop c) (F : ℝ → Vec) :
    Rising.translate g (support c) (e.coeff x) j r F =
      ∑ i, (e.main.short x).term (slide c j) i • F (freq c.H r-Real.log (Many.part i)/c.H) := by
  simp only [e.trans_component x g j hr F,e.low_component x d hr hu]

end Setup
end TriangleRv01.Low
