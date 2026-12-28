import Conjectures.TriangleLogSaving.Rv01.CDecode

noncomputable section
namespace TriangleRv01.Low.Setup
open PrimeRows Finset Real
open scoped Classical
variable {c : Case} (e : Setup c) {i : Index c} {m n : ℕ}

def used (m : ℕ) (i : Index c) :=
  m.factorization c.p ∈ e.layers ∧ (e.q=c.p ∨ (i e.pin).val=0)

def rowWeight (m : ℕ) (i : Index c) := e.rise m*Real.sqrt m*e.boost i

lemma unused (h : ¬ e.used m i) : e.rowWeight m i = 0 := by
  by_cases hl : m.factorization c.p ∈ e.layers
  · have hh : ¬(e.q=c.p ∨ (i e.pin).val=0) := fun ha => h ⟨hl,ha⟩
    rw [not_or] at hh
    rw [rowWeight,boost,ite_eq_right hh.1,zero_mul,zero_pow hh.2,mul_zero]
  rw [rowWeight,rise,ite_eq_right hl,zero_mul,zero_mul]

lemma used_rough (hn : 0 < n) (hk : c.keep n) :
    (rough e.q n).factorization c.p ∈ e.layers := by
  rw [e.active (r_free _ hn),shift,r_fact _ hn]
  refine le_trans ?_ hk.2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by split <;> omega))
    (Real.log_natCast_nonneg _)

lemma rise_sqrt (hp : 0 < m) (hf : free e.q m) (ha : m.factorization c.p ∈ e.layers) :
    e.rise m*Real.sqrt m = (e.α*Real.sqrt c.p)^(m.factorization c.p) := by
  have he : Real.sqrt m = Real.sqrt (rough c.p m) * Real.sqrt c.p^(m.factorization c.p) := by
    rw [← Many.root_nat (Nat.cast_nonneg _),← Real.sqrt_mul (Nat.cast_nonneg _),
      ← Nat.cast_pow,← Nat.cast_mul,e.decompose hp hf]
  have hu : 0 < Real.sqrt (rough c.p m) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (r_pos _ hp))
  rw [rise,ite_eq_left ha,he,mul_pow,← mul_assoc,div_mul_cancel₀ _ hu.ne']

lemma rowWeight_eq (hp : 0 < m) (hf : free e.q m)
    (hi : i ∈ held c m) (ha : e.used m i) :
    c.scaleAt e.α (m*Many.part i) = e.rowWeight m i := by
  have ht : e.boost i = (e.α*Real.sqrt c.p)^(i e.pin).val := by
    rcases ha.2 with h|h
    · rw [boost,ite_eq_left h]
    rw [boost,h,pow_zero,pow_zero]
  rw [Case.scaleAt,ite_eq_left (e.row_keep hp hf ha.1 (held_mem.mp hi).1 ha.2),
    rowWeight,e.rise_sqrt hp hf ha.1,ht,
    Nat.factorization_mul hp.ne' (Many.part_pos i).ne',Finsupp.add_apply,
    show (Many.part i).factorization c.p = (i e.pin).val from Many.part_fact i e.pin,pow_add]

abbrev Pair (c : Case) := Σ _ : ℕ, Index c

def pairs := (Many.roughs e.q c.K).sigma fun m => held c m
def select := e.pairs.filter fun p => e.used p.1 p.2

lemma select_mem {p : Pair c} :
    p ∈ e.select ↔ p.1 ∈ Many.roughs e.q c.K ∧ p.2 ∈ held c p.1 ∧ e.used p.1 p.2 := by
  simp only [select,pairs,mem_filter,mem_sigma,and_assoc]

lemma select_decode (d : Room c) (hn : n ∈ Icc 1 c.K) (hk : c.keep n) :
    (⟨rough e.q n,e.decode n⟩ : Pair c) ∈ e.select := by
  have hp := (mem_Icc.mp hn).1
  refine e.select_mem.mpr ⟨Many.roughs_mem.mpr ⟨r_pos _ hp,(r_le _ _).trans (mem_Icc.mp hn).2,
    r_free _ hp⟩,held_mem.mpr ?_,e.used_rough hp hk,e.decode_fits d hk⟩
  dsimp only
  rw [e.part_decode d hk,Many.rough_mul _ hp]
  exact ⟨e.smooth_keep hk,(mem_Icc.mp hn).2⟩

lemma select_back (hm : m ∈ Many.roughs e.q c.K) (hi : i ∈ held c m) (ha : e.used m i) :
    m*Many.part i ∈ Icc 1 c.K ∧ c.keep (m*Many.part i) := by
  obtain ⟨hp,_,hf⟩ := Many.roughs_mem.mp hm
  exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hp (Many.part_pos i),(held_mem.mp hi).2⟩,
    e.row_keep hp hf ha.1 (held_mem.mp hi).1 ha.2⟩

lemma scale_select {E : Type} [AddCommMonoid E] (d : Room c) (F : ℕ → ℝ → E)
    (hz : ∀ n, F n 0 = 0) :
    (∑ n ∈ Icc 1 c.K, F n (c.scaleAt e.α n)) =
      ∑ p ∈ e.select, F (p.1*Many.part p.2) (e.rowWeight p.1 p.2) := by
  let S := (Icc 1 c.K).filter c.keep
  have hs : (∑ n ∈ Icc 1 c.K, F n (c.scaleAt e.α n)) =
      ∑ n ∈ S, F n (c.scaleAt e.α n) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn ho
    rw [Case.scaleAt,ite_eq_right (fun hk => ho (mem_filter.mpr ⟨hn,hk⟩)),hz]
  rw [hs]
  refine sum_bij' (fun n _ => ⟨rough e.q n,e.decode n⟩)
    (fun p _ => p.1*Many.part p.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact e.select_decode d (mem_filter.mp hn).1 (mem_filter.mp hn).2
  · intro p hp
    obtain ⟨hm,hi,ha⟩ := e.select_mem.mp hp
    exact mem_filter.mpr (e.select_back hm hi ha)
  · intro n hn
    obtain ⟨hn,hk⟩ := mem_filter.mp hn
    rw [e.part_decode d hk,Many.rough_mul e.q (mem_Icc.mp hn).1]
  · rintro ⟨m,i⟩ hp
    obtain ⟨hm,hi,ha⟩ := e.select_mem.mp hp
    obtain ⟨hp',_,hf⟩ := Many.roughs_mem.mp hm
    obtain ⟨h₁,h₂⟩ := e.decode_row hp' hf ha.2
    dsimp only at h₁ h₂ ⊢
    rw [h₁,h₂]
  intro n hn
  obtain ⟨hn,hk⟩ := mem_filter.mp hn
  obtain ⟨hm,hi,ha⟩ := e.select_mem.mp (e.select_decode d hn hk)
  obtain ⟨hp,_,hf⟩ := Many.roughs_mem.mp hm
  rw [← e.rowWeight_eq hp hf hi ha]
  dsimp only
  rw [e.part_decode d hk,Many.rough_mul _ (mem_Icc.mp hn).1]

lemma scale_sum (d : Room c) (F : ℕ → ℂ) :
    (∑ n ∈ Icc 1 c.K, (c.scaleAt e.α n:ℂ)*F n) =
      ∑ m ∈ Many.roughs e.q c.K, ∑ i ∈ held c m,
        ((e.rise m*Real.sqrt m*e.boost i:ℝ):ℂ)*F (m*Many.part i) := by
  rw [e.scale_select d (fun n a => (a:ℂ)*F n) (by simp),
    Finset.sum_sigma' (σ:=fun _ => Index c)]
  refine sum_subset (filter_subset _ _) ?_
  intro p hp hn
  rw [e.unused (fun hu => hn (mem_filter.mpr ⟨hp,hu⟩)),Complex.ofReal_zero,zero_mul]

end TriangleRv01.Low.Setup
