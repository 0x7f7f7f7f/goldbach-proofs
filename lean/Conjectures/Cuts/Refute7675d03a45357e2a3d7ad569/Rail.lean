import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Ranks

namespace GS03
noncomputable section
open Finset TH TH.SeedAux GS03Support GS03Support.PacketAux
open scoped Classical

def spread (m : ℕ) : ℕ := 2^(24*m)
def budget (m : ℕ) : ℕ := 100*(m+1)*spread m

structure Rail (m N q W : ℕ) (Z : ℝ) where
  wave : Wave m N Z
  r : ℕ → ℕ
  p : ℕ
  t : ℕ
  tpos : 0 < t
  low : (q:ℝ)*t ≤ Z
  high : Z ≤ (q:ℝ)*(t+1)
  plen : W = p * spread m
  pbig : 256*q + 10 ≤ p
  four : 4 ∣ p
  mult : ∀ i < m, p ∣ r i ∧ r i ∣ W ∧ 0 < r i
  len : ∀ i < m, wave.w i = r i * t

namespace Rail
variable {m N q W : ℕ} {Z : ℝ} (R : Rail m N q W Z)

def G := sheet (keys m) R.wave.p

def raw : Seq := fun i => ∑ b ∈ keys m, record (R.r b.1) (R.wave.p b) i

lemma pos : 0 < R.p := by have := R.pbig; omega

lemma word {i : ℕ} (h : R.raw i ≠ 0) :
    Dig (R.raw i) ∧ R.p ∣ i+2 ∧ 1 ≤ i ∧ i ≤ N := by
  obtain ⟨b,hb,hv⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hl,hd⟩ := record_live hv
  have hx := R.wave.layout.box b hb
  have he : R.raw i = record (R.r b.1) (R.wave.p b) i := by
    apply sum_eq_single_of_mem b hb
    intro c hc hn
    by_contra h₁
    exact hn (R.wave.layout.sep c hc b hb _ (record_live h₁).1 hl)
  rw [he]
  unfold live at hl
  exact ⟨record_dig _ _ _,(R.mult _ (mem_range.mp (mem_product.mp hb).1)).1.trans hd,by omega,by omega⟩

lemma raw_sparse : Sparse q R.raw 1 := by
  intro u v hv
  by_cases h : u ≤ v
  · refine (card_le_card ?_).trans (mark_card R.pos u v h
      (show v ≤ u+R.p*1 by have := R.pbig; omega))
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,(R.word hn).2.1⟩
  · simp [occupied,Ioc_eq_empty_of_le (by omega : v ≤ u)]

lemma raw_mass (x : ℕ) :
    mass R.raw x = ∑ b ∈ keys m, mass (record (R.r b.1) (R.wave.p b)) x := by
  simp only [mass,raw]
  rw [sum_comm]

lemma raw_bal : mass R.raw N = 0 := by
  rw [R.raw_mass]
  apply sum_eq_zero
  intro b hb
  have hx := R.wave.layout.box b hb
  exact record_bal (R.mult _ (mem_range.mp (mem_product.mp hb).1)).2.2 (R.len _ (mem_range.mp (mem_product.mp hb).1)) hx.1 hx.2

lemma raw_close : Close N q R.raw R.G 3 := by
  intro x hx
  rw [R.raw_mass,show mass R.G x = roof (keys m) R.wave.p x from sheet_sum R.wave.layout x,
    roof,mul_sum,← sum_sub_distrib]
  let f (b : Key) := (q:ℝ)*mass (record (R.r b.1) (R.wave.p b)) x - ht (R.wave.p b) x
  have on (b : Key) (hb : b ∈ keys m) (h : f b ≠ 0) : live (R.wave.p b) x := by
    by_cases hz : ht (R.wave.p b) x = 0
    · apply record_live_mass (R.mult _ (mem_range.mp (mem_product.mp hb).1)).2.2
        (R.len _ (mem_range.mp (mem_product.mp hb).1)) (R.wave.layout.box b hb).1
      intro he; exact h (by simp [f,he,hz])
    · exact live_ht hz
  change |∑ b ∈ keys m, f b| ≤ _
  by_cases h : ∑ b ∈ keys m, f b = 0
  · rw [h,abs_zero]; positivity
  obtain ⟨b,hb,hn⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [sum_eq_single_of_mem b hb (by
    intro c hc hne
    by_contra he
    exact hne (R.wave.layout.sep c hc b hb x (on c hc he) (on b hb hn)))]
  have ha : (R.wave.p b).a * (R.wave.p b).w = Z := R.wave.area _
  exact record_close (R.mult _ (mem_range.mp (mem_product.mp hb).1)).2.2 (R.wave.layout.box b hb).1
    (R.len _ (mem_range.mp (mem_product.mp hb).1)) (R.low.trans_eq ha.symm) (ha.le.trans R.high) R.tpos x

def coded (b : ℕ) := R.raw + (fun i => if i = 6 then (b:ℝ) else 0)

lemma coded_dig {b i : ℕ} (hb : b ≤ 1) :
    Dig (R.coded b i) ∧ (R.coded b i ≠ 0 → i % 4 = 2) := by
  rw [coded,Pi.add_apply]
  by_cases hi : i = 6
  · have he : R.raw 6 = 0 := by
      by_contra hn
      have := Nat.le_of_dvd (show 0 < 6+2 by decide) (R.word hn).2.1
      have := R.pbig
      omega
    subst i
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> norm_num [Dig,he]
  · rw [ite_eq_right hi,add_zero]
    by_cases hn : R.raw i = 0
    · simp [Dig,hn]
    obtain ⟨h₁,h₂,_⟩ := R.word hn
    have := Nat.dvd_iff_mod_eq_zero.mp (R.four.trans h₂)
    exact ⟨h₁,fun _ => by omega⟩

lemma coded_sp (b : ℕ) : Sparse q (R.coded b) 2 := by
  intro u v hv
  change _ ≤ 1+1
  refine (occ_union (a := R.raw) (b := fun i => if i = 6 then (b:ℝ) else 0)
    _ _ (by intro i _ hi hj;rw [coded,Pi.add_apply,hi,hj,add_zero])).trans
    (Nat.add_le_add (R.raw_sparse u v hv) (show _ ≤ 1 from ?_))
  apply card_le_one.mpr
  intro i hi j hj
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  by_cases h : i = 6
  · by_cases h' : j = 6
    · omega
    · exact (hj' (ite_eq_right h')).elim
  · exact (hi' (ite_eq_right h)).elim

lemma coded_mass (b x : ℕ) :
    mass (R.coded b) x = mass R.raw x + if 6 ≤ x then (b:ℝ) else 0 := by
  rw [coded,mass_add]
  simp [mass]

lemma coded_close {b : ℕ} (hb : b ≤ 1) : Close N q (R.coded b) R.G 4 := by
  intro x hx
  have h := abs_le.mp (R.raw_close x hx)
  have hp : (q:ℝ)*b ≤ q := mul_le_of_le_one_right (by positivity) (by exact_mod_cast hb)
  rw [R.coded_mass,abs_le]
  split <;> constructor <;> linarith only [hp,h,Nat.cast_nonneg (α := ℝ) q,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) b)]

lemma outside {i b : ℕ} (hn : 6 ≤ N) (h : i = 0 ∨ N < i) : R.coded b i = 0 := by
  have he : R.raw i = 0 := by
    by_contra hh; have := R.word hh; omega
  rw [coded,Pi.add_apply,he,ite_eq_right (by omega),add_zero]

end Rail
end
end GS03
