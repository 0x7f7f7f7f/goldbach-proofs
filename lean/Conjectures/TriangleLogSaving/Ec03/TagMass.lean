import Conjectures.TriangleLogSaving.Ec03.Tag

open Finset Real
noncomputable section
namespace EC03

variable {U R Y Z d P : ℕ} {σ : ℤ} {D : Finset (ℕ × ℕ)}

def Marked (R Y : ℕ) (σ : ℤ) (D : Finset (ℕ × ℕ)) :=
  ∀ a ∈ D, Isolated R Y σ a.1 a.2

def tags (d : ℕ) (D : Finset (ℕ × ℕ)) :=
  D.biUnion fun a => (tip d a.2).image (a.1 * ·)

lemma tagged_of_mem (h : Marked R Y σ D) {v : ℕ} (hv : v ∈ tags d D) :
    Tagged R Y d σ v := by
  obtain ⟨a,ha,hv⟩ := mem_biUnion.mp hv
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  exact ⟨a.1,a.2,t,h a ha,ht,rfl⟩

private lemma label_size {b t : ℕ} (hb : 0 < b) (ht : t ∈ tip d b)
    (x : ℕ) (hx : x*t ≤ d) (hR : 2 ≤ R^10) : x ≤ R^10*b := by
  obtain ⟨hp,hl,_⟩ := (mem_tip hb).mp ht
  refine le_trans ?_ (Nat.mul_le_mul_right b hR)
  apply Nat.le_of_mul_le_mul_right _ hp.pos
  rw [mul_assoc, Nat.mul_comm b t]
  exact hx.trans hl.le

lemma tag_disjoint (a : Params U R Y Z d P) (h : Marked R Y σ D) :
    (↑D : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun w => (tip d w.2).image (w.1 * ·)) := by
  rintro ⟨g,b⟩ hw ⟨g',b'⟩ hw' hne
  have hg : Isolated R Y σ g b := h _ hw
  have hg' : Isolated R Y σ g' b' := h _ hw'
  refine disjoint_left.mpr ?_
  intro v h1 h2
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h1
  obtain ⟨t',ht',he⟩ := mem_image.mp h2
  change g'*t' = g*t at he
  obtain ⟨hp,_,hu⟩ := (mem_tip hg.bpos).mp ht
  obtain ⟨hp',_,hu'⟩ := (mem_tip hg'.bpos).mp ht'
  have hy : Y ≤ Y^124 := Nat.le_self_pow (by decide) _
  have hg0 := pair_unique hg'.pos hg.pos hp' hp
    (hg'.small.trans_lt (hy.trans_lt (hg'.above a.sc ht')))
    (hg.small.trans_lt (hy.trans_lt (hg.above a.sc ht))) he
  subst g'
  have htt := Nat.eq_of_mul_eq_mul_left hg.pos he
  subst t'
  have hR := le_trans (show 2 ≤ R by have := a.rbig; omega)
    (Nat.le_self_pow (by decide : 10 ≠ 0) R)
  have eq : b' = b := hg.sep b' hg'.dvd
    (label_size hg.bpos ht b' (by rwa [mul_comm]) hR)
    (label_size hg'.bpos ht' b (by rwa [mul_comm]) hR)
  exact hne (by rw [eq])

theorem mass_tags (a : Params U R Y Z d P) (h : Marked R Y σ D)
    (hm : (U:ℝ)^1901 ≤ ∑ v ∈ D, (v.1:ℝ)⁻¹) :
    (U:ℝ)^1901 * (1/(10000*(U:ℝ)^1000)) ≤ mass (tags d D) := by
  unfold tags mass
  rw [sum_biUnion (tag_disjoint a h)]
  refine (mul_le_mul_of_nonneg_right hm (by positivity :
    0 ≤ 1/(10000*(U:ℝ)^1000))).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro w hw
  have z := h w hw
  have hc := z.tip_mass a.sc
  have hp : 0 < log Y := zero_lt_one.trans_le a.sc.hlog
  have hx := (one_div_le_one_div_of_le (by positivity : 0 < 10000*log Y)
    (mul_le_mul_of_nonneg_left a.lhi (by norm_num))).trans hc
  rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left z.pos e)]
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (w.1:ℝ)⁻¹)).trans ?_
  simp only [mass,mul_sum,Nat.cast_mul,mul_inv,le_refl]

end EC03
