import Conjectures.TriangleLogSaving.Rv01.CRowIndex

noncomputable section
namespace TriangleRv01.Low.Setup
open Finset Real PrimeRows
open scoped Classical
variable {c : Case} (e : Setup c) {u v : ℝ} {r k m : ℕ}

def rows (u v : ℝ) := (Many.roughs e.q c.K).filter fun m : ℕ =>
    u ≤ Real.log m ∧ Real.log m ≤ v

lemma rows_mem : m ∈ e.rows u v ↔ 1 ≤ m ∧ m ≤ c.K ∧ free e.q m ∧
    u ≤ Real.log m ∧ Real.log m ≤ v := by
  simp only [rows,mem_filter,Many.roughs_mem,and_assoc]

lemma rows_of_layer (hv : v ≤ c.H) (hk : k ∈ e.layers)
    (hr : r ∈ c.band (u-shift c k) (v-shift c k)) : r*c.p^k ∈ e.rows u v := by
  obtain ⟨hr,_,hf,h₁,h₂⟩ := band_mem.mp hr
  have hp := mul_pos hr (pow_pos e.legal.prime.pos k)
  have he := e.log_mul hr k
  exact e.rows_mem.mpr ⟨hp,log_bound hp (by linarith) e.K_pos,e.layer_free hf hk,
    by linarith,by linarith⟩

lemma rows_to_band (hm : m ∈ e.rows u v) :
    rough c.p m ∈ c.band (u-shift c (m.factorization c.p)) (v-shift c (m.factorization c.p)) := by
  obtain ⟨hp,hu,hf,h₁,h₂⟩ := e.rows_mem.mp hm
  have he := e.log_split hp hf
  exact band_mem.mpr ⟨r_pos _ hp,(r_le _ _).trans hu,r_free _ hp,by linarith,by linarith⟩

lemma rows_reindex {E : Type} [AddCommMonoid E] (hv : v ≤ c.H) (f : ℕ → E)
    (hf : ∀ m, m.factorization c.p ∉ e.layers → f m = 0) :
    ∑ m ∈ e.rows u v, f m =
    ∑ k ∈ e.layers, ∑ r ∈ c.band (u-shift c k) (v-shift c k), f (r*c.p^k) := by
  let a := (e.rows u v).filter fun m : ℕ => m.factorization c.p ∈ e.layers
  have ha : ∑ m ∈ e.rows u v, f m = ∑ m ∈ a, f m := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hn
    exact hf m fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  rw [ha,Finset.sum_sigma' (σ:=fun _ => ℕ)]
  refine sum_bij' (fun m _ => ⟨m.factorization c.p,rough c.p m⟩)
    (fun p _ => p.2*c.p^p.1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨h,hk⟩ := mem_filter.mp hm
    exact mem_sigma.mpr ⟨hk,e.rows_to_band h⟩
  · rintro ⟨k,r⟩ h
    obtain ⟨hk,hr⟩ := mem_sigma.mp h
    obtain ⟨hp,_,hfree,_⟩ := band_mem.mp hr
    exact mem_filter.mpr ⟨e.rows_of_layer hv hk hr,(e.val_mul hp hfree k).symm ▸ hk⟩
  · intro m hm
    obtain ⟨hp,_,hfree,_⟩ := e.rows_mem.mp (mem_filter.mp hm).1
    exact e.decompose hp hfree
  · rintro ⟨k,r⟩ h
    obtain ⟨hk,hr⟩ := mem_sigma.mp h
    obtain ⟨hp,_,hfree,_⟩ := band_mem.mp hr
    dsimp only
    rw [e.val_mul hp hfree,e.row_rest hp hfree hk]
  intro m hm
  obtain ⟨hp,_,hfree,_⟩ := e.rows_mem.mp (mem_filter.mp hm).1
  exact congrArg f (e.decompose hp hfree).symm

lemma rows_sum {E : Type} [AddCommMonoid E] [Module ℝ E] (hv : v ≤ c.H)
    (f : ℝ → E) :
    (∑ m ∈ e.rows u v, (e.rise m)^2 • f (Real.log m)) =
    ∑ k ∈ e.layers, (e.α^2)^k • ∑ r ∈ c.band (u-shift c k) (v-shift c k),
      (r:ℝ)⁻¹ • f (Real.log r + shift c k) := by
  rw [e.rows_reindex hv _ (fun m hm => by simp [rise,hm])]
  refine sum_congr rfl fun k hk => ?_
  rw [Finset.smul_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hp,_,hfree,_⟩ := band_mem.mp hr
  rw [e.rise_mul hp hfree hk,e.log_mul hp,smul_smul]

lemma rows_cost (hv : v ≤ c.H) :
    (∑ m ∈ e.rows u v, (e.rise m)^2) =
      ∑ k ∈ e.layers, (e.α^2)^k * ∑ r ∈ c.band (u-shift c k) (v-shift c k), (r:ℝ)⁻¹ := by
  simpa only [smul_eq_mul,mul_one] using e.rows_sum (u:=u) hv (fun _ => (1:ℝ))

def mass := ∑ k ∈ e.layers, (e.α^2)^k

lemma one_mass : 1 ≤ e.mass := by
  have h := single_le_sum (f:=fun k => (e.α^2)^k) (fun _ _ => by positivity) e.layer_zero
  simpa only [mass,pow_zero] using h

lemma mass_le : e.mass ≤ 25/16 := by
  have ht : e.α^2 ≤ ((3:ℝ)/5)^2 := pow_le_pow_left₀ e.range.1 e.range.2 2
  have he : e.layers ⊆ Finset.range (depth c+1) := filter_subset _ _
  have hh : e.mass ≤ ∑ k ∈ Finset.range (depth c+1), (((3:ℝ)/5)^2)^k :=
    (sum_le_sum (fun k _ => pow_le_pow_left₀ (sq_nonneg _) ht k)).trans
      (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity))
  have hg := geom_sum_mul (((3:ℝ)/5)^2) (depth c+1)
  have h0 : 0 ≤ (((3:ℝ)/5)^2)^(depth c+1) := by positivity
  linarith only [hg,h0,hh]

end TriangleRv01.Low.Setup
