import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Law

namespace GS03
noncomputable section
open Finset
open scoped Classical

def touch (N W : ℕ) (T : Finset ℕ) (y : ℕ) : Finset ℕ :=
  (range N).filter fun k => ∃ z ∈ T, k+y+z = N+1 ∨ k+z = W+y

lemma touch_deg {T : Finset ℕ} {a : ℕ} (N W : ℕ) (ha : 2*T.card ≤ a) :
    Degrees (touch N W T) a := by
  have ub (f g : ℕ → ℕ) : (T.image f ∪ T.image g).card ≤ a :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (by omega))
  constructor
  · intro y
    refine (card_le_card ?_).trans (ub (fun z => N+1-y-z) (fun z => W+y-z))
    intro k hk
    obtain ⟨z,hz,hkz⟩ := (mem_filter.mp hk).2
    rcases hkz with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨z,hz,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨z,hz,by omega⟩)
  · intro k Y
    refine (card_le_card ?_).trans (ub (fun z => N+1-k-z) (fun z => k+z-W))
    intro y hy
    obtain ⟨z,hz,hkz⟩ := (mem_filter.mp (mem_filter.mp hy).2).2
    rcases hkz with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨z,hz,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨z,hz,by omega⟩)

def windowFactor (a : ℕ) := 12*(countFactor a + 100)

def Dense (N B : ℕ) (F : Locations) (U : Finset ℕ) : Prop :=
  ∀ x < N, ∃ y, x < y ∧ y ≤ x+B ∧ y % 12 = 0 ∧ Disjoint U (F y)

private lemma middle_card (N : ℕ) :
    (2:ℝ)^N ≤ ((N:ℝ)+1) * (((range N).powersetCard (N/2)).card:ℝ) := by
  have h : 2^N ≤ (N+1) * N.choose (N/2) := by
    rw [← Nat.sum_range_choose]
    exact (sum_le_sum (s := range (N+1)) (fun i _ => Nat.choose_le_middle i N)).trans_eq
      (by simp [smul_eq_mul])
  rw [card_powersetCard,card_range]
  exact_mod_cast h

private lemma decay {q N : ℕ} (hq : 3 ≤ q) (hn : 0 < N)
    (hu : Real.log N ≤ (q:ℝ)+1) :
    (N:ℝ)*(1/2:ℝ)^(20*q)*((N:ℝ)+1) < 1/2 := by
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
  have h₁ : (N:ℝ) ≤ 2^(4*q) := by
    refine (Real.log_le_log_iff (by positivity) (by positivity)).mp ?_
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    have hh : 1/2 ≤ Real.log 2 := by
      linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hu,hqr,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) q)]
  have h₂ : (N:ℝ)+1 ≤ 2^(4*q+1) := by
    rw [pow_succ]
    linarith only [h₁,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=4*q)]
  have h₃ : (N:ℝ)*((N:ℝ)+1)*2 < 2^(20*q) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity)
      (by positivity)) (by norm_num)) ?_
    rw [← pow_add,← pow_succ]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [div_pow,one_pow,mul_one_div,div_mul_eq_mul_div]
  exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by rw [one_mul];exact h₃)

private def choices (q a x : ℕ) : Finset ℕ :=
  (Ioc (x/12) (x/12+countFactor a*q)).image fun i => 12*i

private lemma choices_size (q a x : ℕ) :
    countFactor a*q ≤ (choices q a x).card := by
  unfold choices
  rw [card_image_of_injective _ (by intro i j h; change 12*i = 12*j at h; omega), Nat.card_Ioc]
  omega

private lemma choices_good {q a x y : ℕ} (h : y ∈ choices q a x) :
    x < y ∧ y ≤ x+windowFactor a*q ∧ y % 12 = 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rw [mem_Ioc] at hi
  unfold windowFactor
  rw [Nat.mul_assoc, Nat.add_mul]
  omega

lemma successful {q N a : ℕ} {F : Locations} (hf : Degrees F a) (hq : 3 ≤ q) (hn : 0 < N)
    (hu : Real.log N ≤ (q:ℝ)+1) (G : Finset (Finset ℕ))
    (hsub : G ⊆ (range N).powerset)
    (hg : (1-1/(q:ℝ))*((range N).powersetCard (N/2)).card ≤ (G.card:ℝ)) :
    ∃ U ∈ G, Dense N (windowFactor a*q) F U := by
  by_contra! hbad
  let f (x : ℕ) := blocked F (range N) (choices q a x)
  have h : G ⊆ (range N).biUnion f := by
    intro U hU
    have nh := hbad U hU
    unfold Dense at nh
    push Not at nh
    obtain ⟨x,hx,hnx⟩ := nh
    refine mem_biUnion.mpr ⟨x,mem_range.mpr hx,mem_filter.mpr ⟨hsub hU,?_⟩⟩
    intro y hy
    obtain ⟨h₁,h₂,h₃⟩ := choices_good hy
    exact hnx y h₁ h₂ h₃
  let V := (range N).powersetCard (N/2)
  let b : ℝ := (1/2)^(20*q)
  have hp : 0 < (V.card:ℝ) := by
    have hc := middle_card N
    by_contra! hz
    have he : ((N:ℝ)+1) * V.card ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hz
    exact not_le.mpr (by positivity : 0 < (2:ℝ)^N) (hc.trans he)
  have hs : (G.card:ℝ) ≤ (N:ℝ)*(b*2^N) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card h).trans card_biUnion_le)
    rw [Nat.cast_sum] at hh
    refine hh.trans ((sum_le_sum (g := fun _ => b * 2^N) ?_).trans_eq ?_)
    · intro x _
      simpa only [card_range,b] using blocked_small hf q (range N) _ (choices_size q a x)
    · simp [nsmul_eq_mul]
  have h₁ : (G.card:ℝ) < (1/2)*V.card := by
    calc
      _ ≤ (N:ℝ)*(b*2^N) := hs
      _ ≤ (N:ℝ)*(b*(((N:ℝ)+1)*V.card)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (middle_card N)
          (by unfold b; positivity)) (by positivity)
      _ = ((N:ℝ)*b*((N:ℝ)+1))*V.card := by ring
      _ < (1/2)*V.card := mul_lt_mul_of_pos_right (decay hq hn hu) hp
  have h₂ : (1:ℝ)/2 ≤ 1-1/(q:ℝ) := by
    have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
    have : 1/(q:ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < (q:ℝ))).mpr (by linarith)
    linarith
  exact h₁.not_ge ((mul_le_mul_of_nonneg_right h₂ hp.le).trans hg)

end
end GS03
