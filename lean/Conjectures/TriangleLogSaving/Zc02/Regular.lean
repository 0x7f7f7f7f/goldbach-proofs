import Conjectures.TriangleLogSaving.Zc02.Alg

/- Adapted from allezgavin’s earlier ZC01 Layers and Bound (Codex, GPT-6.3 Astra). -/

open Finset
open scoped Classical
noncomputable section
namespace ZDensityWindow

private lemma close_mono {Z Y : Finset ℝ} (hs : Y ⊆ Z) (x r : ℝ) :
    close Y x r ≤ close Z x r :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) fun _ _ _ => by positivity

private theorem colors (Z : Finset ℝ) (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hk : ∀ x ∈ Z, close Z x r ≤ (k : ℝ)) :
    ∃ c : ℝ → Finset ℕ,
      (∀ x ∈ Z, c x ⊆ range k ∧ (c x).card = mu x) ∧
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → |x-y| ≤ r → Disjoint (c x) (c y) := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert z Z hz ih =>
    obtain ⟨c, hc, hd⟩ := ih fun x hx =>
      (close_mono (subset_insert z Z) x r).trans (hk x (mem_insert_of_mem hx))
    let D := Z.filter fun y => |z-y| ≤ r
    have hD (y) (hy : y ∈ D) := (mem_filter.mp hy).1
    let forb := D.biUnion c
    have hsum : mu z + ∑ y ∈ D, mu y ≤ k := by
      have e := hk z (mem_insert_self _ _)
      have hzD : z ∉ D := fun w => hz (hD z w)
      have he : (insert z Z).filter (fun y => |z-y| ≤ r) = insert z D := by
        rw [filter_insert]; simp [D,hr]
      unfold close at e
      rw [he, sum_insert hzD] at e
      exact_mod_cast e
    have hbound : forb.card ≤ ∑ y ∈ D, mu y :=
      card_biUnion_le.trans (sum_le_sum fun y hy => (hc y (hD y hy)).2.le)
    have hs : forb ⊆ range k := by
      intro j hj
      obtain ⟨y, hy, hyj⟩ := mem_biUnion.mp hj
      exact (hc y (hD y hy)).1 hyj
    obtain ⟨new, hn, hn'⟩ := Finset.exists_subset_card_eq
      (show mu z ≤ (range k \ forb).card by rw [card_sdiff_of_subset hs,card_range];omega)
    let d := Function.update c z new
    have dz : d z = new := Function.update_self ..
    have eq (x) (hx : x ∈ Z) : d x = c x :=
      Function.update_of_ne (show x ≠ z from fun e => hz (e ▸ hx)) ..
    have dis (y) (hy : y ∈ Z) (hyz : |z-y| ≤ r) : Disjoint (d z) (d y) := by
      rw [dz,eq y hy]
      apply disjoint_left.mpr
      intro i hi hij
      exact (mem_sdiff.mp (hn hi)).2 (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hy,hyz⟩,hij⟩)
    refine ⟨d, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · rw [dz]
        exact ⟨hn.trans sdiff_subset,hn'⟩
      · rw [eq x h]
        exact hc x h
    · intro x hx y hy hne nearxy
      rcases mem_insert.mp hx with rfl|h
      · exact dis y ((mem_insert.mp hy).resolve_left (Ne.symm hne)) nearxy
      rcases mem_insert.mp hy with rfl|h'
      · rw [abs_sub_comm] at nearxy
        exact (dis x h nearxy).symm
      rw [eq x h,eq y h']
      exact hd x h y h' hne nearxy

theorem can_mono {g R M R' M' : ℝ} {m n : ℝ → ℕ}
    (h : Can g R M m) (hr : R ≤ R') (hm : M ≤ M') (hn : ∀ y, n y ≤ m y) :
    Can g R' M' n := by
  obtain ⟨ι,fi,a,t,ht,ha,hg,hz⟩ := h
  exact ⟨ι,fi,a,t,fun i => (ht i).trans hr,ha.trans hm,hg,
    fun y j hj => hz y j (hj.trans_le (hn y))⟩

private theorem neg_sep {F : Finset ℝ} (h : sep F) : sep (F.image Neg.neg) := by
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [neg_sub_neg]
  exact h b hb a ha (fun e => ne (congrArg Neg.neg e.symm))

private lemma scaled_layers (Z : Finset ℝ) (k : ℕ) (b : ℝ) (hb : 0 < b)
    (hk : ∀ x ∈ Z, close Z x (1/b) ≤ (k:ℝ)) :
    ∃ F : ℕ → Finset ℝ, (∀ i, (∀ y ∈ F i, y / b ∈ Z) ∧ sep (F i)) ∧
      ∀ y : ℝ, y / b ∈ Z → ∑ i ∈ range k, bits (F i) y = mu (y/b) := by
  obtain ⟨c,hc,hd⟩ := colors Z k (1/b) (by positivity) hk
  let F := fun i => (Z.filter fun x => i ∈ c x).image fun x => b*x
  have he (i : ℕ) (y : ℝ) : y ∈ F i ↔ y/b ∈ Z ∧ i ∈ c (y/b) := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [mul_div_cancel_left₀ _ hb.ne']
      exact mem_filter.mp hx
    · intro h
      exact mem_image.mpr ⟨y/b,mem_filter.mpr h,mul_div_cancel₀ _ hb.ne'⟩
  refine ⟨F,fun i => ⟨fun y hy => ((he i y).mp hy).1, ?_⟩, ?_⟩
  · intro x hx y hy hne
    obtain ⟨mx,ix⟩ := (he i x).mp hx
    obtain ⟨my,iy⟩ := (he i y).mp hy
    by_contra! hbad
    have ne : x/b ≠ y/b := fun e => hne ((div_left_inj₀ hb.ne').mp e)
    have hxy : |x/b-y/b| ≤ 1/b := by
      rw [← sub_div, abs_div, abs_of_pos hb]
      exact div_le_div_of_nonneg_right hbad.le hb.le
    exact disjoint_left.mp (hd _ mx _ my ne hxy) ix iy
  · intro y hy
    have e : (range k).filter (fun i => i ∈ c (y/b)) = c (y/b) := by
      ext i
      simp only [mem_filter, and_iff_right_of_imp (fun h => (hc _ hy).1 h)]
    simp only [bits,he,hy,true_and]
    rw [sum_boole,e,(hc _ hy).2,Nat.cast_id]

theorem regular (k : ℕ) (Z : Finset ℝ) (g b D : ℝ) (hb : 0 < b) (hD : 1 ≤ D)
   (hf : ∀ (F : Finset ℝ) (g : ℝ), sep F → (∀ y ∈ F, 1 ≤ |g-y|) → Can g D 2 (bits F))
   (hz : ∀ x ∈ Z, 0 < x) (hg : 1 ≤ b*g)
   (hd : ∀ y ∈ Z.erase g, 1 ≤ |b*g-b*y|)
   (hk : ∀ x ∈ Z, (∑ y ∈ Z.filter (fun y => |x-y| ≤ 1/b), (mu y:ℝ)) ≤ k) :
   Can (b*g) (2*(k:ℝ)*D) ((2:ℝ)^k * 2^k) (fun y => wanted Z g (y/b)) := by
  obtain ⟨F,hF,hm⟩ := scaled_layers Z k b hb hk
  let P := fun i => (F i).erase (b*g)
  let N := fun i => (F i).image Neg.neg
  have hP (i : ℕ) : Can (b*g) D 2 (bits (P i)) := by
    refine hf _ _ (fun x hx y hy => (hF i).2 x (mem_of_mem_erase hx)
      y (mem_of_mem_erase hy)) ?_
    intro y hy
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    have ne : y/b ≠ g := by
      intro e
      exact hne (by rw [← e,mul_div_cancel₀ _ hb.ne'])
    have a := hd _ (mem_erase.mpr ⟨ne,(hF i).1 y hy'⟩)
    rwa [mul_div_cancel₀ _ hb.ne'] at a
  have hN (i : ℕ) : Can (b*g) D 2 (bits (N i)) := by
    refine hf _ _ (neg_sep (hF i).2) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hpos := mul_pos hb (hz _ ((hF i).1 x hx))
    rw [mul_div_cancel₀ _ hb.ne'] at hpos
    exact le_trans (by linarith) (le_abs_self _)
  have a := prod_can (range k) (b*g) (fun _ => D) (fun _ => 2)
    (fun i => bits (P i)) (fun i _ => hP i)
  have d := prod_can (range k) (b*g) (fun _ => D) (fun _ => 2)
    (fun i => bits (N i)) (fun i _ => hN i)
  simp only [sum_const,card_range,nsmul_eq_mul,prod_const] at a d
  refine can_mono (mul_can a d) (by have _ := hD; rw [two_mul, add_mul]) le_rfl ?_
  intro y
  unfold wanted
  apply Nat.add_le_add
  · split
    · next hy =>
      obtain ⟨hne,hy'⟩ := mem_erase.mp hy
      have ne : y ≠ b*g := fun e => hne (by rw [e,mul_div_cancel_left₀ _ hb.ne'])
      have e (i : ℕ) : bits (P i) y = bits (F i) y := by simp [bits,P,ne]
      simp only [e]
      exact (hm y hy').ge
    · exact Nat.zero_le _
  · split
    · next hy =>
      rw [← neg_div] at hy ⊢
      have e (i : ℕ) : bits (N i) y = bits (F i) (-y) := by
        simp [N,bits,neg_eq_iff_eq_neg]
      simp only [e]
      exact (hm (-y) hy).ge
    · exact Nat.zero_le _

end ZDensityWindow
