import Mathlib
import Conjectures.Goldbach.Olson1969DavenportConstantPGroups
import Conjectures.Goldbach.AsymmetricCyclicQuota

namespace ZeroMass
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

def Irr (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) (P : ℤ) : Prop :=
    0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
    (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
    ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
      X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u

theorem Irr.swap (h : Irr s a u b P) : Irr u b s a P := by
  obtain ⟨hp,ha,hb,hs,hu,hh⟩ := h
  refine ⟨hp,hb,ha,hu,hs,fun X hx Y hy he => ?_⟩
  exact (hh Y hy X hx he.symm).imp And.symm And.symm

lemma Irr.left (h : Irr s a u b P) : s.Nonempty := by
  by_contra! hs
  have := h.2.2.2.1
  rw [hs,sum_empty] at this
  exact h.1.ne this

lemma Irr.left_sum (h : Irr s a u b P) : ∑ i ∈ s, a i = P := h.2.2.2.1
lemma Irr.pos (h : Irr s a u b P) : ∀ i ∈ s, 0 < a i := h.2.1
lemma Irr.blocks (h : Irr s a u b P) :
    ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
      X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u := h.2.2.2.2.2

noncomputable def cut (a : ι → ℤ) (i : ι) (x : ℤ) (v : ι) := a v - if v=i then x else 0
lemma cut_sum (a : ι → ℤ) (i : ι) (x : ℤ) (X : Finset ι) :
    ∑ v ∈ X, cut a i x v = (∑ v ∈ X, a v) - if i ∈ X then x else 0 := by
  simp [cut,sum_sub_distrib]

theorem Irr.reduce {i : ι} {j : κ} (h : Irr s a u b P) (hi : i ∈ s) (hj : j ∈ u)
    (hl : b j < a i) : Irr s (cut a i (b j)) (u.erase j) b (P-b j) := by
  have hu : a i ≤ P := h.left_sum ▸ single_le_sum (f:=a)
    (fun x hx => (h.pos x hx).le) hi
  refine ⟨by omega,?_,fun x hx => h.swap.pos _ (mem_erase.mp hx).2,?_,?_,?_⟩
  · intro v hv
    unfold cut
    split
    · next he => subst v;omega
    simpa using h.pos v hv
  · rw [cut_sum,h.left_sum,ite_eq_left hi]
  · rw [sum_erase_eq_sub hj,h.swap.left_sum]
  intro X hX Y hY he
  rw [cut_sum] at he
  have hj' : j ∉ Y := fun h₀ => notMem_erase _ _ (hY h₀)
  have hY' := hY.trans (erase_subset j u)
  by_cases hv : i ∈ X
  · rw [ite_eq_left hv] at he
    have hz := h.blocks X hX (insert j Y) (insert_subset hj hY') (by
      rw [sum_insert hj'];omega)
    rcases hz with ⟨_,h₀⟩|⟨h₁,h₂⟩
    · exact (insert_ne_empty _ _ h₀).elim
    exact Or.inr ⟨h₁,by rw [←h₂,erase_insert hj']⟩
  rw [ite_eq_right hv,sub_zero] at he
  exact (h.blocks X hX Y hY' he).elim Or.inl (fun hx => (hv (hx.1 ▸ hi)).elim)

lemma Irr.le_total {i : ι} (h : Irr s a u b P) (hi : i ∈ s) : a i ≤ P := by
  rw [←h.left_sum]
  exact single_le_sum (f:=a) (fun x hx => (h.pos x hx).le) hi

lemma Irr.same {i : ι} {j : κ} (h : Irr s a u b P) (hi : i ∈ s) (hj : j ∈ u)
    (he : a i = b j) : s = {i} ∧ u = {j} := by
  have hz := h.blocks {i} (singleton_subset_iff.mpr hi) {j} (singleton_subset_iff.mpr hj)
    (by simpa using he)
  exact (hz.resolve_left (fun hx => singleton_ne_empty _ hx.1)).imp Eq.symm Eq.symm

lemma Irr.card_gt {i : ι} {j : κ} (h : Irr s a u b P) (hi : i ∈ s) (hj : j ∈ u)
    (hl : b j < a i) : 1 < u.card := by
  have ht := (h.reduce hi hj hl).swap.left.card_pos
  rw [card_erase_of_mem hj] at ht
  omega

lemma Irr.max_step {i : ι} {j : κ} (h : Irr s a u b P) (hi : i ∈ s) (hj : j ∈ u)
    (hl : b j < a i) (hu : ∀ x ∈ u, b x ≤ b j)
    (hr : (s.card:ℤ)*(u.erase j).card ≤ P-b j) :
    (s.card:ℤ) ≤ b j ∧ (s.card:ℤ)*u.card ≤ P := by
  have hn := h.card_gt hi hj hl
  have ht : ((u.erase j).card:ℤ) = (u.card:ℤ)-1 := by rw [card_erase_of_mem hj];omega
  rw [ht] at hr
  have hp : P ≤ (u.card:ℤ)*b j := by
    rw [←h.swap.left_sum]
    exact (sum_le_sum hu).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hh : (s.card:ℤ) ≤ b j := by
    by_contra! ht
    have := mul_pos (show 0 < (s.card:ℤ)-b j by omega) (show 0 < (u.card:ℤ)-1 by omega)
    nlinarith only [this,hr,hp]
  exact ⟨hh,by linarith only [hh,hr]⟩

theorem Irr.mass (h : Irr s a u b P) : (s.card:ℤ)*u.card ≤ P := by
  suffices go : ∀ N : ℕ, ∀ {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ}
      {b : κ → ℤ} {P : ℤ}, s.card+u.card=N → Irr s a u b P → (s.card:ℤ)*u.card ≤ P from
    go _ rfl h
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro ι κ s u a b P hn h
    obtain ⟨i,hi,hai⟩ := exists_max_image s a h.left
    obtain ⟨j,hj,hbj⟩ := exists_max_image u b h.swap.left
    rcases lt_trichotomy (b j) (a i) with hlt|he|hgt
    · refine (h.max_step hi hj hlt hbj (ih _ ?_ rfl (h.reduce hi hj hlt))).2
      rw [card_erase_of_mem hj]
      have := h.swap.left.card_pos
      omega
    · obtain ⟨rfl,rfl⟩ := h.same hi hj he.symm
      have := h.1
      simp only [card_singleton,Nat.cast_one,one_mul]
      omega
    rw [mul_comm]
    refine (h.swap.max_step hj hi hgt hai (ih _ ?_ rfl (h.swap.reduce hj hi hgt))).2
    rw [card_erase_of_mem hi]
    have := h.left.card_pos
    omega

theorem Irr.cap {i : ι} {j : κ} (h : Irr s a u b P) (hi : i ∈ s) (hj : j ∈ u)
    (hl : b j < a i) : b j ≤ (s.card:ℤ) + (P - s.card*(u.card:ℤ)) := by
  have ht := (h.reduce hi hj hl).mass
  have hn := h.card_gt hi hj hl
  rw [show ((u.erase j).card:ℤ) = (u.card:ℤ)-1 by rw [card_erase_of_mem hj];omega] at ht
  linarith only [ht]

theorem Irr.equal (h : Irr s a u b P) (he : P=(s.card:ℤ)*u.card) :
    (∀ i ∈ s, a i = u.card) ∨ ∀ j ∈ u, b j = s.card := by
  obtain ⟨i,hi,hai⟩ := exists_max_image s a h.left
  obtain ⟨j,hj,hbj⟩ := exists_max_image u b h.swap.left
  rcases lt_trichotomy (b j) (a i) with hl|hh|hu
  · right
    have hm := h.cap hi hj hl
    have hz : ∀ l ∈ u, b l ≤ s.card := fun l h₀ => (hbj l h₀).trans (by omega)
    exact (sum_eq_sum_iff_of_le hz).mp (by rw [h.swap.left_sum,he,sum_const,nsmul_eq_mul,mul_comm])
  · obtain ⟨rfl,rfl⟩ := h.same hi hj hh.symm
    left
    have hc := h.left_sum
    simp only [card_singleton,Nat.cast_one,one_mul] at he
    simpa [he] using (show a i = P from by simpa using hc)
  left
  have hm := h.swap.cap hj hi hu
  rw [mul_comm (u.card:ℤ)] at hm
  have hz : ∀ l ∈ s, a l ≤ u.card := fun l h₀ => (hai l h₀).trans (by omega)
  exact (sum_eq_sum_iff_of_le hz).mp (by rw [h.left_sum,he,sum_const,nsmul_eq_mul])

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

private lemma irr_dvd_exclude (h : Irr s a u b P) (hc : ∀ j ∈ u, b j = s.card)
    {X : Finset ι} (hx : X ⊆ s) (hx' : X ≠ s) (hd : (s.card : ℤ) ∣ ∑ i ∈ X, a i) :
    X = ∅ := by
  have hm : 0 < (s.card : ℤ) := by exact_mod_cast h.left.card_pos
  have hu : P = (u.card : ℤ) * s.card := by
    rw [← h.swap.left_sum, sum_congr rfl hc,sum_const, nsmul_eq_mul]
  have hs : 0 ≤ ∑ i ∈ X, a i := sum_nonneg fun i hi => (h.pos _ (hx hi)).le
  have hb : ∑ i ∈ X, a i ≤ P := by
    rw [← h.left_sum]
    exact sum_le_sum_of_subset_of_nonneg hx (fun i hi _ => (h.pos _ hi).le)
  obtain ⟨z, hz⟩ := hd
  have hz' : 0 ≤ z := nonneg_of_mul_nonneg_right (hz ▸ hs : 0 ≤ (s.card:ℤ) * z) hm
  have hz'' : z ≤ (u.card:ℤ) := by
    apply le_of_mul_le_mul_left _ hm
    rw [← hz,mul_comm (s.card:ℤ),← hu]
    exact hb
  obtain ⟨Y,hY,hcY⟩ := exists_subset_card_eq (show z.toNat ≤ u.card by omega)
  have ht := h.blocks X hx Y hY (by
    rw [hz,sum_congr rfl (fun j hj => hc j (hY hj)),sum_const,nsmul_eq_mul,hcY,
      Int.toNat_of_nonneg hz',mul_comm])
  exact ht.elim And.left (fun he => (hx' he.1).elim)

private noncomputable def rset (a : ι → ℤ) (m : ℤ) (X : Finset ι) :=
  X.powerset.image fun Z => (∑ i ∈ Z, a i) % m

private lemma rset_large (h : Irr s a u b P) (hc : ∀ j ∈ u, b j = s.card)
    {X : Finset ι} (hx : X ⊆ s) (hx' : X ≠ s) :
    X.card + 1 ≤ (rset a s.card X).card := by
  induction X using Finset.induction_on with
  | empty => simp [rset]
  | @insert i X hi ih =>
    have hi' : X ⊆ insert i X := subset_insert _ _
    have hX : X ⊆ s := hi'.trans hx
    have hX' : X ≠ s := by
      intro he
      exact hi (he.symm ▸ (hx (mem_insert_self i X)) : i ∈ X)
    let z := (∑ j ∈ insert i X, a j) % (s.card:ℤ)
    have hn : z ∉ rset a s.card X := by
      intro hz
      obtain ⟨Y,hY,he⟩ := mem_image.mp hz
      have hY' := mem_powerset.mp hY
      have hs : insert i X \ Y ⊆ s := sdiff_subset.trans hx
      have hne : insert i X \ Y ≠ s := fun h₁ => hx' (Subset.antisymm hx
        (by rw [← h₁];exact sdiff_subset))
      have hd : (s.card:ℤ) ∣ ∑ j ∈ insert i X \ Y, a j := by
        rw [sum_sdiff_eq_sub (hY'.trans hi')]
        exact Int.modEq_iff_dvd.mp he
      have hem := irr_dvd_exclude h hc hs hne hd
      have hz' : i ∈ insert i X \ Y := mem_sdiff.mpr ⟨mem_insert_self _ _,fun h => hi (hY' h)⟩
      rw [hem] at hz'
      exact notMem_empty _ hz'
    have hs : insert z (rset a s.card X) ⊆ rset a s.card (insert i X) :=
      insert_subset (mem_image.mpr ⟨_, mem_powerset.mpr (Subset.refl _), rfl⟩)
        (image_mono _ (powerset_mono.mpr hi'))
    have hb := card_le_card hs
    rw [card_insert_of_notMem hn] at hb
    rw [card_insert_of_notMem hi]
    exact le_trans (Nat.add_le_add_right (ih hX hX') 1) hb

private lemma rset_bound (a : ι → ℤ) {m : ℤ} (hm : 0 < m) (X : Finset ι) :
    rset a m X ⊆ Ico 0 m := by
  intro x hx
  obtain ⟨Z,_,rfl⟩ := mem_image.mp hx
  exact mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩

private lemma irr_same (h : Irr s a u b P) (hc : ∀ j ∈ u, b j = s.card)
    (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
    a i ≡ a j [ZMOD (s.card:ℤ)] := by
  by_cases he : i = j
  · rw [he]
  have hm : 0 < (s.card : ℤ) := by exact_mod_cast h.left.card_pos
  let T := (s.erase i).erase j
  have ht : T ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have hni : i ∉ T := fun h₁ => notMem_erase i s (mem_erase.mp h₁).2
  have hnj : j ∉ T := notMem_erase _ _
  have hb := rset_large h hc ht (fun h₁ => hni (h₁.symm ▸ hi))
  have hsize : T.card + 2 = s.card := by
    have hj' := mem_erase.mpr ⟨Ne.symm he,hj⟩
    dsimp [T]
    have := card_erase_add_one hi
    have := card_erase_add_one hj'
    omega
  have avoid : ∀ k ∈ s, k ∉ T → (∃ l ∈ s, l ∉ T ∧ l ≠ k) →
      (-a k) % (s.card:ℤ) ∉ rset a s.card T := by
    rintro k hk hnk ⟨l,hl,hnl,hlk⟩ hz
    obtain ⟨Z,hZ,he⟩ := mem_image.mp hz
    have hZ' := mem_powerset.mp hZ
    have hZs := insert_subset hk (hZ'.trans ht)
    have hne : insert k Z ≠ s := by
      intro h₁
      have hl' : l ∈ insert k Z := h₁.symm ▸ hl
      exact hnl (hZ' ((mem_insert.mp hl').resolve_left hlk))
    have hd : (s.card:ℤ) ∣ ∑ x ∈ insert k Z, a x := by
      rw [sum_insert (fun h => hnk (hZ' h)),add_comm,← sub_neg_eq_add]
      exact Int.modEq_iff_dvd.mp (Int.ModEq.symm he)
    exact insert_ne_empty _ _ (irr_dvd_exclude h hc hZs hne hd)
  have h1 := avoid i hi hni ⟨j,hj,hnj,Ne.symm he⟩
  have h2 := avoid j hj hnj ⟨i,hi,hni,he⟩
  have hsub := insert_subset (show (-a i) % (s.card:ℤ) ∈ Ico 0 (s.card:ℤ) from
    mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩) (rset_bound a hm T)
  have hfull := eq_of_subset_of_card_le hsub (by
    rw [Int.card_Ico,card_insert_of_notMem h1]
    omega)
  have hx : (-a j) % (s.card:ℤ) ∈ Ico 0 (s.card:ℤ) :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩
  rw [← hfull] at hx
  have he' : -a j ≡ -a i [ZMOD (s.card:ℤ)] := (mem_insert.mp hx).resolve_right h2
  simpa using he'.symm.neg

theorem Irr.residue (h : Irr s a u b P) (hc : ∀ j ∈ u, b j = s.card) :
    ∃ y : ℤ, 0 < y ∧ y ≤ s.card ∧ IsCoprime (s.card:ℤ) y ∧
      ∀ i ∈ s, (s.card:ℤ) ∣ a i - y := by
  obtain ⟨i,hi⟩ := h.left
  have hm : 0 < (s.card:ℤ) := by exact_mod_cast h.left.card_pos
  let y := (a i - 1) % (s.card:ℤ) + 1
  have hy : y ≡ a i [ZMOD (s.card:ℤ)] := by
    simpa [y] using ((Int.mod_modEq (a i - 1) (s.card:ℤ)).add (Int.ModEq.refl 1))
  have hd : ∀ j ∈ s, (s.card:ℤ) ∣ a j - y := fun j hj =>
    Int.modEq_iff_dvd.mp (hy.trans (irr_same h hc i hi j hj))
  refine ⟨y,by dsimp [y];have := Int.emod_nonneg (a i - 1) hm.ne';omega,
    by dsimp [y];have := Int.emod_lt_of_pos (a i - 1) hm;omega,?_,hd⟩
  have hb := rset_large h hc (erase_subset i s) (erase_ssubset hi).ne
  have he := eq_of_subset_of_card_le (rset_bound a hm (s.erase i)) (by
    rw [Int.card_Ico]
    have := card_erase_add_one hi
    omega)
  have hr : (1:ℤ) % (s.card:ℤ) ∈ rset a s.card (s.erase i) := by
    rw [he]
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩
  obtain ⟨X,hX,hx⟩ := mem_image.mp hr
  have hX' := (mem_powerset.mp hX).trans (erase_subset i s)
  have hw : (s.card:ℤ) ∣ (∑ j ∈ X, a j) - (X.card:ℤ) * y := by
    have := dvd_sum (s := X) (f := fun j => a j - y) (fun j hj => hd j (hX' hj))
    simpa [sum_sub_distrib] using this
  have h1 : (s.card:ℤ) ∣ 1 - ∑ j ∈ X, a j := Int.modEq_iff_dvd.mp hx
  obtain ⟨z,hz⟩ := dvd_add h1 hw
  exact ⟨z,X.card,by linarith⟩

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

private lemma card_add_single (X : Finset ι) {i : ι} (hi : i ∉ X) :
    ((insert i X).card:ℤ) = (X.card:ℤ)+1 := by rw [card_insert_of_notMem hi];omega

private lemma short_sum {X : Finset ι} (h : Irr s a u b P) (hx : X ⊆ s) :
    0 ≤ (∑ i ∈ X, a i) ∧ (∑ i ∈ X, a i) ≤ P :=
  ⟨sum_nonneg fun i hi => (h.pos _ (hx hi)).le, by
    rw [← h.left_sum]
    exact sum_le_sum_of_subset_of_nonneg hx (fun i hi _ => (h.pos _ hi).le)⟩

private lemma sum_gap {X Y : Finset ι} (h : Irr s a u b P) (hxy : X ⊂ Y) (hy : Y ⊆ s) :
    (∑ i ∈ X, a i) < ∑ i ∈ Y, a i := by
  have hn : (Y \ X).Nonempty := sdiff_nonempty.mpr hxy.2
  have ht := sum_pos (f:=a) (fun i hi => h.pos _ (hy (mem_sdiff.mp hi).1)) hn
  rw [sum_sdiff_eq_sub hxy.1] at ht
  omega

private lemma col_avoid (h : Irr s a u b P) {X Y : Finset ι}
    (hx : X.Nonempty) (hxy : X ⊂ Y) (hy : Y ⊆ s) {B C : Finset κ}
    (hb : B ⊂ u) (hc : C ⊂ u) (hbc : B ⊆ C ∨ C ⊆ B) :
    ¬ ((∑ i ∈ X, a i) + (∑ j ∈ B, b j) ≡
      (∑ i ∈ Y, a i) + (∑ j ∈ C, b j) [ZMOD P]) := by
  have hx' : 0 < ∑ i ∈ X, a i := sum_pos (fun _ h₀ => h.pos _ (hy (hxy.1 h₀))) hx
  have ha := sum_gap h hxy hy
  have hay := (short_sum h hy).2
  have hb₀ := (short_sum h.swap hb.1).1
  have hc₀ := (short_sum h.swap hc.1).1
  have hb₁ := sum_gap h.swap hb (Subset.refl _)
  have hc₁ := sum_gap h.swap hc (Subset.refl _)
  rw [h.swap.left_sum] at hb₁ hc₁
  intro he
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp he
  have hp := h.1
  have hz' : z = 0 ∨ z = 1 := by
    by_contra!
    rcases this with ⟨h₀,h₁⟩
    by_cases hz₀ : z ≤ -1
    · have := mul_le_mul_of_nonneg_left hz₀ hp.le
      omega
    have := mul_le_mul_of_nonneg_left (show 2 ≤ z by omega) hp.le
    omega
  have hd : Y \ X ≠ ∅ := (sdiff_nonempty.mpr hxy.2).ne_empty
  have hd' : Y \ X ≠ s := by
    obtain ⟨i,hi⟩ := hx
    intro he'
    have : i ∈ Y \ X := he'.symm ▸ (hy (hxy.1 hi))
    exact (mem_sdiff.mp this).2 hi
  have block : ∀ Z ⊆ u, (∑ j ∈ Z,b j) ≠ (∑ i ∈ Y \ X,a i) :=
    fun Z hZ hz => (h.blocks _ (sdiff_subset.trans hy) _ hZ hz.symm).elim
      (fun hh => hd hh.1) (fun hh => hd' hh.1)
  rcases hz' with rfl | rfl
  · rw [mul_zero] at hz
    rcases hbc with hbc|hbc
    · have := sum_le_sum_of_subset_of_nonneg (f:=b) hbc (fun i hi _ => (h.swap.pos _ (hc.1 hi)).le)
      omega
    exact block _ (sdiff_subset.trans hb.1) (by
      rw [sum_sdiff_eq_sub hbc,sum_sdiff_eq_sub hxy.1];omega)
  rw [mul_one] at hz
  rcases hbc with hbc|hbc
  · exact block (u \ (C \ B)) sdiff_subset (by
      rw [sum_sdiff_eq_sub (sdiff_subset.trans hc.1),sum_sdiff_eq_sub hbc,
        sum_sdiff_eq_sub hxy.1, h.swap.left_sum];omega)
  have := sum_le_sum_of_subset_of_nonneg (f:=b) hbc (fun i hi _ => (h.swap.pos _ (hb.1 hi)).le)
  omega

section Ordered
variable [LinearOrder κ]

private def prior (u : Finset κ) (j : κ) := u.filter (· < j)
private lemma prior_lt {j : κ} (hj : j ∈ u) : prior u j ⊂ u :=
  ⟨filter_subset _ _, fun hs => (lt_irrefl j) (mem_filter.mp (hs hj)).2⟩
private lemma prior_mono {j k : κ} (h : j ≤ k) : prior u j ⊆ prior u k :=
  fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_of_lt_of_le (mem_filter.mp hi).2 h⟩

private def point (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) (P : ℤ) (X : Finset ι) (j : κ) :=
  ((∑ i ∈ X,a i)+(∑ l ∈ prior u j,b l)) % P

private noncomputable def frame (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) (P : ℤ) (S : Finset ι) :=
  (S.powerset.erase ∅).biUnion fun X => u.image (point a u b P X)

private lemma frame_part {X S : Finset ι} (hx : X.Nonempty) (hx' : X ⊆ S) :
    u.image (point a u b P X) ⊆ frame a u b P S :=
  subset_biUnion_of_mem (fun X => u.image (point a u b P X))
    (mem_erase.mpr ⟨hx.ne_empty,mem_powerset.mpr hx'⟩)

private lemma frame_le {S T : Finset ι} (hst : S ⊆ T) :
    frame a u b P S ⊆ frame a u b P T := by
  intro x hx
  obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hx
  exact frame_part (nonempty_iff_ne_empty.mpr (mem_erase.mp hX).1)
    ((mem_powerset.mp (mem_erase.mp hX).2).trans hst) hx

private lemma frame_bound (h : Irr s a u b P) :
    ((frame a u b P s).card : ℤ) ≤ P := by
  have hs : frame a u b P s ⊆ Ico 0 P := by
    intro x hx
    obtain ⟨X,_,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ h.1.ne', Int.emod_lt_of_pos _ h.1⟩
  have := card_le_card hs
  rw [Int.card_Ico] at this
  have := h.1
  omega

private lemma row_separate (h : Irr s a u b P) {X Y : Finset ι}
    (hx : X.Nonempty) (hxy : X ⊂ Y) (hy : Y ⊆ s) :
    Disjoint (u.image (point a u b P X)) (u.image (point a u b P Y)) := by
  apply disjoint_left.mpr
  intro x hx' hy'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx'
  obtain ⟨k,hk,he⟩ := mem_image.mp hy'
  exact col_avoid h hx hxy hy (prior_lt hj) (prior_lt hk)
    ((le_total j k).imp prior_mono prior_mono) he.symm

private lemma frame_fresh (h : Irr s a u b P) {T S : Finset ι}
    (ht : T ⊂ S) (hs : S ⊆ s) :
    Disjoint (frame a u b P T) (u.image (point a u b P S)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hx
  have ht' := mem_powerset.mp (mem_erase.mp hX).2
  exact disjoint_left.mp (row_separate h (nonempty_iff_ne_empty.mpr (mem_erase.mp hX).1)
    ⟨ht'.trans ht.1,fun h₀ => ht.2 (h₀.trans ht')⟩ hs) hx hy

private lemma row_gap (h : Irr s a u b P) {j k : κ} (hj : j ∈ u) (hjk : j < k) :
    (∑ i ∈ prior u j,b i)+b j ≤ (∑ i ∈ prior u k,b i) := by
  have hn : j ∉ prior u j := fun h₀ => lt_irrefl _ (mem_filter.mp h₀).2
  have hs := insert_subset (mem_filter.mpr ⟨hj,hjk⟩) (prior_mono (u:=u) hjk.le)
  rw [add_comm, ← sum_insert hn]
  exact sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => (h.swap.pos _ (mem_filter.mp hi).1).le)

private lemma row_disjoint (h : Irr s a u b P) {X Y : Finset ι} {j k : κ}
    (hj : j ∈ u) (hk : k ∈ u) {d : ℤ} (hd : (∑ i ∈ Y,a i) = (∑ i ∈ X,a i)+d)
    (h0 : 0 ≤ d) (h1 : d < b j) (hne : j ≠ k ∨ 0 < d) :
    point a u b P Y j ≠ point a u b P X k := by
  intro he
  have H : d + (∑ i ∈ prior u j,b i) ≡ (∑ i ∈ prior u k,b i) [ZMOD P] := by
    rw [Int.modEq_iff_dvd]
    have he' : ((∑ i ∈ X,a i) + (∑ l ∈ prior u k,b l)) -
        ((∑ i ∈ Y,a i) + (∑ l ∈ prior u j,b l)) =
        (∑ i ∈ prior u k,b i) - (d + ∑ i ∈ prior u j,b i) := by omega
    rw [← he']
    exact Int.modEq_iff_dvd.mp he
  have ht : (∑ i ∈ prior u j,b i) + b j ≤ P := by
    rw [← h.swap.left_sum, add_comm, ← sum_insert (show j ∉ prior u j from
      fun h₀ => lt_irrefl _ (mem_filter.mp h₀).2)]
    exact sum_le_sum_of_subset_of_nonneg (insert_subset hj (prior_lt hj).1)
      (fun i hi _ => (h.swap.pos _ hi).le)
  have hlt := sum_gap h.swap (prior_lt hk) (Subset.refl _)
  rw [h.swap.left_sum] at hlt
  have he' := (short_sum h.swap (prior_lt hj).1).1
  unfold Int.ModEq at H
  rw [Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (short_sum h.swap (prior_lt hk).1).1 hlt] at H
  rcases lt_trichotomy j k with h₁|rfl|h₂
  · have := row_gap h hj h₁;omega
  · have := hne.resolve_left (not_not.mpr rfl);omega
  have := row_gap h hk h₂
  have := h.swap.pos _ hk
  omega

private lemma row_card (h : Irr s a u b P) (X : Finset ι) {v : Finset κ} (hv : v ⊆ u) :
    (v.image (point a u b P X)).card = v.card := by
  apply card_image_iff.mpr
  intro j hj k hk he
  by_contra hn
  exact row_disjoint h (hv hj) (hv hk) (d:=0) (by rw [add_zero]) (le_refl _)
    (h.swap.pos _ (hv hj)) (Or.inl hn) he

private lemma add_rows {F G H : Finset ℤ} (hF : F ⊆ H) (hG : G ⊆ H)
    (h : Disjoint F G) : (F.card:ℤ)+G.card ≤ H.card := by
  have hsum := card_le_card (union_subset hF hG)
  rw [card_union_of_disjoint h] at hsum
  omega

private lemma frame_extend (h : Irr s a u b P) {T S : Finset ι}
    (ht : T ⊂ S) (hs : S ⊆ s) :
    ((frame a u b P T).card:ℤ) + (u.card:ℤ) ≤ (frame a u b P S).card := by
  have hn : S.Nonempty := by
    obtain ⟨i,hi,_⟩ := (ssubset_iff_of_subset ht.1).mp ht
    exact ⟨i,hi⟩
  have hh := add_rows (frame_le ht.1) (frame_part hn (Subset.refl _)) (frame_fresh h ht hs)
  rw [row_card h _ (Subset.refl _)] at hh
  exact hh

private lemma frame_lower (h : Irr s a u b P) {S : Finset ι} (hs : S ⊆ s) :
    (S.card:ℤ) * u.card ≤ (frame a u b P S).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have ht : T ⊂ insert i T := ⟨subset_insert _ _,fun h₀ => hi (h₀ (mem_insert_self _ _))⟩
    have hh := frame_extend h ht hs
    have hh' := ih (ht.1.trans hs)
    rw [card_add_single T hi,add_mul,one_mul]
    omega

private lemma frame_extra (h : Irr s a u b P) {T : Finset ι} {i j : ι}
    (hi : i ∉ T) (hj : j ∉ T) (hlt : a i < a j) (hs : insert i (insert j T) ⊆ s) :
    ((frame a u b P T).card:ℤ)+2*(u.card:ℤ)+
      ((u.filter fun k => a j - a i < b k).card:ℤ) ≤
      (frame a u b P (insert i (insert j T))).card := by
  let C := u.filter fun k => a j - a i < b k
  let I := insert i T
  let J := insert j T
  let S := insert i (insert j T)
  have hne : i ≠ j := fun h₀ => hlt.ne (congrArg a h₀)
  have hti : T ⊂ I := ⟨subset_insert _ _,fun h₀ => hi (h₀ (mem_insert_self _ _))⟩
  have htj : T ⊂ J := ⟨subset_insert _ _,fun h₀ => hj (h₀ (mem_insert_self _ _))⟩
  have hjs : J ⊂ S := ⟨subset_insert _ _,fun h₀ => hi
    ((mem_insert.mp (h₀ (mem_insert_self _ _))).resolve_left hne)⟩
  have his : I ⊂ S := by
    refine ⟨insert_subset (mem_insert_self _ _) (htj.1.trans hjs.1),fun h₀ => ?_⟩
    exact hj ((mem_insert.mp (h₀ (hjs.1 (mem_insert_self _ _)))).resolve_left hne.symm)
  have ht : T ⊂ S := ⟨hti.1.trans his.1,fun h₀ => his.2 (h₀.trans hti.1)⟩
  let ri := u.image (point a u b P I)
  let rj := C.image (point a u b P J)
  let rs := u.image (point a u b P S)
  have hc : C ⊆ u := filter_subset _ _
  have hh : rj ⊆ u.image (point a u b P J) := image_mono _ hc
  have hii := frame_part (insert_nonempty i T) his.1 (a:=a) (u:=u) (b:=b) (P:=P)
  have hjj := hh.trans (frame_part (insert_nonempty j T) hjs.1)
  have hss := frame_part (insert_nonempty i J) (Subset.refl S) (a:=a) (u:=u) (b:=b) (P:=P)
  have dij : Disjoint ri rj := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨l,hl,he⟩ := mem_image.mp hz'
    exact row_disjoint h (hc hl) hk (d:=a j - a i) (by
      dsimp [I,J];rw [sum_insert hi,sum_insert hj];omega) (by omega)
      (mem_filter.mp hl).2 (Or.inr (by omega)) he
  have dw : Disjoint (frame a u b P T) (ri ∪ rj) := disjoint_union_right.mpr
    ⟨frame_fresh h hti (his.1.trans hs),(frame_fresh h htj (hjs.1.trans hs)).mono_right hh⟩
  have dz : Disjoint (frame a u b P T ∪ (ri ∪ rj)) rs := disjoint_union_left.mpr
    ⟨frame_fresh h ht hs, disjoint_union_left.mpr
      ⟨row_separate h (insert_nonempty _ _) his hs,
      (row_separate h (insert_nonempty _ _) hjs hs).mono_left hh⟩⟩
  have H := add_rows (union_subset (frame_le ht.1) (union_subset hii hjj)) hss dz
  rw [card_union_of_disjoint dw, card_union_of_disjoint dij] at H
  dsimp [ri,rj,rs] at H
  rw [row_card h _ (Subset.refl _),row_card h _ hc,row_card h _ (Subset.refl _)] at H
  dsimp [C,S] at H
  omega

end Ordered

noncomputable def freq (a : ι → ℤ) (S : Finset ι) (x : ℤ) : ℤ :=
  ((S.filter (fun i => a i = x)).card:ℤ)

private lemma no_repeat_step {k : ℤ} {S : Finset ι}
    (hk : 1 ≤ k) (hks : 2*k ≤ (S.card:ℤ))
    (hf : ∀ x : ℤ, freq a S x + k ≤ S.card) :
    ∃ i j T, i ∉ T ∧ j ∉ T ∧ a i < a j ∧ insert i (insert j T) = S ∧
      (T.card:ℤ)+2 = S.card ∧ ∀ x : ℤ, freq a T x + (k-1) ≤ T.card := by
  have hS : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,hmax⟩ := exists_max_image S (fun i => freq a S (a i)) hS
  have hdiff : ∃ j ∈ S, a j ≠ a i := by
    by_contra! he
    have hh := hf (a i)
    unfold freq at hh
    rw [filter_eq_self.mpr he] at hh
    omega
  obtain ⟨j,hj,hne⟩ := hdiff
  have hij : j ≠ i := fun h₀ => hne (congrArg a h₀)
  let T := (S.erase i).erase j
  have hi' : i ∉ T := fun h₀ => notMem_erase _ _ (mem_erase.mp h₀).2
  have hj' : j ∉ T := notMem_erase _ _
  have hj'' := mem_erase.mpr ⟨hij,hj⟩
  have he : insert i (insert j T) = S := by
    dsimp [T];rw [insert_erase hj'',insert_erase hi]
  have ht : (T.card:ℤ)+2=S.card := by
    dsimp [T]
    have := card_erase_add_one hj''
    have := card_erase_add_one hi
    omega
  have hh : ∀ x : ℤ, freq a T x + (k-1) ≤ T.card := by
    intro x
    have hb := hf x
    have hns : i ∉ insert j T := fun h₀ => hi' ((mem_insert.mp h₀).resolve_left hij.symm)
    by_cases hix : a i = x
    · unfold freq at hb ⊢
      rw [← he,filter_insert,ite_eq_left hix,card_insert_of_notMem (fun h => hns (mem_filter.mp h).1),he]
        at hb
      have hc := card_le_card (filter_subset_filter (fun l => a l = x) (subset_insert j T))
      omega
    by_cases hjx : a j = x
    · unfold freq at hb ⊢
      rw [← he,filter_insert,ite_eq_right hix,filter_insert,ite_eq_left hjx,
        card_insert_of_notMem (fun h => hj' (mem_filter.mp h).1),he] at hb
      omega
    by_contra! hl
    let U := T.filter fun l => a l = x
    let V := S.filter fun l => a l = a i
    have hu : U.Nonempty := by
      unfold freq at hl
      exact card_pos.mp (by dsimp [U];omega)
    obtain ⟨l,hl'⟩ := hu
    have hts : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hm := hmax l (hts (mem_filter.mp hl').1)
    rw [(mem_filter.mp hl').2] at hm
    have hc : freq a T x ≤ freq a S x := by
      unfold freq
      exact_mod_cast card_le_card (filter_subset_filter (fun i => a i = x) hts)
    have hd : Disjoint U V := disjoint_left.mpr fun _ hu hv =>
      hix ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hu).2)
    have hv : j ∉ U ∪ V := fun h₀ => (mem_union.mp h₀).elim
      (fun h => hjx (mem_filter.mp h).2) (fun h => hne (mem_filter.mp h).2)
    have hcard := card_le_card (insert_subset hj
      (union_subset ((filter_subset (fun i => a i=x) T).trans hts) (filter_subset (fun l => a l=a i) S)))
    rw [card_insert_of_notMem hv,card_union_of_disjoint hd] at hcard
    dsimp [U,V] at hcard
    unfold freq at hl hc hm
    omega
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact ⟨j,i,T,hj',hi',hlt,(insert_comm _ _ _).trans he,ht,hh⟩
  exact ⟨i,j,T,hi',hj',hgt,he,ht,hh⟩
private lemma irr_charge (h : Irr s a u b P) (w : ι → ℤ) (price : ℤ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hswap : ∀ i ∈ s, ∀ j ∈ s, a i < a j →
      price ≤ w i + ((u.filter fun t => a j - a i < b t).card:ℤ))
    (k : ℕ) (hk : 2*(k:ℤ) ≤ s.card)
    (hf : ∀ x : ℤ, freq a s x + k ≤ s.card) :
    (s.card:ℤ)*u.card + price*k ≤ P + ∑ i ∈ s, w i := by
  let := linearOrderOfSTO (WellOrderingRel (α:=κ))
  suffices aux : ∀ k : ℕ, ∀ S ⊆ s, 2*(k:ℤ) ≤ S.card →
      (∀ x : ℤ, freq a S x + k ≤ S.card) →
      (S.card:ℤ)*u.card + price*k ≤ ((frame a u b P S).card:ℤ) + ∑ i ∈ S, w i by
    exact (aux k s (Subset.refl _) hk hf).trans (add_le_add_left (frame_bound h) _)
  intro n
  induction n with
  | zero =>
    intro S hS _ _
    have hh := sum_nonneg (s:=S) (f:=w) (fun i hi => hw _ (hS hi))
    simpa using (frame_lower h hS).trans (le_add_of_nonneg_right hh)
  | succ n ih =>
    intro S hS hn hf
    obtain ⟨i,j,T,hi,hj,hlt,rfl,ht,hf⟩ := no_repeat_step (by omega) hn hf
    have hj' : j ∈ insert i (insert j T) := mem_insert_of_mem (mem_insert_self _ _)
    have hi' : i ∈ insert i (insert j T) := mem_insert_self _ _
    have hi'' : i ∉ insert j T := by
      simp [hi, show i ≠ j from fun h => hlt.ne (congrArg a h)]
    have hT : T ⊆ s := (subset_insert j T).trans ((subset_insert i _).trans hS)
    have ih' := ih T hT (by omega) (by simpa using hf)
    have ha := hswap i (hS hi') j (hS hj') hlt
    have hb := hw _ (hS hj')
    have hc := frame_extra h hi hj hlt hS
    rw [sum_insert hi'',sum_insert hj, ← ht,Nat.cast_succ]
    linarith only [ha,hb,hc,ih']

lemma Irr.mode (h : Irr s a u b P) {w : ι → ℤ} {price d : ℤ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hswap : ∀ i ∈ s, ∀ j ∈ s, a i < a j →
      price ≤ w i + ((u.filter fun t => a j - a i < b t).card:ℤ))
    (hd : 0 ≤ d) (hd' : 2*d+2 ≤ (s.card:ℤ))
    (hbound : P + (∑ i ∈ s, w i) < (s.card:ℤ)*u.card + price*(d+1)) :
    ∃ x : ℤ, (s.card:ℤ)-d ≤ freq a s x := by
  by_contra! hf
  have hh := irr_charge h w price hw hswap (d+1).toNat (by omega)
    (fun x => by have := hf x;omega)
  rw [Int.toNat_of_nonneg (by omega)] at hh
  exact hbound.not_ge hh

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

lemma Irr.value (h : Irr s a u b P) {p x : ℤ} (hp : ∀ i ∈ s, a i ≤ p)
    (hf : 0 < freq a s x) : 0 < x ∧ x ≤ p := by
  unfold freq at hf
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (s.filter (fun i => a i = x)).card by omega)
  obtain ⟨his,he⟩ := mem_filter.mp hi
  rw [← he]
  exact ⟨h.pos i his,hp i his⟩

lemma Irr.lowerFreq (h : Irr s a u b P) (x : ℤ) :
    freq a s x * x ≤ P := by
  have hs := filter_subset (fun i => a i = x) s
  have hh := sum_le_sum_of_subset_of_nonneg (f:=a) hs (fun i hi _ => (h.pos i hi).le)
  rw [h.left_sum,sum_congr rfl (fun i hi => (mem_filter.mp hi).2),sum_const,nsmul_eq_mul] at hh
  exact hh

lemma Irr.upperFreq (h : Irr s a u b P) {p : ℤ} (hp : ∀ i ∈ s, a i ≤ p) (x : ℤ) :
    P + freq a s x * (p-x) ≤ (s.card:ℤ)*p := by
  have hs := filter_subset (fun i => a i = x) s
  have hh := sum_le_sum_of_subset_of_nonneg (f:= fun i => p-a i) hs
    (fun i hi _ => sub_nonneg.mpr (hp _ hi))
  rw [sum_congr rfl (fun i hi => congrArg (p-·) (mem_filter.mp hi).2),sum_const,
    nsmul_eq_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,h.left_sum] at hh
  unfold freq
  omega

lemma Irr.top (h : Irr s a u b P) {p : ℤ} (hp : ∀ i ∈ s, a i ≤ p) :
    P ≤ (s.card:ℤ)*p := by
  rw [←h.left_sum]
  exact (sum_le_sum hp).trans_eq (by rw [sum_const,nsmul_eq_mul])

lemma Irr.level (h : Irr s a u b P) {p : ℤ} (hp : ∀ i ∈ s, a i ≤ p)
    (d : ℤ) :
    P ≤ (s.card:ℤ)*d + ((s.filter fun i => d < a i).card:ℤ)*(p-d) := by
  have hh : ∑ i ∈ s, a i ≤ ∑ i ∈ s, (d + if d < a i then p-d else 0) := by
    apply sum_le_sum
    intro i hi
    have := hp i hi
    split <;> omega
  rw [h.left_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at hh
  exact hh

lemma Irr.modeLeft (h : Irr s a u b P) {p r : ℤ}
    (hp : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u, b j ≤ r)
    (hpn : (u.card:ℤ) ≤ p) (hrn : r ≤ (u.card:ℤ))
    (hshort : 2*(p-u.card)+2 ≤ (s.card:ℤ)) :
    ∃ x : ℤ, (s.card:ℤ)-(p-u.card) ≤ freq a s x := by
  refine h.mode (w:=fun i => p-a i) (price:=s.card) (fun i hi => sub_nonneg.mpr (hp _ hi))
    ?_ (by omega) hshort ?_
  · intro i _ j hj hij
    have h₁ := h.swap.level hr (a j-a i)
    have h₂ := h.mass
    have h₃ := hp _ hj
    let z : ℤ := (u.filter fun k => a j-a i < b k).card
    have hz : 0 ≤ z := by unfold z;omega
    have hz' : z*(r-(a j-a i)) ≤ z*(u.card:ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) hz
    have hu : 0 < (u.card:ℤ) := by exact_mod_cast h.swap.left.card_pos
    suffices (s.card:ℤ) ≤ a j-a i+z by unfold z at this;omega
    apply le_of_mul_le_mul_right _ hu
    unfold z at *
    linarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,h.left_sum]
  have hm : 0 < (s.card:ℤ) := by exact_mod_cast h.left.card_pos
  linarith

lemma Irr.modeRight (h : Irr s a u b P) {p r : ℤ}
    (hp : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u, b j ≤ r)
    (he : (s.card:ℤ)*u.card < P) (hpn : (u.card:ℤ) ≤ p) (hrn : r ≤ (u.card:ℤ))
    (hshort : 2*(p-u.card)+2 ≤ (u.card:ℤ)) :
    ∃ y : ℤ, (u.card:ℤ)-(p-u.card) ≤ freq b u y := by
  let v := s.filter fun i => r-1 < a i
  have hm : 0 < (s.card:ℤ) := by exact_mod_cast h.left.card_pos
  have hv : P ≤ (s.card:ℤ)*(r-1) + (v.card:ℤ)*(p-(r-1)) := h.level hp _
  refine h.swap.mode (w:=fun _ => 0) (price:=v.card) (fun _ _ => le_rfl) ?_ (by omega) hshort ?_
  · intro i hi j hj _
    have := h.swap.pos _ hi
    have := hr _ hj
    rw [zero_add]
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro t ht
    obtain ⟨ht,hl⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,by omega⟩
  have hz : (v.card:ℤ) ≤ s.card := Int.ofNat_le.mpr (card_le_card (filter_subset _ _))
  have hz' : 0 < (v.card:ℤ) := by
    by_contra! hh
    rw [show (v.card:ℤ)=0 by omega,zero_mul,add_zero] at hv
    have := mul_le_mul_of_nonneg_left (show r-1 ≤ (u.card:ℤ) by omega) hm.le
    omega
  rw [sum_const_zero,add_zero]
  have := mul_nonneg (show 0 ≤ (s.card:ℤ)-v.card by omega) (show 0 ≤ (u.card:ℤ)-(r-1) by omega)
  linarith

lemma Irr.lastLeft (h : Irr s a u b P) {p : ℤ}
    (hp : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u, b j ≤ (s.card:ℤ)+1)
    (he : (s.card:ℤ)*u.card < P) (hshort : 4 ≤ (s.card:ℤ))
    (hclose : (s.card:ℤ)*(p-1) ≤ P) :
    ∃ x : ℤ, (s.card:ℤ)-1 ≤ freq a s x := by
  by_cases hlow : ∃ i ∈ s, a i ≤ p-s.card
  · obtain ⟨i,hi,h₀⟩ := hlow
    have he' : ∀ j ∈ s.erase i, a j = p := by
      have hu : ∀ j ∈ s.erase i, a j ≤ p := fun j hj => hp _ (mem_erase.mp hj).2
      apply (sum_eq_sum_iff_of_le hu).mp
      have hz := sum_le_sum hu
      rw [sum_erase_eq_sub hi,h.left_sum,sum_const,nsmul_eq_mul,
        show ((s.erase i).card:ℤ)=(s.card:ℤ)-1 by have := card_erase_add_one hi;omega] at hz ⊢
      linarith
    refine ⟨p,?_⟩
    have hs : s.erase i ⊆ s.filter (fun i => a i=p) :=
      fun j hj => mem_filter.mpr ⟨(mem_erase.mp hj).2,he' _ hj⟩
    have := card_le_card hs
    have := card_erase_add_one hi
    unfold freq
    omega
  push Not at hlow
  refine h.mode (w:=fun _ => 0) (price:=P-(s.card:ℤ)*u.card)
    (fun _ _ => le_rfl) ?_ (by omega) (by omega) ?_
  · intro i hi j hj _
    have hh := h.swap.level hr s.card
    rw [show (s.card:ℤ)+1-s.card=1 by omega,mul_one,mul_comm (u.card:ℤ)] at hh
    have := hp _ hj
    have := hlow _ hi
    have hs := card_le_card (show (u.filter fun t => (s.card:ℤ) < b t) ⊆
        u.filter (fun t => a j - a i < b t) from by
      intro t ht
      obtain ⟨ht,hh⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨ht,by omega⟩)
    omega
  rw [sum_const_zero]
  linarith

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

noncomputable def tailRows (s : Finset ι) (a : ι → ℤ) (x : ℤ) :=
  s \ s.filter (fun i => a i = x)

lemma tailRows_sub (s : Finset ι) (a : ι → ℤ) (x : ℤ) :
    tailRows s a x ⊆ s := sdiff_subset

lemma Irr.tailRows_sum (h : Irr s a u b P) (x : ℤ) :
    (∑ i ∈ tailRows s a x, a i) = P - freq a s x * x := by
  unfold tailRows freq
  rw [sum_sdiff_eq_sub (filter_subset _ _),h.left_sum,
    sum_congr rfl (fun i hi => (mem_filter.mp hi).2),sum_const,nsmul_eq_mul]

lemma fillRows {X : Finset ι} {x k : ℤ} (hx : X ⊆ tailRows s a x)
    (hk : 0 ≤ k) (hk' : k ≤ freq a s x) :
    ∃ S ⊆ s, (S.card:ℤ)=X.card+k ∧ (∑ i ∈ S, a i) = (∑ i ∈ X,a i) + k*x := by
  unfold freq at hk'
  obtain ⟨Y,hY,hc⟩ := exists_subset_card_eq (show k.toNat ≤ (s.filter (fun i => a i=x)).card by omega)
  have hd : Disjoint X Y := disjoint_left.mpr (fun i hi hi' => (mem_sdiff.mp (hx hi)).2 (hY hi'))
  refine ⟨X ∪ Y,union_subset (hx.trans (tailRows_sub _ _ _)) (hY.trans (filter_subset _ _)),?_,?_⟩
  · rw [card_union_of_disjoint hd,hc]
    omega
  rw [sum_union hd,sum_congr rfl (fun i hi => (mem_filter.mp (hY hi)).2),
    sum_const,nsmul_eq_mul,hc,Int.toNat_of_nonneg hk]

lemma Irr.frequent_coprime (h : Irr s a u b P) {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hf : y < 2 * freq a s x) (hg : x < 2 * freq b u y) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra he
  let z : ℤ := Int.gcd x y
  have hz : 2 ≤ z := by
    have := Int.gcd_pos_of_ne_zero_left y hx.ne'
    dsimp [z]
    omega
  obtain ⟨l,hl⟩ : z ∣ y := Int.gcd_dvd_right _ _
  obtain ⟨k,hk⟩ : z ∣ x := Int.gcd_dvd_left _ _
  have hk₀ : 0 < k := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ z by omega) hh
    omega
  have hl₀ : 0 < l := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ z by omega) hh
    omega
  have hf' : l < freq a s x := by
    have := mul_le_mul_of_nonneg_right hz hl₀.le
    omega
  have hg' : k < freq b u y := by
    have := mul_le_mul_of_nonneg_right hz hk₀.le
    omega
  obtain ⟨X,hX,hc,hs⟩ := fillRows (empty_subset (tailRows s a x)) hl₀.le hf'.le
  obtain ⟨Y,hY,hd,ht⟩ := fillRows (empty_subset (tailRows u b y)) hk₀.le hg'.le
  have hsum : ∑ i ∈ X, a i = ∑ j ∈ Y, b j := by
    rw [hs,ht,hk,hl,sum_empty,sum_empty];ring
  have hle : freq a s x ≤ s.card := by
    unfold freq
    exact Int.ofNat_le.mpr (card_le_card (filter_subset _ _))
  rcases h.blocks X hX Y hY hsum with ⟨rfl,_⟩|⟨rfl,_⟩
  · simp at hc;omega
  simp at hc
  omega

private lemma residues_point {x y a : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hxy : IsCoprime x y) (ha : 0 < a) (ha' : a < x+y) :
    ∃ c d : ℤ, 1 ≤ c ∧ c ≤ y ∧ 0 ≤ d ∧ d ≤ x ∧ a = c*x - d*y := by
  obtain ⟨u,v,hu⟩ := hxy
  let c := (a*u-1) % y + 1
  have hc : 1 ≤ c := by have := Int.emod_nonneg (a*u-1) hy.ne';dsimp [c];omega
  have hc' : c ≤ y := by have := Int.emod_lt_of_pos (a*u-1) hy;dsimp [c];omega
  have hdiv : y ∣ c*x-a := by
    have he : c ≡ a*u [ZMOD y] := by
      simpa [c] using (Int.mod_modEq (a*u-1) y).add (Int.ModEq.refl 1)
    have he' : a*u*x ≡ a [ZMOD y] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨a*v,by linear_combination -a * hu⟩
    exact Int.modEq_iff_dvd.mp ((he.mul_right x).trans he').symm
  obtain ⟨d,hd⟩ := hdiv
  have hd₀ : 0 ≤ d := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hy.le
    have := mul_le_mul_of_nonneg_right hc hx.le
    linarith
  have hd₁ : d ≤ x := by
    apply le_of_mul_le_mul_left _ hy
    have := mul_le_mul_of_nonneg_right hc' hx.le
    linarith
  exact ⟨c,d,hc,hc',hd₀,hd₁,by linarith⟩

private structure Dim (s : Finset ι) (a : ι → ℤ) (x y p : ℤ)
    (X : Finset ι) (U : ℤ) : Prop where
  sub : X ⊆ tailRows s a x
  card : (X.card:ℤ) ≤ U
  bound : U ≤ y
  sum : (∑ i ∈ X,a i) ≤ U*x
  strict : 2*x > p → X.Nonempty → (∑ i ∈ X,a i) < U*x

private structure Spot (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ)
    (x y p r q : ℤ) (X : Finset ι) (Y : Finset κ) (U V : ℤ) : Prop where
  fst : Dim s a x y p X U
  snd : Dim u b y x r Y V
  diff : (∑ i ∈ X,a i) - (∑ j ∈ Y,b j) = U*x - V*y
  pos : U*x - V*y ≤ q ∨ Y = tailRows u b y
  neg : V*y - U*x ≤ q ∨ X = tailRows s a x
  nz : X.Nonempty ∨ Y.Nonempty ∨ U = 0 ∧ V = 0

variable {x y p r q : ℤ} {X : Finset ι} {Y : Finset κ} {U V : ℤ}

private lemma Spot.swap (H : Spot s a u b x y p r q X Y U V) :
    Spot u b s a y x r p q Y X V U :=
  ⟨H.snd,H.fst,by linarith only [H.diff],H.neg,H.pos,
    H.nz.elim (fun h => Or.inr (Or.inl h)) (fun h => h.imp_right And.symm |>.elim
      Or.inl (fun h => Or.inr (Or.inr h)))⟩

private lemma Spot.reach (H : Spot s a u b x y p r q X Y U V)
    (h : Irr s a u b P) (_hx : 0 < x) (hy : 0 < y)
    (hm : r < 2*(s.card:ℤ)) (hn : p < 2*(u.card:ℤ))
    (he : (s.card:ℤ)*u.card < P)
    (hf : y-U ≤ freq a s x) (hg : x-V ≤ freq b u y) :
    (u.card:ℤ) ≤ x ∧ (s.card:ℤ) ≤ y ∧ P < x*y := by
  obtain ⟨A,hA,hc,hs⟩ := fillRows H.fst.sub (sub_nonneg.mpr H.fst.bound) hf
  obtain ⟨B,hB,hd,ht⟩ := fillRows H.snd.sub (sub_nonneg.mpr H.snd.bound) hg
  have heq : ∑ i ∈ A, a i = ∑ j ∈ B, b j := by linarith only [hs,ht,H.diff]
  have hb := H.fst.bound
  have hb' := H.snd.bound
  rcases h.blocks A hA B hB heq with ⟨rfl,rfl⟩|⟨heA,heB⟩
  · rw [card_empty] at hc hd
    rcases H.nz with hX|hY|⟨rfl,rfl⟩
    · have := hX.card_pos;omega
    · have := hY.card_pos;omega
    omega
  subst A B
  have hA' := H.fst.card
  have hB' := H.snd.card
  have h₁ : (u.card:ℤ) ≤ x := by omega
  have h₂ : (s.card:ℤ) ≤ y := by omega
  refine ⟨h₁,h₂,?_⟩
  rw [h.left_sum] at hs
  rw [h.swap.left_sum] at ht
  by_cases hl : X.Nonempty
  · linarith only [H.fst.strict (by omega) hl,hs]
  by_cases hr : Y.Nonempty
  · linarith only [H.snd.strict (by omega) hr,ht]
  obtain ⟨rfl,rfl⟩ := (H.nz.resolve_left hl).resolve_left hr
  have hX : X = ∅ := not_nonempty_iff_eq_empty.mp hl
  have hY : Y = ∅ := not_nonempty_iff_eq_empty.mp hr
  rw [hX,card_empty] at hc
  rw [hY,card_empty] at hd
  have h' := H.fst.sum
  have hc' : (s.card:ℤ) = y := by omega
  have hd' : (u.card:ℤ) = x := by omega
  rw [hc',hd'] at he
  linarith

private structure Arc (s : Finset ι) (a : ι → ℤ) (x y p q : ℤ) : Prop where
  pos : 0 < x
  low : ∀ i ∈ s, a i ≤ p
  gap : p < x+y
  big : x*y + 2*q ≤ 2*freq a s x*x
  limit : p ≤ q

private structure Peaks (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ)
    (P x y p r q : ℤ) : Prop where
  base : Irr s a u b P
  fast : (s.card:ℤ)*u.card < P
  fst : Arc s a x y p q
  snd : Arc u b y x r q
  highL : p < 2*(u.card:ℤ)
  highR : r < 2*(s.card:ℤ)
  cop : IsCoprime x y
  qpos : 0 < q
  bad : ¬((u.card:ℤ) ≤ x ∧ (s.card:ℤ) ≤ y ∧ P < x*y)

private lemma Peaks.swap (T : Peaks s a u b P x y p r q) : Peaks u b s a P y x r p q :=
  ⟨T.base.swap,by simpa [mul_comm] using T.fast,T.snd,T.fst,T.highR,T.highL,T.cop.symm,T.qpos,
    fun h => T.bad ⟨h.2.1,h.1,by rw [mul_comm]; exact h.2.2⟩⟩

private lemma Peaks.smaller (T : Peaks s a u b P x y p r q)
    (H : Spot s a u b x y p r q X Y U V) (hl : freq a s x < y-U) :
    2*U ≤ y ∧ 2*V ≤ x := by
  have hx := T.fst.pos
  have hy := T.snd.pos
  have hf := T.fst.big
  have hg := T.snd.big
  have h₁ := mul_lt_mul_of_pos_right hl hx
  have h₂ := T.qpos
  refine ⟨?_,?_⟩
  · apply le_of_mul_le_mul_right _ hx
    linarith
  apply le_of_mul_le_mul_right _ hy
  rcases H.neg with hn|hh
  · linarith
  have h₃ := H.diff
  rw [hh,T.base.tailRows_sum] at h₃
  have h₄ : (∑ j ∈ Y, b j) ≤ P - freq b u y * y := by
    rw [← T.base.swap.tailRows_sum]
    exact sum_le_sum_of_subset_of_nonneg H.snd.sub
      (fun i hi _ => (T.base.swap.pos _ (tailRows_sub _ _ _ hi)).le)
  linarith

private lemma Peaks.small (T : Peaks s a u b P x y p r q)
    (H : Spot s a u b x y p r q X Y U V) : 2*U ≤ y ∧ 2*V ≤ x := by
  by_cases hl : y-U ≤ freq a s x
  · by_cases hr : x-V ≤ freq b u y
    · exact (T.bad (H.reach T.base T.fst.pos T.snd.pos T.highR T.highL T.fast hl hr)).elim
    exact (T.swap.smaller H.swap (lt_of_not_ge hr)).symm
  exact T.smaller H (lt_of_not_ge hl)

private lemma Peaks.atom (T : Peaks s a u b P x y p r q) {i : ι} (hi : i ∈ tailRows s a x) :
    ∃ c d : ℤ, Spot s a u b x y p r q {i} ∅ c d := by
  have his := tailRows_sub _ _ _ hi
  have ha := T.base.pos _ his
  have hap := T.fst.low _ his
  have haq := hap.trans T.fst.limit
  have hn : a i ≠ x := fun he => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨his,he⟩)
  obtain ⟨c,d,hc,hc',hd,hd',he⟩ := residues_point T.fst.pos T.snd.pos T.cop ha
    (hap.trans_lt T.fst.gap)
  have hdy := mul_nonneg hd T.snd.pos.le
  refine ⟨c,d,⟨singleton_subset_iff.mpr hi,by simpa, hc',?_,?_⟩,
    ⟨empty_subset _,by simpa,hd',by simpa using hdy,?_⟩,?_,Or.inl ?_,Or.inl ?_,Or.inl
      (singleton_nonempty _)⟩
  · rw [sum_singleton];omega
  · intro hx _
    rw [sum_singleton]
    by_cases h₀ : c=1
    · rw [h₀,one_mul] at he ⊢;omega
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ c by omega) T.fst.pos.le
    omega
  · intro _ h
    exact (not_nonempty_empty h).elim
  · rw [sum_empty, sum_singleton];omega
  · omega
  · omega

private lemma Peaks.step (T : Peaks s a u b P x y p r q)
    (H : Spot s a u b x y p r q X Y U V)
    (hor : U*x ≤ V*y ∨ Y = tailRows u b y) (hm : X ≠ tailRows s a x) :
    ∃ i ∉ X, ∃ U' V' : ℤ, Spot s a u b x y p r q (insert i X) Y U' V' := by
  obtain ⟨i,hi,hix⟩ := (ssubset_iff_of_subset H.fst.sub).mp
    ⟨H.fst.sub,fun h₀ => hm (Subset.antisymm H.fst.sub h₀)⟩
  obtain ⟨c,d,hcd⟩ := T.atom hi
  have hsmall := T.small H
  have hsmall' := T.small hcd
  have hcx : 1 ≤ c := by simpa using hcd.fst.card
  have hdy : 0 ≤ d := by simpa using hcd.snd.card
  have hc' := hcd.fst.sum
  rw [sum_singleton] at hc'
  have hd' := mul_nonneg hdy T.snd.pos.le
  have he := hcd.diff
  rw [sum_singleton,sum_empty] at he
  have hx := H.fst.sum
  have hy := H.snd.sum
  have ha := T.base.pos _ (tailRows_sub _ _ _ hi)
  have hq := (T.fst.low _ (tailRows_sub _ _ _ hi)).trans T.fst.limit
  refine ⟨i,hix,U+c,V+d,⟨insert_subset hi H.fst.sub,?_,by omega,?_,?_⟩,
    ⟨H.snd.sub,?_,by omega,?_,?_⟩,?_,?_,?_,Or.inl (insert_nonempty _ _)⟩
  · rw [card_insert_of_notMem hix]
    have := H.fst.card
    omega
  · rw [sum_insert hix];linarith
  · intro hx' _
    have hstrict := hcd.fst.strict hx' (singleton_nonempty _)
    rw [sum_singleton] at hstrict
    rw [sum_insert hix]
    linarith
  · have := H.snd.card;omega
  · linarith
  · intro hy' hn
    linarith only [H.snd.strict hy' hn,hd']
  · rw [sum_insert hix]
    linarith only [H.diff,he]
  · rcases hor with hor|hor
    · left;linarith
    exact Or.inr hor
  left
  have hh := H.neg.resolve_right hm
  linarith

private lemma Peaks.maximal (T : Peaks s a u b P x y p r q)
    (H : Spot s a u b x y p r q X Y U V)
    (hor : U*x ≤ V*y ∨ Y = tailRows u b y)
    (hmax : ∀ X' Y' U' V', Spot s a u b x y p r q X' Y' U' V' →
      X'.card + Y'.card ≤ X.card + Y.card) : X = tailRows s a x := by
  by_contra hm
  obtain ⟨i,hi,U',V',h⟩ := T.step H hor hm
  have hh := hmax _ _ _ _ h
  rw [card_insert_of_notMem hi] at hh
  omega

private lemma Peaks.impossible (T : Peaks s a u b P x y p r q) : False := by
  let good := fun W : Finset ι × Finset κ =>
    ∃ U V, Spot s a u b x y p r q W.1 W.2 U V
  let S := (s.powerset ×ˢ u.powerset).filter good
  have hS : S.Nonempty := by
    have hx := T.fst.pos
    have hy := T.snd.pos
    have hq := T.qpos
    refine ⟨(∅,∅),mem_filter.mpr ⟨by simp,0,0,
      ⟨empty_subset _,by simp,hy.le,by simp,by simp⟩,
      ⟨empty_subset _,by simp,hx.le,by simp,by simp⟩,by simp,
      Or.inl (by simpa using hq.le),Or.inl (by simpa using hq.le),
      Or.inr (Or.inr ⟨rfl,rfl⟩)⟩⟩
  obtain ⟨⟨X,Y⟩,hXY,hmax⟩ := exists_max_image S (fun W => W.1.card+W.2.card) hS
  obtain ⟨U,V,H⟩ := (mem_filter.mp hXY).2
  have hm : ∀ X' Y' U' V', Spot s a u b x y p r q X' Y' U' V' →
      X'.card + Y'.card ≤ X.card + Y.card := by
    intro X' Y' U' V' h
    apply hmax (X',Y')
    exact mem_filter.mpr ⟨mem_product.mpr ⟨
      mem_powerset.mpr (h.fst.sub.trans (tailRows_sub _ _ _)),
      mem_powerset.mpr (h.snd.sub.trans (tailRows_sub _ _ _))⟩,U',V',h⟩
  have hm' : ∀ Y' X' V' U', Spot u b s a y x r p q Y' X' V' U' →
      Y'.card + X'.card ≤ Y.card + X.card :=
    fun _ _ _ _ h => by simpa [Nat.add_comm] using hm _ _ _ _ h.swap
  change Spot s a u b x y p r q X Y U V at H
  have he : X = tailRows s a x ∧ Y = tailRows u b y := by
    rcases le_total (U*x) (V*y) with hl|hr
    · have h₁ := T.maximal H (Or.inl hl) hm
      exact ⟨h₁,T.swap.maximal H.swap (Or.inr h₁) hm'⟩
    have h₂ := T.swap.maximal H.swap (Or.inl hr) hm'
    exact ⟨T.maximal H (Or.inr h₂) hm,h₂⟩
  have hh := H.diff
  rw [he.1,he.2,T.base.tailRows_sum,T.base.swap.tailRows_sum] at hh
  have h₀ : (U+freq a s x)*x = (V+freq b u y)*y := by linarith
  have hd := T.cop.symm.dvd_of_dvd_mul_right (show y ∣ (U+freq a s x)*x by
    rw [h₀];exact dvd_mul_left _ _)
  have hv := T.cop.dvd_of_dvd_mul_right (show x ∣ (V+freq b u y)*y by
    rw [← h₀];exact dvd_mul_left _ _)
  have hx := T.fst.pos
  have hy := T.snd.pos
  have hq := T.qpos
  have hfx : 0 < freq a s x := pos_of_mul_pos_left (by
    have := mul_pos hx hy
    linarith only [this,hq,T.fst.big]) hx.le
  have hgy : 0 < freq b u y := pos_of_mul_pos_left (by
    have := mul_pos hx hy
    linarith only [this,hq,T.snd.big]) hy.le
  have hu := H.fst.card
  have hw := H.snd.card
  have hd' := Int.le_of_dvd (by omega) hd
  have hv' := Int.le_of_dvd (by omega) hv
  exact T.bad (H.reach T.base hx hy T.highR T.highL T.fast (by omega) (by omega))

theorem Irr.copoint (h : Irr s a u b P) (hp : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u, b j ≤ r)
    (he : (s.card:ℤ)*u.card < P) (hx : 0 < x) (hy : 0 < y) (hp₀ : 0 < p)
    (hrp : r ≤ p) (hxy : p < x+y)
    (hm : r < 2*(s.card:ℤ)) (hn : p < 2*(u.card:ℤ))
    (hf : x*y + 2*p ≤ 2*freq a s x*x) (hg : x*y + 2*p ≤ 2*freq b u y*y) :
    (u.card:ℤ) ≤ x ∧ (s.card:ℤ) ≤ y ∧ IsCoprime x y ∧ P < x*y := by
  have hc := h.frequent_coprime hx hy
    (by apply lt_of_mul_lt_mul_right _ hx.le;linarith)
    (by apply lt_of_mul_lt_mul_right _ hy.le;linarith)
  have HH : (u.card:ℤ) ≤ x ∧ (s.card:ℤ) ≤ y ∧ P < x*y := by
    by_contra hbad
    exact Peaks.impossible (s:=s) (a:=a) (u:=u) (b:=b) (x:=x) (y:=y)
      (p:=p) (r:=r) (q:=p) (P:=P)
      ⟨h,he,⟨hx,hp,hxy,hf,le_rfl⟩,⟨hy,hr,by omega,by simpa [mul_comm] using hg,hrp⟩,
        hn,hm,hc,hp₀,hbad⟩
  exact ⟨HH.1,HH.2.1,hc,HH.2.2⟩

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical

private lemma step_one {s t : ℕ} : (1+t*s).Coprime s := by
  apply Nat.coprime_of_dvd
  intro k hk hd hd'
  have hh := Nat.dvd_sub hd (dvd_mul_of_dvd_right hd' t)
  rw [Nat.add_sub_cancel_right] at hh
  exact hk.not_dvd_one hh

private lemma step_two {s t p : ℕ} (hp : p.Prime) (h : p ∣ 1+t*s)
    {j : ℕ} (hj : 0 < j) (hpj : j < p) : ¬ p ∣ 1+(t+j)*s := by
  intro hh
  rw [Nat.add_mul,←Nat.add_assoc] at hh
  have ht := Nat.dvd_sub hh h
  rw [Nat.add_sub_cancel_left] at ht
  rcases hp.dvd_mul.mp ht with h₀|h₀
  · exact Nat.not_dvd_of_pos_of_lt hj hpj h₀
  have h₁ := Nat.dvd_sub h (dvd_mul_of_dvd_right h₀ t)
  rw [Nat.add_sub_cancel_right] at h₁
  exact hp.not_dvd_one h₁

private lemma step_gap {n s : ℕ} (hs : 0 < s) :
    ∃ t, n < 1+t*s ∧ 1+t*s ≤ n+s := by
  have := Nat.lt_div_mul_add (a:=n) hs
  have := Nat.div_mul_le_self n s
  by_cases h : n/s*s = n
  · exact ⟨n/s,by omega⟩
  exact ⟨n/s+1,by rw [Nat.add_mul];omega⟩

private lemma prime_step {r n p : ℕ} (hr : 0 < r)
    (hp : p.Prime) (hl : 17 ≤ p) (hd : p ∣ r) :
    ∃ x, n < x ∧ 8*x < 8*n+r ∧ Nat.Coprime x r := by
  obtain ⟨s,rfl⟩ := hd
  have hs : 0 < s := Nat.pos_of_mul_pos_left hr
  obtain ⟨t,ht,ht'⟩ := step_gap (n:=n) hs
  have hm := Nat.mul_le_mul_right s hl
  by_cases h : p ∣ 1+t*s
  · refine ⟨1+(t+1)*s,by rw [Nat.add_mul];omega,by rw [Nat.add_mul];omega,?_⟩
    exact ((hp.coprime_iff_not_dvd.mpr (step_two hp h (j:=1) (by omega) (by omega))).symm).mul_right step_one
  exact ⟨1+t*s,ht,by omega,(hp.coprime_iff_not_dvd.mpr h).symm.mul_right step_one⟩

private lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp' : 3 ≤ p) (hq' : 3 ≤ q)
    (t s : ℕ) :
    ∃ j ≤ 2, Nat.Coprime (1+(t+j)*s) (p*q*s) := by
  have aux : ∀ {j}, ¬p ∣ 1+(t+j)*s → ¬q ∣ 1+(t+j)*s →
      Nat.Coprime (1+(t+j)*s) (p*q*s) := by
    intro j h₁ h₂
    have h₃ := (hp.coprime_iff_not_dvd.mpr h₁).symm.mul_right (hq.coprime_iff_not_dvd.mpr h₂).symm
    exact h₃.mul_right step_one
  by_cases h : p ∣ 1+t*s
  · by_cases h' : q ∣ 1+(t+1)*s
    · exact ⟨2,by omega,aux (step_two hp h (by omega) (by omega))
        (step_two hq h' (j:=1) (by omega) (by omega))⟩
    exact ⟨1,by omega,aux (step_two hp h (by omega) (by omega)) h'⟩
  by_cases h' : q ∣ 1+t*s
  · by_cases h₁ : p ∣ 1+(t+1)*s
    · exact ⟨2,by omega,aux (step_two hp h₁ (j:=1) (by omega) (by omega))
        (step_two hq h' (by omega) (by omega))⟩
    exact ⟨1,by omega,aux h₁ (step_two hq h' (by omega) (by omega))⟩
  exact ⟨0,by omega,aux h h'⟩

private lemma pairs_step {r n p q : ℕ} (hr : 0 < r)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp' : 5 ≤ p) (hq' : 5 ≤ q) (h₁ : p ∣ r) (h₂ : q ∣ r) :
    ∃ x, n < x ∧ 8*x < 8*n+r ∧ Nat.Coprime x r := by
  have hcop := (Nat.coprime_primes hp hq).mpr hne
  obtain ⟨s,rfl⟩ := hcop.mul_dvd_of_dvd_of_dvd h₁ h₂
  have hs : 0 < s := Nat.pos_of_mul_pos_left hr
  obtain ⟨t,ht,ht'⟩ := step_gap (n:=n) hs
  obtain ⟨j,hj,hc⟩ := two_primes hp hq (by omega) (by omega) t s
  have hm := Nat.mul_le_mul_right s (Nat.mul_le_mul hp' hq')
  have hj' := Nat.mul_le_mul_right s hj
  exact ⟨_,by rw [Nat.add_mul];omega,by rw [Nat.add_mul];omega,hc⟩

private lemma two_holes {n p : ℕ} (hp : 5 ≤ p) :
    ∃ x, n < x ∧ x ≤ n+6 ∧ ¬2 ∣ x ∧ ¬3 ∣ x ∧ ¬p ∣ x := by
  have aux : ∃ x y, n < x ∧ x < y ∧ y ≤ n+6 ∧ y-x ≤ 4 ∧
      ¬2 ∣ x ∧ ¬3 ∣ x ∧ ¬2 ∣ y ∧ ¬3 ∣ y := by
    by_cases h : n % 6=0
    · exact ⟨n+1,n+5,by omega⟩
    by_cases h' : n % 6=5
    · exact ⟨n+2,n+6,by omega⟩
    exact ⟨n-n % 6+5,n-n % 6+7,by omega⟩
  obtain ⟨x,y,hx,hxy,hy,hd,h₂,h₃,h₂',h₃'⟩ := aux
  by_cases h : p ∣ x
  · exact ⟨y,by omega,hy,h₂',h₃',fun h₀ =>
      Nat.not_dvd_of_pos_of_lt (show 0 < y-x by omega) (by omega) (Nat.dvd_sub h₀ h)⟩
  exact ⟨x,hx,by omega,h₂,h₃,h⟩

private lemma gap_nat {r n : ℕ} (hr : 0 < r) :
    ∃ x, n < x ∧ (8*x < 8*n+r ∨ x ≤ n+6) ∧ Nat.Coprime x r := by
  by_cases h : ∃ p : ℕ, Nat.Prime p ∧ p ∣ r ∧ 17 ≤ p
  · obtain ⟨p,hp,hd,hl⟩ := h
    obtain ⟨x,hx,hx',hc⟩ := prime_step (n:=n) hr hp hl hd
    exact ⟨x,hx,Or.inl hx',hc⟩
  by_cases h' : ∃ p : ℕ, Nat.Prime p ∧ p ∣ r ∧ 5 ≤ p
  · obtain ⟨p,hp,hd,hl⟩ := h'
    by_cases ht : ∃ q : ℕ, Nat.Prime q ∧ q ∣ r ∧ 5 ≤ q ∧ p ≠ q
    · obtain ⟨q,hq,hd',hl',hne⟩ := ht
      obtain ⟨x,hx,hx',hc⟩ := pairs_step (n:=n) hr hp hq hne hl hl' hd hd'
      exact ⟨x,hx,Or.inl hx',hc⟩
    obtain ⟨x,hx,hx',h₂,h₃,h₀⟩ := two_holes (n:=n) hl
    refine ⟨x,hx,Or.inr hx',Nat.coprime_of_dvd ?_⟩
    intro k hk hkx hkr
    have hh : k = 2 ∨ k = 3 ∨ 5 ≤ k := by
      have := hk.two_le
      have hk' : k ≠ 4 := by rintro rfl;exact (by decide : ¬ Nat.Prime 4) hk
      omega
    rcases hh with rfl|rfl|hh
    · exact h₂ hkx
    · exact h₃ hkx
    have : p ≠ k := fun he => h₀ (he.symm ▸ hkx)
    exact ht ⟨k,hk,hkr,hh,this⟩
  obtain ⟨x,hx,hx',h₂,h₃,_⟩ := two_holes (n:=n) (p:=5) (by omega)
  refine ⟨x,hx,Or.inr hx',Nat.coprime_of_dvd ?_⟩
  intro k hk hkx hkr
  have hh : k = 2 ∨ k = 3 ∨ 5 ≤ k := by
    have := hk.two_le
    have hk' : k ≠ 4 := by rintro rfl;exact (by decide : ¬ Nat.Prime 4) hk
    omega
  rcases hh with rfl|rfl|hh
  · exact h₂ hkx
  · exact h₃ hkx
  exact h' ⟨k,hk,hkr,hh⟩

private lemma one_odd {n p k : ℕ} (hp : p.Prime) (hp' : 3 ≤ p) :
    ∃ x, n < x ∧ x ≤ n+4 ∧ Nat.Coprime x (2^k*p) := by
  obtain ⟨t,ht,ht'⟩ := step_gap (n:=n) (s:=2) (by omega)
  by_cases h : p ∣ 1+t*2
  · refine ⟨1+(t+1)*2,by omega,by omega,?_⟩
    exact (step_one.pow_right _).mul_right
      (hp.coprime_iff_not_dvd.mpr (step_two hp h (j:=1) (by omega) (by omega))).symm
  exact ⟨1+t*2,ht,by omega,(step_one.pow_right _).mul_right (hp.coprime_iff_not_dvd.mpr h).symm⟩

private lemma gap_tiny {r n : ℕ} (hr : r=6 ∨ r=10 ∨ r=12 ∨ r=14 ∨ r=15) :
    ∃ x, n < x ∧ x ≤ n+4 ∧ Nat.Coprime x r := by
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact one_odd (k:=1) (p:=3) (by decide) (by omega)
  · exact one_odd (k:=1) (p:=5) (by decide) (by omega)
  · exact one_odd (k:=2) (p:=3) (by decide) (by omega)
  · exact one_odd (k:=1) (p:=7) (by decide) (by omega)
  obtain ⟨j,hj,h⟩ := two_primes (p:=3) (q:=5) (by decide) (by decide) (by omega) (by omega) n 1
  exact ⟨1+(n+j)*1,by omega,by omega,h⟩

def Fits (m n p r P : ℤ) : Prop :=
  ∃ x y : ℤ, n ≤ x ∧ x ≤ p ∧ m ≤ y ∧ y ≤ r ∧ IsCoprime x y ∧ P < x*y

structure Hard (m n p r P : ℤ) : Prop where
  mpos : 0 < m
  npos : 0 < n
  big : m*n < P
  left : P ≤ m*p
  right : P ≤ n*r
  taller : r < p
  bad : ¬ Fits m n p r P

variable {m n p r P : ℤ}

lemma Hard.nlt (H : Hard m n p r P) : n < p :=
  lt_of_mul_lt_mul_left (H.big.trans_le H.left) H.mpos.le

lemma Hard.mlt (H : Hard m n p r P) : m < r := by
  apply lt_of_mul_lt_mul_left _ H.npos.le
  rw [mul_comm n m]
  exact H.big.trans_le H.right

lemma Hard.long (H : Hard m n p r P) : r < n := by
  have hm := H.mlt
  have hm' := H.mpos
  have hn := H.nlt
  have hp := H.taller
  by_contra! hf
  exact H.bad ⟨r+1,r,by omega,by omega,hm.le,le_rfl,⟨1,-1,by ring⟩,
    H.right.trans_lt (mul_lt_mul_of_pos_right (by omega) (by omega))⟩

lemma Hard.gap (H : Hard m n p r P) :
    8*(p-n) < r ∨ p-n ≤ 5 := by
  have hm := H.mlt
  have hm' := H.mpos
  have hn := H.npos
  obtain ⟨x,hx,hx',hc⟩ := gap_nat (r:=r.toNat) (n:=n.toNat) (by omega)
  have hc' : IsCoprime (x:ℤ) r :=
    Int.isCoprime_iff_nat_coprime.mpr (by rwa [Int.natAbs_natCast,
      show r.natAbs=r.toNat by omega])
  have hle : p < x := by
    by_contra! hle
    exact H.bad ⟨x,r,by omega,hle,hm.le,le_rfl,hc',
      H.right.trans_lt (mul_lt_mul_of_pos_right (by omega) (by omega))⟩
  omega

lemma Hard.tiny (H : Hard m n p r P) (hr : r=6 ∨ r=10 ∨ r=12 ∨ r=14 ∨ r=15) :
    p-n ≤ 3 := by
  have hm := H.mlt
  have hm' := H.mpos
  have hn := H.npos
  obtain ⟨x,hx,hx',hc⟩ := gap_tiny (r:=r.toNat) (n:=n.toNat) (by omega)
  have hc' : IsCoprime (x:ℤ) r :=
    Int.isCoprime_iff_nat_coprime.mpr (by rwa [Int.natAbs_natCast,
      show r.natAbs=r.toNat by omega])
  have hle : p < x := by
    by_contra! hle
    exact H.bad ⟨x,r,by omega,hle,hm.le,le_rfl,hc',
      H.right.trans_lt (mul_lt_mul_of_pos_right (by omega) (by omega))⟩
  omega

private lemma pow_neighbor {l : ℕ} (hl : l.Prime) (hp : 0 < p) (k : ℕ) :
    ∃ x : ℤ, p-1 ≤ x ∧ x ≤ p ∧ IsCoprime x ((l:ℤ)^k) := by
  have hc : IsCoprime p (l:ℤ) ∨ IsCoprime (p-1) (l:ℤ) := by
    simp only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    by_cases hd : l ∣ p.natAbs
    · right
      apply Nat.Coprime.symm
      apply hl.coprime_iff_not_dvd.mpr
      intro he
      have := Nat.dvd_sub hd he
      rw [show p.natAbs-(p-1).natAbs=1 by omega] at this
      exact hl.not_dvd_one this
    left
    exact (hl.coprime_iff_not_dvd.mpr hd).symm
  exact hc.elim (fun h => ⟨p,by omega,le_rfl,h.pow_right⟩)
    (fun h => ⟨p-1,le_rfl,by omega,h.pow_right⟩)

lemma Hard.fence (H : Hard m n p r P) {l : ℕ} (hl : l.Prime) (k : ℕ) :
    ((l:ℤ)^k) ≤ r → ((l:ℤ)^k) ≤ m := by
  have hm := H.mpos
  have hn := H.npos
  have hn' := H.nlt
  have hr := H.taller
  obtain ⟨x,hx,hx',hc⟩ := pow_neighbor (p:=p) hl (by omega) k
  intro hl'
  by_contra! hbad
  apply H.bad
  refine ⟨x,(l:ℤ)^k,by omega,hx',hbad.le,hl',hc,H.left.trans_lt ?_⟩
  have h₀ := mul_le_mul_of_nonneg_left (show m+1 ≤ (l:ℤ)^k by omega) (show 0 ≤ p by omega)
  have h₁ := mul_le_mul_of_nonneg_right hx (show 0 ≤ (l:ℤ)^k by omega)
  linarith

lemma Hard.half (H : Hard m n p r P) : r < 2*m := by
  have hm := H.mpos
  have hm' := H.mlt
  let k := Nat.log 2 r.toNat
  have hl := Nat.pow_log_le_self 2 (x:=r.toNat) (by omega)
  have hr := Nat.lt_pow_succ_log_self (show 1 < 2 by omega) r.toNat
  rw [pow_succ] at hr
  have h₁ : (2:ℤ)^k ≤ r := by
    have := Int.ofNat_le.mpr hl
    push_cast at this
    dsimp [k];omega
  have h₂ := H.fence Nat.prime_two k h₁
  have := Int.ofNat_lt.mpr hr
  push_cast at this h₂
  dsimp [k] at h₂
  omega

lemma Hard.few (H : Hard m n p r P) :
    (18 ≤ r ∧ (8*(p-n) ≤ r ∨ (p-n ≤ 5 ∧ r ≤ 39 ∧ 17 ≤ m ∧ r+13 ≤ 2*m))) ∨
    (r=15 ∧ p-n ≤ 3 ∧ 13 ≤ m) ∨
    (6 ≤ r ∧ m=r-1 ∧ p-n ≤ 3 ∧ m*(p-1) ≤ P) := by
  have hm := H.mpos
  have hm' := H.mlt
  have hn := H.npos
  have hn' := H.nlt
  have hr := H.taller
  have fence (l k : ℕ) (hl : Nat.Prime l) := H.fence hl k
  have f₂ := fence 2 1 (by decide)
  have f₃ := fence 3 1 (by decide)
  have f₄ := fence 2 2 (by decide)
  have f₅ := fence 5 1 (by decide)
  have f₇ := fence 7 1 (by decide)
  have f₈ := fence 2 3 (by decide)
  have f₉ := fence 3 2 (by decide)
  have f₁₁ := fence 11 1 (by decide)
  have f₁₃ := fence 13 1 (by decide)
  have f₁₆ := fence 2 4 (by decide)
  have f₁₇ := fence 17 1 (by decide)
  have f₁₉ := fence 19 1 (by decide)
  have f₂₃ := fence 23 1 (by decide)
  have f₃₂ := fence 2 5 (by decide)
  norm_num at f₂ f₃ f₄ f₅ f₇ f₈ f₉ f₁₁ f₁₃ f₁₆ f₁₇ f₁₉ f₂₃ f₃₂
  by_cases hh : 18 ≤ r
  · left
    refine ⟨hh,?_⟩
    have := H.gap
    omega
  have ht : r=6 ∨ r=10 ∨ r=12 ∨ r=14 ∨ r=15 := by omega
  have hgap := H.tiny ht
  by_cases h₁₅ : r=15
  · exact Or.inr (Or.inl ⟨h₁₅,hgap,by omega⟩)
  right;right
  have he : m = r-1 := by omega
  refine ⟨by omega,he,hgap,?_⟩
  have aux : ∀ l k : ℕ, l.Prime → (l:ℤ)^k = m → m*(p-1) ≤ P := by
    intro l k hl h₀
    obtain ⟨x,hx,hx',hc⟩ := pow_neighbor (p:=p) hl (by omega) k
    rw [h₀] at hc
    by_contra! ht
    exact H.bad ⟨x,m,by omega,hx',le_rfl,hm'.le,hc,by
      rw [mul_comm]; exact ht.trans_le (mul_le_mul_of_nonneg_left hx hm.le)⟩
  rcases ht with ht|ht|ht|ht|ht
  · exact aux 5 1 (by decide) (by norm_num;omega)
  · exact aux 3 2 (by decide) (by norm_num;omega)
  · exact aux 11 1 (by decide) (by norm_num;omega)
  · exact aux 13 1 (by decide) (by norm_num;omega)
  omega

end ZeroMass

namespace ZeroMass

variable {m n p r P x y f g : ℤ}

private lemma capY (H : Hard m n p r P) (hy : 0 < y) (hyr : y ≤ r)
    (hg : n-(p-n) ≤ g) (hg' : P + g*(r-y) ≤ n*r) : m-(p-n) ≤ y := by
  have hd := H.nlt
  have hr := H.long
  have hn := H.npos
  have hm := H.big
  have hh := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hyr)
  have hh' := mul_le_mul_of_nonneg_left (show r-y ≤ n by omega) (show 0 ≤ p-n by omega)
  apply le_of_mul_le_mul_left _ hn
  linarith

private lemma capX (H : Hard m n p r P) (hx : x ≤ p)
    (hf : m-(p-n) ≤ f) (hf' : P+f*(p-x) ≤ m*p) (hmd : 3*(p-n) ≤ m) :
    2*(p-x) ≤ 3*(p-n) := by
  have hm := H.mpos
  have he := H.big
  have hl := mul_le_mul_of_nonneg_right (show 2*m ≤ 3*f by omega) (sub_nonneg.mpr hx)
  apply le_of_mul_le_mul_left _ hm
  linarith

private lemma capF (H : Hard m n p r P) (hy : 0 < y)
    (hf : m-(p-n) ≤ f) (hg : n-(p-n) ≤ g) (hg' : g*y ≤ P)
    (hr : 18 ≤ r) (hd : 8*(p-n) ≤ r) : y+3 ≤ 2*f := by
  have hm := H.half
  have hp := H.taller
  have hm' := H.mpos
  have hle := H.left
  have hn := H.long
  have hy' : 7*y ≤ 9*m := by
    have h₁ := mul_le_mul_of_nonneg_right (show 7*p ≤ 9*g by omega) hy.le
    apply le_of_mul_le_mul_left _ (show 0 < p by omega)
    linarith
  omega

private lemma score_left (hx : 0 < x) (hx' : 2*p ≤ 3*x) (hf : y+3 ≤ 2*f) :
    x*y + 2*p ≤ 2*f*x := by
  have := mul_le_mul_of_nonneg_right hf hx.le
  linarith

private lemma score_right {k : ℤ} (hk : 0 < k)
    (hg : p ≤ k*(2*g-x)) (hy : 2*k ≤ y) :
    x*y + 2*p ≤ 2*g*y ∨ p ≤ 0 := by
  by_cases hp : 0 < p
  · left
    have h₁ : 0 ≤ 2*g-x :=
      nonneg_of_mul_nonneg_right (hp.le.trans hg) hk
    have := mul_le_mul_of_nonneg_right hy h₁
    linarith
  exact Or.inr (by omega)

lemma Hard.high (H : Hard m n p r P)
    (hx : 0 < x) (hxp : x ≤ p) (hy : 0 < y) (hyr : y ≤ r)
    (hf : m-(p-n) ≤ f) (hf' : P+f*(p-x) ≤ m*p)
    (hg : n-(p-n) ≤ g) (hg' : P+g*(r-y) ≤ n*r) (hgy : g*y ≤ P)
    (ha : (18 ≤ r ∧ (8*(p-n) ≤ r ∨ (p-n ≤ 5 ∧ r ≤ 39 ∧ 17 ≤ m ∧ r+13 ≤ 2*m))) ∨
      (r=15 ∧ p-n ≤ 3 ∧ 13 ≤ m)) :
    p < x+y ∧ x*y + 2*p ≤ 2*f*x ∧ x*y + 2*p ≤ 2*g*y := by
  have hm := H.half
  have hd := H.nlt
  have hn := H.long
  have hy' := capY H hy hyr hg hg'
  have hx' := capX H hxp hf hf' (by omega)
  refine ⟨by omega,score_left hx (by omega) ?_,?_⟩
  · rcases ha with ⟨hr,h | h⟩|h
    · exact capF H hy hf hg hgy hr h
    · omega
    omega
  by_cases hh : 6*(p-n) ≤ p
  · exact (score_right (k:=3) (by omega) (by omega) (by omega)).resolve_right (by omega)
  exact (score_right (k:=6) (by omega) (by omega) (by omega)).resolve_right (by omega)

lemma Hard.short (H : Hard m n p r P) (ha : 6 ≤ r ∧ m=r-1 ∧ p-n ≤ 3 ∧ m*(p-1) ≤ P) :
    3*(p-n) < n ∧ 2*(p-n)+2 ≤ n := by
  obtain ⟨hr,hm,hd,he⟩ := ha
  have hn := H.long
  have hp := H.nlt
  have hb := H.right
  have h₁ := mul_le_mul_of_nonneg_right (show 5 ≤ m by omega) (show 0 ≤ p-n-1 by omega)
  have h₂ : m*(p-n-1) ≤ n := by
    rw [show r=m+1 by omega] at hb
    linarith
  have hl : 5*(p-n-1) ≤ n := h₁.trans h₂
  by_cases h₃ : p-n = 3 <;> omega

lemma Hard.low (H : Hard m n p r P)
    (hx : 0 < x) (hxp : x ≤ p) (_hy : 0 < y) (hyr : y ≤ r)
    (hf : m-1 ≤ f) (hf' : P+f*(p-x) ≤ m*p)
    (hg : n-(p-n) ≤ g) (hg' : P+g*(r-y) ≤ n*r)
    (hc : IsCoprime x y) (ha : 6 ≤ r ∧ m=r-1 ∧ p-n ≤ 3 ∧ m*(p-1) ≤ P) :
    p < x+y ∧ x*y + 2*p ≤ 2*f*x ∧ x*y + 2*p ≤ 2*g*y := by
  have ht := H.short ha
  obtain ⟨hr,hm,hd,he⟩ := ha
  have hn := H.long
  have hp := H.nlt
  have hb := H.right
  have hx' : p-1 ≤ x := by
    by_contra! hl
    have := mul_le_mul_of_nonneg_left (show 2 ≤ p-x by omega) (show 0 ≤ f by omega)
    linarith
  have hy' : m ≤ y := by
    by_contra! hl
    have := mul_le_mul_of_nonneg_left (show 2 ≤ r-y by omega) (show 0 ≤ g by omega)
    have hh := H.big
    rw [show r=m+1 by omega] at hg' this
    linarith
  have heq : y=m := by
    by_contra hne
    have hy₀ : y=r := by omega
    apply H.bad
    refine ⟨x,y,by omega,hxp,hy',hyr,hc,?_⟩
    by_cases hh : n < x
    · rw [hy₀]
      exact hb.trans_lt (mul_lt_mul_of_pos_right hh (by omega))
    have he' := H.left
    rw [show p=n+1 by omega] at he'
    rw [show x=n by omega,show y=m+1 by omega]
    linarith
  have hd' : p-n=1 := by
    have h₁ := mul_le_mul_of_nonneg_right (show 5 ≤ m by omega) (show 0 ≤ p-n-1 by omega)
    rw [heq,show r=m+1 by omega] at hg'
    linarith
  refine ⟨by omega,score_left hx (by omega) (by omega),?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (show 5 ≤ y by omega)
    (show 0 ≤ 2*g-x by omega)
  linarith

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

variable {x y m n p r : ℤ}

lemma Fits.flip (h : Fits m n p r P) : Fits n m r p P := by
  obtain ⟨x,y,hn,hp,hm,hr,hc,he⟩ := h
  exact ⟨y,x,hm,hr,hn,hp,hc.symm,by rwa [mul_comm]⟩

lemma Fits.enlarge (h : Fits m n x y P) (hx : x ≤ p) (hy : y ≤ r) : Fits m n p r P := by
  obtain ⟨i,j,hn,hp,hm,hr,hc,he⟩ := h
  exact ⟨i,j,hn,hp.trans hx,hm,hr.trans hy,hc,he⟩

private lemma tall_fit (h : Irr s a u b P)
    (hp : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u, b j ≤ r)
    (he : (s.card:ℤ)*u.card < P) (hlt : r < p) :
    Fits s.card u.card p r P := by
  by_contra hbad
  have H : Hard s.card u.card p r P :=
    ⟨by exact_mod_cast h.left.card_pos,by exact_mod_cast h.swap.left.card_pos,
      he,h.top hp,h.swap.top hr,hlt,hbad⟩
  have hm := H.half
  have hn := H.long
  have hn' := H.nlt
  have hm' := H.mlt
  have hm₀ := H.mpos
  have hn₀ := H.npos
  have top := H.few
  have hshort : 2*(p-u.card)+2 ≤ (u.card:ℤ) := by
    rcases top with h|h|h
    · omega
    · omega
    exact (H.short h).2
  obtain ⟨y,hg⟩ := h.modeRight hp hr he hn'.le hn.le hshort
  obtain ⟨hy,hyr⟩ := h.swap.value hr (show 0 < freq b u y by omega)
  have hgy := h.swap.lowerFreq y
  have hg' := h.swap.upperFreq hr y
  have done : ∀ x : ℤ, 0 < x → x ≤ p →
      p < x+y ∧ x*y + 2*p ≤ 2*freq a s x*x ∧ x*y + 2*p ≤ 2*freq b u y*y → False := by
    rintro x hx hxp ⟨hxy,hf,hg⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.copoint hp hr he hx hy (by omega) hlt.le hxy hm
      (by omega) hf hg
    exact hbad ⟨x,y,h₁,hxp,h₂,hyr,h₃,h₄⟩
  rw [← or_assoc] at top
  rcases top with hhigh|hlow
  · obtain ⟨x,hf⟩ := h.modeLeft hp hr hn'.le hn.le (by omega)
    obtain ⟨hx,hxp⟩ := h.value hp (show 0 < freq a s x by omega)
    exact done x hx hxp (H.high hx hxp hy hyr hf (h.upperFreq hp x) hg hg' hgy hhigh)
  have h₀ := H.short hlow
  obtain ⟨x,hf⟩ := h.lastLeft hp (fun j hj => by have := hr j hj; omega) he (by omega) hlow.2.2.2
  obtain ⟨hx,hxp⟩ := h.value hp (show 0 < freq a s x by omega)
  have hc := h.frequent_coprime hx hy (by omega) (by omega)
  exact done x hx hxp (H.low hx hxp hy hyr hf (h.upperFreq hp x) hg hg' hc hlow)

private lemma edge_fit (h : Irr s a u b P)
    (hp : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u, b j ≤ r)
    (he : P=(s.card:ℤ)*u.card) (hc : ∀ j ∈ u, b j = s.card) :
    Fits s.card u.card p r (P-1) := by
  obtain ⟨y,_,_,hy,hy'⟩ := h.residue hc
  obtain ⟨i,hi,hmax⟩ := exists_max_image s a h.left
  obtain ⟨j,hj⟩ := h.swap.left
  have ha := h.top hmax
  have hm : 0 < (s.card:ℤ) := by exact_mod_cast h.left.card_pos
  have hn : (u.card:ℤ) ≤ a i := le_of_mul_le_mul_left (he.symm.le.trans ha) hm
  have hc' : IsCoprime (a i) (s.card:ℤ) := by
    obtain ⟨z,hz⟩ := hy' i hi
    obtain ⟨v,w,hw⟩ := hy
    exact ⟨w,v-w*z,by linear_combination hw + w * hz⟩
  refine ⟨a i,s.card,hn,hp i hi,le_rfl,?_,hc',?_⟩
  · rw [← hc _ hj]; exact hr _ hj
  rw [mul_comm]
  omega

private lemma strict_fit (h : Irr s a u b P)
    (hp : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u, b j ≤ r) (he : (s.card:ℤ)*u.card < P) :
    Fits s.card u.card p r P ∨ p = 2 ∧ r = 2 ∧ (s.card:ℤ) = 1 ∧ (u.card:ℤ) = 1 ∧ P = 2 := by
  obtain ⟨i,hi,ha⟩ := exists_max_image s a h.left
  obtain ⟨j,hj,hb⟩ := exists_max_image u b h.swap.left
  rcases lt_trichotomy (b j) (a i) with hl|heq|hg
  · exact Or.inl ((tall_fit h ha hb he hl).enlarge (hp _ hi) (hr _ hj))
  · obtain ⟨rfl,rfl⟩ := h.same hi hj heq.symm
    have h₁ : a i = P := by simpa using h.left_sum
    have hp' := hp i hi
    have hr' := hr j hj
    simp only [card_singleton,Nat.cast_one,one_mul] at he ⊢
    by_cases hlt : 2 < P
    · left
      exact ⟨P-1,P,by omega,by omega,by omega,by omega,⟨-1,1,by ring⟩,by nlinarith⟩
    have hc : IsCoprime (3:ℤ) 2 := ⟨1,-1,by ring⟩
    by_cases hp₁ : 3 ≤ p
    · exact Or.inl ⟨3,2,by omega,hp₁,by omega,by omega,hc,by omega⟩
    by_cases hr₁ : 3 ≤ r
    · exact Or.inl ⟨2,3,by omega,by omega,by omega,hr₁,hc.symm,by omega⟩
    exact Or.inr ⟨by omega,by omega,trivial,trivial,by omega⟩
  exact Or.inl ((tall_fit h.swap hb ha (by rwa [mul_comm]) hg).flip.enlarge (hp _ hi) (hr _ hj))

theorem Irr.complete (h : Irr s a u b P)
    (hp : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u, b j ≤ r) :
    (s.card:ℤ)*u.card ≤ P ∧ Fits s.card u.card p r (P-1) ∧
      ((s.card:ℤ)*u.card < P → Fits s.card u.card p r P ∨
        p = 2 ∧ r = 2 ∧ (s.card:ℤ) = 1 ∧ (u.card:ℤ) = 1 ∧ P = 2) := by
  refine ⟨h.mass,?_,strict_fit h hp hr⟩
  rcases h.mass.eq_or_lt with hh|hh
  · rcases h.equal hh.symm with hc|hc
    · exact (edge_fit h.swap hr hp (by rw [mul_comm];exact hh.symm) hc).flip
    exact edge_fit h hp hr hh.symm hc
  rcases strict_fit h hp hr hh with hf|hh
  · obtain ⟨x,y,hx,hx',hy,hy',hc,he⟩ := hf
    exact ⟨x,y,hx,hx',hy,hy',hc,by omega⟩
  exact ⟨1,2,by omega,by omega,by omega,by omega,⟨1,0,by ring⟩,by omega⟩

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

variable {m n p r A B C : ℤ}

lemma Irr.squeeze (h : Irr s a u b P)
    (hp : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u, b j ≤ r)
    (hh : P=(s.card:ℤ)*u.card) (hc : ∀ j ∈ u, b j = s.card)
    (hf : ¬ Fits s.card u.card p r P) :
    (∀ i ∈ s, a i = u.card) ∧ IsCoprime (u.card:ℤ) (s.card:ℤ) := by
  obtain ⟨y,_,_,hy,hy'⟩ := h.residue hc
  obtain ⟨i,hi,hmax⟩ := exists_max_image s a h.left
  obtain ⟨j,hj⟩ := h.swap.left
  have hm : 0 < (s.card:ℤ) := by exact_mod_cast h.left.card_pos
  have hn : (u.card:ℤ) ≤ a i := le_of_mul_le_mul_left (hh.symm.le.trans (h.top hmax)) hm
  have hc' : IsCoprime (a i) (s.card:ℤ) := by
    obtain ⟨z,hz⟩ := hy' i hi
    obtain ⟨v,w,hw⟩ := hy
    exact ⟨w,v-w*z,by linear_combination hw + w * hz⟩
  have htop : a i ≤ u.card := by
    by_contra! hgt
    exact hf ⟨a i,s.card,hn,hp _ hi,le_rfl,by rw [←hc _ hj];exact hr _ hj,
      hc',by rw [hh,mul_comm (a i)];exact mul_lt_mul_of_pos_left hgt hm⟩
  rw [le_antisymm htop hn] at hc'
  exact ⟨(sum_eq_sum_iff_of_le (fun k hk => (hmax k hk).trans htop)).mp
    (by rw [h.left_sum,hh,sum_const,nsmul_eq_mul]),hc'⟩

lemma no_strict (hm : 0 < m) (hn : 0 < n) (he : m*n ≤ P)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hca : 0 < C ∨ 0 < A ∧ 0 < B)
    (hw : ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → x ≤ r → y ≤ p → IsCoprime x y →
      A*x+B*y+C*(x*y) ≤ A*m+B*n+C*P) : ¬ Fits m n p r P := by
  rintro ⟨y,x,hy,hp,hx,hr,hcop,hlt⟩
  rw [mul_comm] at hlt
  have hh := hw x y (by omega) (by omega) hr hp hcop.symm
  have h₁ := mul_le_mul_of_nonneg_left hx ha
  have h₂ := mul_le_mul_of_nonneg_left hy hb
  have h₃ := mul_le_mul_of_nonneg_left hlt.le hc
  rcases hca with h|⟨h,h'⟩
  · have := mul_lt_mul_of_pos_left hlt h
    omega
  rcases hx.eq_or_lt with rfl|hh₀
  · rcases hy.eq_or_lt with rfl|hh₀
    · omega
    have := mul_lt_mul_of_pos_left hh₀ h'
    omega
  have := mul_lt_mul_of_pos_left hh₀ h
  omega

theorem Irr.weighted (h : Irr s a u b P) (hp : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u, b j ≤ r)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hca : 0 < C ∨ 0 < A ∧ 0 < B)
    (hw : ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → x ≤ r → y ≤ p → IsCoprime x y →
      A*x+B*y+C*(x*y) ≤ A*s.card+B*u.card+C*P) :
    ((∀ i ∈ s, a i = u.card) ∧ (∀ j ∈ u, b j = s.card) ∧ IsCoprime (u.card:ℤ) (s.card:ℤ)) ∨
    p = 2 ∧ r = 2 ∧ (s.card:ℤ) = 1 ∧ (u.card:ℤ) = 1 ∧ P = 2 ∧ A = 0 ∧ B = 0 := by
  obtain ⟨he,_,hd⟩ := h.complete hp hr
  have hf := no_strict (by exact_mod_cast h.left.card_pos) (by exact_mod_cast h.swap.left.card_pos)
    he ha hb hc hca hw
  rcases he.eq_or_lt with hh|hh
  · left
    rcases h.equal hh.symm with h₁|h₂
    · obtain ⟨h₂,h₃⟩ := h.swap.squeeze hr hp (by rw [mul_comm];exact hh.symm) h₁ (fun g => hf g.flip)
      exact ⟨h₁,h₂,h₃.symm⟩
    obtain ⟨h₁,h₃⟩ := h.squeeze hp hr hh.symm h₂ hf
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (hd hh).resolve_left hf
  rw [h₁,h₂,h₃,h₄,h₅] at hw
  have hu := hw 1 2 le_rfl (by decide) (by decide) le_rfl ⟨1,0,by ring⟩
  have hv := hw 2 1 (by decide) le_rfl le_rfl (by decide) ⟨0,1,by ring⟩
  exact Or.inr ⟨h₁,h₂,h₃,h₄,h₅,by linarith,by linarith⟩
end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

theorem signed_irr (hs : s.Nonempty) (hz : (∑ i ∈ s, a i) = 0)
    (hmin : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, a i) = 0 → t = s) (hne : ∀ i ∈ s, a i ≠ 0) :
    let l := s.filter fun i => 0 < a i
    let h := s.filter fun i => a i < 0
    Irr l a h (fun i => -a i) (∑ i ∈ l, a i) := by
  intro l h
  have hl : l ⊆ s := filter_subset _ _
  have hh : h ⊆ s := filter_subset _ _
  have hp : ∀ i ∈ l, 0 < a i := fun _ hi => (mem_filter.mp hi).2
  have hn : ∀ i ∈ h, a i < 0 := fun _ hi => (mem_filter.mp hi).2
  have hs' : l ∪ h = s := by
    refine Subset.antisymm (union_subset hl hh) (fun i hi => ?_)
    rcases (hne i hi).lt_or_gt with ht|ht
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,ht⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,ht⟩)
  have dis : Disjoint l h := disjoint_left.mpr (fun _ hi hj => (hp _ hi).not_ge (hn _ hj).le)
  have hl' : l.Nonempty := by
    by_contra! he
    rw [he,empty_union] at hs'
    have := sum_neg (fun i hi => hn i (by rwa [hs'])) hs
    omega
  have he := sum_union dis (f := a)
  rw [hs',hz] at he
  refine ⟨sum_pos hp hl',hp,fun j hj => neg_pos.mpr (hn _ hj),rfl,by rw [sum_neg_distrib];omega,?_⟩
  intro X hx Y hy hxy
  rw [sum_neg_distrib] at hxy
  by_cases hne' : (X ∪ Y).Nonempty
  · right
    have ht := hmin _ (union_subset (hx.trans hl) (hy.trans hh)) hne' (by
      rw [sum_union (dis.mono hx hy)];omega)
    constructor
    · exact Subset.antisymm hx (fun i hi => (mem_union.mp (show i ∈ X ∪ Y by rw [ht];exact hl hi)).resolve_right
        (fun h₀ => disjoint_left.mp dis hi (hy h₀)))
    exact Subset.antisymm hy (fun i hi => (mem_union.mp (show i ∈ X ∪ Y by rw [ht];exact hh hi)).resolve_left
      (fun h₀ => disjoint_left.mp dis (hx h₀) hi))
  exact Or.inl (union_eq_empty.mp (not_nonempty_iff_eq_empty.mp hne'))
end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {H : Type} [AddCommGroup H] {D : ℕ}
variable {ι : Type} {s t u : Finset ι} {f a : ι → ℤ} {q : ι → H} {W : ℤ}

def LineAtom (s : Finset ι) (f : ι → H) : Prop :=
  s.Nonempty ∧ (∑ i ∈ s,f i) = 0 ∧
    ∀ t ⊆ s,t.Nonempty → (∑ i ∈ t,f i) = 0 → t=s

def LineCap (H : Type) [AddCommGroup H] (D : ℕ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (p : ι → H), s.Nonempty → (∑ i ∈ s,p i) = 0 →
    (∀ t ⊆ s,t.Nonempty → (∑ i ∈ t,p i) = 0 → t=s) → s.card ≤ D

def LineAttained (H : Type) [AddCommGroup H] (D : ℕ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (p : ι → H), LineAtom s p ∧ s.card=D

lemma line_split : (∑ i ∈ s,(f i,q i)) = 0 ↔ ∑ i ∈ s,f i = 0 ∧ ∑ i ∈ s,q i = 0 := by
  rw [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum]
  rfl

def Prim (s : Finset ι) (f : ι → ℤ) : Prop :=
  s.Nonempty ∧ ∑ i ∈ s,f i = 0 ∧ ∀ t ⊆ s, t.Nonempty → ∑ i ∈ t,f i = 0 → t=s

lemma primitive_exists (hn : t.Nonempty) (hz : ∑ i ∈ t,f i = 0) :
    ∃ u ⊆ t, Prim u f := by
  let T := t.powerset.filter fun v => v.Nonempty ∧ ∑ i ∈ v,f i = 0
  obtain ⟨u,hu,hmin⟩ := exists_min_image T card
    ⟨t,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hn,hz⟩⟩
  obtain ⟨hh,hn',hz'⟩ := mem_filter.mp hu
  have h₀ := mem_powerset.mp hh
  refine ⟨u,h₀,hn',hz',fun v hv hv' hv'' => eq_of_subset_of_card_le hv ?_⟩
  exact hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hv.trans h₀),hv',hv''⟩)


lemma line_partition (hs : ∑ i ∈ s,f i = 0) :
    ∃ R : Finset (Finset ι), R.biUnion id = s ∧ (R : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ u ∈ R, Prim u f := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨t,ht,hp⟩ := primitive_exists hn hs
      obtain ⟨R,hr,hd,hp'⟩ := ih _ (sdiff_ssubset ht hp.1)
        (by rw [sum_sdiff_eq_sub ht,hs,hp.2.1,sub_zero])
      refine ⟨insert t R,?_,?_,?_⟩
      · rw [biUnion_insert,hr,union_comm]
        exact sdiff_union_of_subset ht
      · rw [coe_insert]
        exact hd.insert (fun u hu _ => (disjoint_biUnion_right t R id).mp
          (by rw [hr];exact disjoint_sdiff) u hu)
      exact fun u hu => (mem_insert.mp hu).elim (fun h => h.symm ▸ hp) (hp' _)
    replace hn := not_nonempty_iff_eq_empty.mp hn
    subst s
    exact ⟨∅,by simp,by simp,by simp⟩

lemma partition_atom {R : Finset (Finset ι)} (hs : LineAtom s (fun i => (f i,q i)))
    (hr : R.biUnion id = s) (hd : (R : Set (Finset ι)).PairwiseDisjoint id)
    (hb : ∀ u ∈ R,u.Nonempty ∧ ∑ i ∈ u,f i = 0) :
    LineAtom R (fun u => ∑ i ∈ u,q i) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    exact hs.1.ne_empty (by simpa [h] using hr.symm)
  · change ∑ i ∈ R,∑ j ∈ id i,q j = 0
    rw [←sum_biUnion hd,hr]
    exact (line_split.mp hs.2.1).2
  intro T hT hn he
  have hd' : (T : Set (Finset ι)).PairwiseDisjoint id :=
    fun _ hi _ hj hne => hd (hT hi) (hT hj) hne
  have hsub : T.biUnion id ⊆ s := by
    rw [← hr]
    exact biUnion_subset.mpr (fun _ hi => subset_biUnion_of_mem id (hT hi))
  have hn' : (T.biUnion id).Nonempty := by
    obtain ⟨u,hu⟩ := hn
    exact (hb u (hT hu)).1.mono (subset_biUnion_of_mem id hu)
  have h₀ : T.biUnion id=s := hs.2.2 _ hsub hn' (line_split.mpr
    ⟨by rw [sum_biUnion hd'];exact sum_eq_zero (fun _ hu => (hb _ (hT hu)).2),
      by rw [sum_biUnion hd'];exact he⟩)
  refine Subset.antisymm hT ?_
  intro u hu
  obtain ⟨i,hi⟩ := (hb u hu).1
  have h₁ : i ∈ T.biUnion id := by
    rw [h₀,← hr]
    exact mem_biUnion.mpr ⟨u,hu,hi⟩
  obtain ⟨v,hv,hi'⟩ := mem_biUnion.mp h₁
  by_contra h
  exact disjoint_left.mp (hd hu (hT hv) (fun e => h (e.symm ▸ hv))) hi hi'

structure LineTop (s : Finset ι) (f : ι → ℤ) (q : ι → H) (a : ι → ℤ) (W : ℤ) (D : ℕ) : Prop where
  full : LineAtom s (fun i => (f i,q i))
  pos : 0 < W
  cap : ∀ t ⊆ s, Prim t f → ∑ i ∈ t,a i ≤ W
  top : ∑ i ∈ s,a i = D*W
  count : LineCap H D

lemma LineTop.small (L : LineTop s f q a W D) (ht : t ⊆ s) (hn : t.Nonempty)
    (hz : ∑ i ∈ t,f i = 0) : W ≤ ∑ i ∈ t,a i := by
  obtain ⟨R,hr,hd,hp⟩ := line_partition (s:=s \ t) (f:=f)
    (by rw [sum_sdiff_eq_sub ht,(line_split.mp L.full.2.1).1,hz,sub_zero])
  have hr' : (insert t R).biUnion id = s := by
    rw [biUnion_insert,hr,union_comm]
    exact sdiff_union_of_subset ht
  have hd' : (↑(insert t R) : Set (Finset ι)).PairwiseDisjoint id := by
    rw [coe_insert]
    exact hd.insert (fun u hu _ => (disjoint_biUnion_right t R id).mp
      (by rw [hr];exact disjoint_sdiff) u hu)
  have hb : ∀ u ∈ insert t R,u.Nonempty ∧ ∑ i ∈ u,f i = 0 := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨hn,hz⟩
    exact ⟨(hp u hu).1,(hp u hu).2.1⟩
  have he := partition_atom L.full hr' hd' hb
  have hle := L.count _ _ _ he.1 he.2.1 he.2.2
  have hnot : t ∉ R := by
    intro h
    obtain ⟨i,hi⟩ := hn
    have hh : i ∈ s \ t := by rw [←hr];exact mem_biUnion.mpr ⟨t,h,hi⟩
    exact (mem_sdiff.mp hh).2 hi
  rw [card_insert_of_notMem hnot] at hle
  have h₀ := mul_le_mul_of_nonneg_right (show (R.card:ℤ)+1 ≤ D by omega) L.pos.le
  have h₁ : ∑ u ∈ R,∑ i ∈ u,a i ≤ ∑ _u ∈ R,W := by
    refine sum_le_sum (fun u hu => L.cap u ?_ (hp u hu))
    have hh : u ⊆ s \ t := by rw [←hr];exact subset_biUnion_of_mem id hu
    exact hh.trans sdiff_subset
  change ∑ u ∈ R,∑ i ∈ id u,a i ≤ _ at h₁
  rw [← sum_biUnion hd,hr,sum_sdiff_eq_sub ht,L.top,sum_const,nsmul_eq_mul] at h₁
  linarith only [h₀,h₁]

lemma LineTop.cut (L : LineTop s f q a W D) (ht : t ⊆ s) (hp : Prim t f) :
    ∑ i ∈ t,a i = W := le_antisymm (L.cap t ht hp) (L.small ht hp.1 hp.2.1)

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {H : Type} [AddCommGroup H] {D : ℕ}
variable {ι : Type} {s t u : Finset ι} {f a : ι → ℤ} {q : ι → H} {W : ℤ}

variable {p r A B C m n x y : ℤ}

def side (s : Finset ι) (f : ι → ℤ) := s.filter fun i => 0 < f i
def bend (s : Finset ι) (f : ι → ℤ) := s.filter fun i => f i < 0
def cash (f : ι → ℤ) (i : ι) := if 0 < f i then f i else 0

lemma side_neg (s : Finset ι) (f : ι → ℤ) : side s (-f) = bend s f := by
  simp only [side,bend,Pi.neg_apply,neg_pos]
lemma side_sub (s : Finset ι) (f : ι → ℤ) : side s f ⊆ s := filter_subset _ _
lemma side_mono (ht : t ⊆ s) (f : ι → ℤ) : side t f ⊆ side s f :=
  filter_subset_filter _ ht
lemma side_pos {i : ι} (hi : i ∈ side s f) : 0 < f i := (mem_filter.mp hi).2
lemma side_zero (s : Finset ι) (f : ι → ℤ) : Disjoint (side s f) (side s (-f)) := by
  rw [side_neg]
  exact disjoint_left.mpr (fun i hi hj => (side_pos hi).not_ge (mem_filter.mp hj).2.le)

lemma side_pair (hne : ∀ i ∈ s, f i ≠ 0) : side s f ∪ side s (-f) = s := by
  refine Subset.antisymm (union_subset (side_sub _ _) (side_sub _ _)) ?_
  intro i hi
  rcases (hne i hi).lt_or_gt with h|h
  · exact mem_union_right _ (mem_filter.mpr ⟨hi,neg_pos.mpr h⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)

lemma cash_side (s : Finset ι) (f : ι → ℤ) : ∑ i ∈ s,cash f i = ∑ i ∈ side s f,f i :=
  (sum_filter _ _).symm

lemma cash_diff (s : Finset ι) (f : ι → ℤ) :
    ∑ i ∈ s,cash f i - ∑ i ∈ s,cash (-f) i = ∑ i ∈ s,f i := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  simp only [cash,Pi.neg_apply]
  split_ifs <;> omega

lemma cash_eq (hz : ∑ i ∈ s,f i = 0) : ∑ i ∈ s,cash f i = ∑ i ∈ s,cash (-f) i :=
  sub_eq_zero.mp ((cash_diff s f).trans hz)

lemma join_balance (ht : t ⊆ side s f) (hu : u ⊆ side s (-f))
    (ha : ∑ i ∈ t,f i = W) (hb : ∑ i ∈ u,(-f) i = W) : ∑ i ∈ t ∪ u,f i = 0 := by
  rw [sum_union ((side_zero _ _).mono ht hu),ha]
  simp only [Pi.neg_apply,sum_neg_distrib] at hb
  omega

lemma const_side (ha : ∀ i ∈ s, f i = n) (ht : t ⊆ s) :
    ∑ i ∈ t,f i = (t.card:ℤ)*n := by
  rw [sum_congr rfl (fun i hi => ha i (ht hi)),sum_const,nsmul_eq_mul]

def earning (A B C m n : ℤ) := A*m+B*n+C*(m*n)
def fees (A B C : ℤ) (f : ι → ℤ) (i : ι) := if 0 < f i then A+C*f i else B

structure Rates (A B C : ℤ) : Prop where
  ha : 0 ≤ A
  hb : 0 ≤ B
  hc : 0 ≤ C
  strict : 0 < C ∨ 0 < A ∧ 0 < B

structure Budget (s : Finset ι) (f : ι → ℤ) (p r A B C W : ℤ) extends Rates A B C where
  pos : 0 < W
  cap : ∀ m n : ℤ, 1 ≤ m → 1 ≤ n → m ≤ r → n ≤ p → IsCoprime m n → earning A B C m n ≤ W
  nonz : ∀ i ∈ s, f i ≠ 0
  bounds : ∀ i ∈ s,-r ≤ f i ∧ f i ≤ p
  good : earning A B C 1 p ≠ W

structure Winner (t : Finset ι) (f : ι → ℤ) (A B C W m n : ℤ) : Prop where
  mp : 0 < m
  np : 0 < n
  cop : IsCoprime m n
  up : ∀ i ∈ side t f, f i=n
  dn : ∀ i ∈ side t (-f),(-f) i=m
  fu : ((side t f).card:ℤ)=m
  fd : ((side t (-f)).card:ℤ)=n
  tie : earning A B C m n = W

lemma Rates.mono (R : Rates A B C) (hm : 0 < m) (hn : 0 < n)
    (hx : m ≤ x) (hy : n ≤ y) :
    earning A B C m n ≤ earning A B C x y := by
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx R.ha)
    (mul_le_mul_of_nonneg_left hy R.hb))
      (mul_le_mul_of_nonneg_left (mul_le_mul hx hy hn.le (hm.le.trans hx)) R.hc)

lemma Rates.first (R : Rates A B C) (hn : 0 < n) (hx : m < x) :
    earning A B C m n < earning A B C x n := by
  have hp : 0 < A+C*n := by
    rcases R.strict with h|h
    · exact add_pos_of_nonneg_of_pos R.ha (mul_pos h hn)
    exact add_pos_of_pos_of_nonneg h.1 (mul_nonneg R.hc hn.le)
  unfold earning
  linarith only [mul_lt_mul_of_pos_right hx hp]

lemma Rates.second (R : Rates A B C) (hm : 0 < m) (hy : n < y) :
    earning A B C m n < earning A B C m y := by
  have hp : 0 < B+C*m := by
    rcases R.strict with h|h
    · exact add_pos_of_nonneg_of_pos R.hb (mul_pos h hm)
    exact add_pos_of_pos_of_nonneg h.2 (mul_nonneg R.hc hm.le)
  unfold earning
  linarith only [mul_lt_mul_of_pos_right hy hp]

lemma fees_total (hne : ∀ i ∈ s,f i ≠ 0) :
    ∑ i ∈ s,fees A B C f i = A*(side s f).card + B*(side s (-f)).card + C*∑ i ∈ side s f,f i := by
  have h₁ : ∑ i ∈ side s f,fees A B C f i = ∑ i ∈ side s f,(A+C*f i) :=
    sum_congr rfl (fun i hi => by simp [fees,side_pos hi])
  have h₂ : ∑ i ∈ side s (-f),fees A B C f i = ∑ _i ∈ side s (-f),B := by
    refine sum_congr rfl (fun i hi => ?_)
    have := side_pos hi
    rw [Pi.neg_apply] at this
    simp [fees,show ¬ 0 < f i by omega]
  have hh := sum_union (f:=fees A B C f) (side_zero s f)
  rw [side_pair hne,h₁,h₂,sum_add_distrib,←mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  rw [hh]
  ring

lemma fees_pair (ht : t ⊆ side s f) (hu : u ⊆ side s (-f)) (ha : ∀ i ∈ t,f i=n)
    (hc : (t.card:ℤ)=m) (hd : (u.card:ℤ)=n) :
    ∑ i ∈ t ∪ u,fees A B C f i = earning A B C m n := by
  have h₁ : ∑ i ∈ t,fees A B C f i = (t.card:ℤ)*(A+C*n) := by
    rw [sum_congr rfl (g:=fun _ => A+C*n) (fun i hi => by simp [fees,ha i hi,show 0<n by
      rw [←ha i hi];exact side_pos (ht hi)]),sum_const,nsmul_eq_mul]
  have h₂ : ∑ i ∈ u,fees A B C f i = (u.card:ℤ)*B := by
    rw [sum_congr rfl (g:=fun _ => B) (fun i hi => by
      have := side_pos (hu hi)
      rw [Pi.neg_apply] at this
      simp [fees,show ¬ 0 < f i by omega]),sum_const,nsmul_eq_mul]
  rw [sum_union ((side_zero _ _).mono ht hu),h₁,h₂,hc,hd,earning]
  ring

lemma Winner.obstruct (T : LineTop s f q (fees A B C f) W D)
    (R : Rates A B C) (ht : t ⊆ s) (hu : u ⊆ s)
    (L : Winner t f A B C W m n) (G : Winner u f A B C W x y) : m ≤ x := by
  by_contra! hlt
  have hlt' : n < y := by
    by_contra! hh
    have hh₁ := R.mono G.mp G.np le_rfl hh
    rw [G.tie] at hh₁
    have hh₂ := R.first L.np hlt
    rw [L.tie] at hh₂
    exact hh₂.not_ge hh₁
  have hm := L.fu
  have hn := G.fd
  have hx := G.mp
  have hy := L.np
  obtain ⟨P,hP,hP'⟩ := exists_subset_card_eq (show x.toNat ≤ (side t f).card by omega)
  obtain ⟨Q,hQ,hQ'⟩ := exists_subset_card_eq (show n.toNat ≤ (side u (-f)).card by omega)
  have hP₀ : (P.card:ℤ) = x := by omega
  have hQ₀ : (Q.card:ℤ) = n := by omega
  have hP₁ := hP.trans (side_mono ht _)
  have hQ₁ := hQ.trans (side_mono hu _)
  have hz := join_balance (W:=x*n) hP₁ hQ₁ (by rw [const_side L.up hP,hP₀])
    (by rw [const_side G.dn hQ,hQ₀,mul_comm])
  have hsub := union_subset (hP₁.trans (side_sub _ _)) (hQ₁.trans (side_sub _ _))
  have he := T.small hsub ((card_pos.mp (show 0 < P.card by omega)).mono subset_union_left) hz
  rw [fees_pair hP₁ hQ₁ (fun i hi => L.up _ (hP hi)) hP₀ hQ₀] at he
  have hh := R.first L.np hlt
  rw [L.tie] at hh
  exact hh.not_ge he

lemma Winner.same (T : LineTop s f q (fees A B C f) W D)
    (R : Rates A B C) (ht : t ⊆ s) (hu : u ⊆ s)
    (L : Winner t f A B C W m n) (G : Winner u f A B C W x y) : m=x ∧ n=y := by
  have h := le_antisymm (L.obstruct T R ht hu G) (G.obstruct T R hu ht L)
  subst x
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy n y with hl|hl|hl
  · exact absurd (R.second L.mp hl) (by rw [L.tie,G.tie];exact lt_irrefl _)
  · exact hl
  exact absurd (R.second L.mp hl) (by rw [L.tie,G.tie];exact lt_irrefl _)

lemma Budget.evaluate (H : Budget s f p r A B C W) (ht : t ⊆ s) (hp : Prim t f) :
    (∑ i ∈ t,fees A B C f i) ≤ W ∧
      ((∑ i ∈ t,fees A B C f i) = W → ∃ m n, Winner t f A B C W m n) := by
  have hne : ∀ i ∈ t, f i ≠ 0 := fun i hi => H.nonz i (ht hi)
  have hz : Irr (side t f) f (side t (-f)) (-f) (∑ i ∈ side t f,f i) := by
    rw [side_neg]
    exact signed_irr hp.1 hp.2.1 hp.2.2 hne
  have h₁ : ∀ i ∈ side t f,f i ≤ p := fun i hi => (H.bounds i (ht (side_sub _ _ hi))).2
  have h₂ : ∀ i ∈ side t (-f),(-f) i ≤ r := by
    intro i hi
    have := (H.bounds i (ht (side_sub _ _ hi))).1
    rw [Pi.neg_apply]
    omega
  have hm : 0 < ((side t f).card:ℤ) := by exact_mod_cast hz.left.card_pos
  have hn : 0 < ((side t (-f)).card:ℤ) := by exact_mod_cast hz.swap.left.card_pos
  rw [fees_total hne]
  constructor
  · obtain ⟨_,⟨x,y,hx,hx',hy,hy',hc,hp'⟩,_⟩ := hz.complete h₁ h₂
    refine le_trans ?_ (H.cap y x (by omega) (by omega) hy' hx' hc.symm)
    rw [mul_comm] at hp'
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy H.ha)
      (mul_le_mul_of_nonneg_left hx H.hb)) (mul_le_mul_of_nonneg_left (by omega) H.hc)
  intro he
  have hh := hz.weighted h₁ h₂ H.ha H.hb H.hc H.strict
    (fun i j hi hj hi' hj' hc => (H.cap i j hi hj hi' hj' hc).trans he.symm.le)
  rcases hh with ⟨ha,hb,hc⟩|⟨hp',_,_,_,hp₀,ha,hb⟩
  · rw [const_side ha (Subset.refl _)] at he
    exact ⟨_,_,hm,hn,hc.symm,ha,hb,rfl,rfl,he⟩
  exfalso
  apply H.good
  rw [←he,earning,hp',ha,hb,hp₀]
  ring

lemma through {i : ι} (hi : i ∈ s) (hz : ∑ i ∈ s,f i = 0) : ∃ t ⊆ s, Prim t f ∧ i ∈ t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨u,hu,hp⟩ := primitive_exists ⟨i,hi⟩ hz
    by_cases he : i ∈ u
    · exact ⟨u,hu,hp,he⟩
    obtain ⟨t,ht,h₁,h₂⟩ := ih _ (sdiff_ssubset hu hp.1) (mem_sdiff.mpr ⟨hi,he⟩)
      (by rw [sum_sdiff_eq_sub hu,hz,hp.2.1,sub_zero])
    exact ⟨t,ht.trans sdiff_subset,h₁,h₂⟩

lemma Budget.flat (hD : LineCap H D) (H : Budget s f p r A B C W) (hc : LineAtom s (fun i => (f i,q i)))
    (he : ∑ i ∈ s,fees A B C f i = (D:ℤ)*W) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ IsCoprime m n ∧ (∀ i ∈ side s f, f i=n) ∧
      (∀ i ∈ side s (-f), (-f) i=m) ∧ earning A B C m n = W := by
  have top : LineTop s f q (fees A B C f) W D :=
    ⟨hc,H.pos,fun _ ht hp => (H.evaluate ht hp).1,he,hD⟩
  have aux : ∀ t ⊆ s, Prim t f → ∃ m n,Winner t f A B C W m n :=
    fun _ ht hp => (H.evaluate ht hp).2 (top.cut ht hp)
  obtain ⟨t,ht,hp⟩ := primitive_exists hc.1 (line_split.mp hc.2.1).1
  obtain ⟨m,n,L⟩ := aux _ ht hp
  have hh : ∀ u ⊆ s, Prim u f → Winner u f A B C W m n := by
    intro u hu hprim
    obtain ⟨x,y,G⟩ := aux _ hu hprim
    obtain ⟨rfl,rfl⟩ := L.same top H.toRates ht hu G
    exact G
  refine ⟨m,n,L.mp,L.np,L.cop,?_,?_,L.tie⟩
  · intro i hi
    obtain ⟨u,hu,hprim,h₀⟩ := through (side_sub _ _ hi) (line_split.mp hc.2.1).1
    exact (hh _ hu hprim).up i (mem_filter.mpr ⟨h₀,side_pos hi⟩)
  intro i hi
  obtain ⟨u,hu,hprim,h₀⟩ := through (side_sub _ _ hi) (line_split.mp hc.2.1).1
  exact (hh _ hu hprim).dn i (mem_filter.mpr ⟨h₀,side_pos hi⟩)

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {H : Type} [AddCommGroup H] {D : ℕ}
variable {ι : Type} {s t u : Finset ι} {f a : ι → ℤ} {q : ι → H} {W : ℤ}

variable {p r A B C m n x y : ℤ}

theorem flat_endpoint (_hD : 0 < D) (cap : LineCap H D) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hca : 0 < C ∨ 0 < A ∧ 0 < B) (hw : 0 < W)
    (hbound : ∀ m n : ℤ, 1 ≤ m → 1 ≤ n → m ≤ r → n ≤ p → IsCoprime m n →
      A*m+B*n+C*(m*n) ≤ W)
    (hs : s.Nonempty) (hsum : (∑ i ∈ s,(f i,q i)) = 0)
    (hmin : ∀ t ⊆ s,t.Nonempty → (∑ i ∈ t,(f i,q i)) = 0 → t=s)
    (hnz : ∀ i ∈ s,f i ≠ 0) (hf : ∀ i ∈ s,-r ≤ f i ∧ f i ≤ p)
    (hcost : (∑ i ∈ s,if 0 < f i then A+C*f i else B) = (D:ℤ)*W)
    (hnot1 : A*1+B*p+C*(1*p) ≠ W) (hnot2 : A*r+B*1+C*(r*1) ≠ W) :
    ∃ m n : ℤ, 1 < m ∧ 1 < n ∧ IsCoprime m n ∧
      (∀ i ∈ s.filter (fun i => 0 < f i), f i=n) ∧ (∀ i ∈ s.filter (fun i => f i < 0), -f i=m) ∧
      ((s.filter (fun i => 0 < f i)).card:ℤ) = D*m ∧ ((s.filter (fun i => f i < 0)).card:ℤ) = D*n := by
  have G : Budget s f p r A B C W := ⟨⟨ha,hb,hc,hca⟩,hw,hbound,hnz,hf,hnot1⟩
  have he : ∑ i ∈ s,fees A B C f i = (D:ℤ)*W := hcost
  obtain ⟨m,n,hm,hn,hcop,hu,hv,ht⟩ := G.flat (q:=q) cap ⟨hs,hsum,hmin⟩ he
  rw [fees_total hnz,const_side hu (Subset.refl _)] at he
  have h₀ := cash_eq (line_split.mp hsum).1
  rw [cash_side,cash_side,const_side hu (Subset.refl _),const_side hv (Subset.refl _)] at h₀
  unfold earning at ht
  have h₁ : ((side s f).card:ℤ) = D*m := by
    apply mul_right_cancel₀ hw.ne'
    linear_combination m*he + B*h₀ - (side s f).card*ht
  have h₂ : ((side s (-f)).card:ℤ) = D*n := by
    apply mul_right_cancel₀ hm.ne'
    linear_combination -h₀ + n*h₁
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (side s f).card by
    have : 0 < (D:ℤ)*m := by positivity
    omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (side s (-f)).card by
    have : 0 < (D:ℤ)*n := by positivity
    omega)
  have hnp : n ≤ p := by rw [←hu i hi];exact (hf i (side_sub _ _ hi)).2
  have hmr : m ≤ r := by
    rw [← hv j hj,Pi.neg_apply]
    have := (hf j (side_sub _ _ hj)).1
    omega
  have hm₁ : 1 < m := by
    by_contra! hh
    have hm' : m=1 := by omega
    subst m
    have hh₁ := G.mono (m:=1) (by decide) hn le_rfl hnp
    have hh₂ := hbound 1 p le_rfl hp hr le_rfl ⟨1,0,by ring⟩
    exact hnot1 (le_antisymm hh₂ (ht.symm.le.trans hh₁))
  have hn₁ : 1 < n := by
    by_contra! hh
    have hn' : n=1 := by omega
    subst n
    have hh₁ := G.mono hm (n:=1) (by decide) hmr le_rfl
    have hh₂ := hbound r 1 hr le_rfl le_rfl hp ⟨0,1,by ring⟩
    exact hnot2 (le_antisymm hh₂ (ht.symm.le.trans hh₁))
  rw [side_neg] at hv h₂
  exact ⟨m,n,hm₁,hn₁,hcop,hu,hv,h₁,h₂⟩

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {H : Type} [AddCommGroup H] {D : ℕ}
variable {ι : Type} {s t u : Finset ι} {f a : ι → ℤ} {q : ι → H} {W : ℤ}

variable {p r A B C m n x y : ℤ}

lemma edge_atom {T : Finset ℕ} (hq : LineAtom s q) (hy : y ≠ 0)
    (hxy : (s.card:ℤ)*x+(T.card:ℤ)*y=0) :
    LineAtom (s.disjSum T) (fun i => (Sum.elim (fun _ : ι => x) (fun _ : ℕ => y) i,
      Sum.elim q (fun _ : ℕ => 0) i)) := by
  obtain ⟨j,hj⟩ := hq.1
  refine ⟨⟨Sum.inl j,inl_mem_disjSum.mpr hj⟩,line_split.mpr ⟨?_,?_⟩,?_⟩
  · simpa only [sum_disjSum,Sum.elim_inl,Sum.elim_inr,sum_const,nsmul_eq_mul] using hxy
  · simp [sum_disjSum,hq.2.1]
  intro t ht hn he
  obtain ⟨hl,hr⟩ := subset_disjSum.mp ht
  obtain ⟨h₁,h₂⟩ := line_split.mp he
  rw [← toLeft_disjSum_toRight (u:=t),sum_disjSum] at h₁ h₂
  simp only [Sum.elim_inl,Sum.elim_inr,sum_const,nsmul_eq_mul] at h₁
  simp only [Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero] at h₂
  have hne : t.toLeft.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero,zero_mul,zero_add] at h₁
    have he' := (mul_eq_zero.mp h₁).resolve_right hy
    have : t.toRight = ∅ := card_eq_zero.mp (by exact_mod_cast he')
    exact hn.ne_empty (by rw [←toLeft_disjSum_toRight (u:=t),disjSum_eq_empty];exact ⟨h,this⟩)
  have hl' := hq.2.2 _ hl hne h₂
  rw [hl'] at h₁
  have hr' : ((t.toRight.card):ℤ) = T.card := mul_right_cancel₀ hy (by linarith)
  exact eq_disjSum_iff.mpr ⟨hl',eq_of_subset_of_card_le hr (by omega)⟩

theorem attained_endpoint (att : LineAttained H D)
    (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hor : A*1+B*p+C*(1*p) = W ∨ A*r+B*1+C*(r*1) = W) :
    ∃ (ι : Type) (s : Finset ι) (f : ι → ℤ) (q : ι → H),
      s.Nonempty ∧ (∑ k ∈ s,(f k,q k)) = 0 ∧
      (∀ t ⊆ s,t.Nonempty → (∑ k ∈ t,(f k,q k)) = 0 → t=s) ∧
      (∀ k ∈ s,f k ≠ 0) ∧ (∀ k ∈ s,-r ≤ f k ∧ f k ≤ p) ∧
      (∑ k ∈ s,if 0 < f k then A+C*f k else B) = (D:ℤ)*W := by
  obtain ⟨ι,s,q,hq,hc⟩ := att
  rcases hor with he|he
  · let T := range (D*p.toNat)
    have hT : (T.card:ℤ) = D*p := by
      dsimp [T]
      rw [card_range,Nat.cast_mul,Int.toNat_of_nonneg (by omega)]
    have h := edge_atom (T:=T) (x:=p) (y:=-1) hq (by decide) (by rw [hT,hc];ring)
    refine ⟨ι ⊕ ℕ,s.disjSum T,Sum.elim (fun _ => p) (fun _ => -1),
      Sum.elim q (fun _ => 0),h.1,h.2.1,h.2.2,?_,?_,?_⟩
    · intro k _
      cases k <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega
    · intro k _
      cases k <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega
    rw [sum_disjSum,←he]
    simp only [Sum.elim_inl,Sum.elim_inr,show 0 < p by omega,ite_true,
      show ¬ 0 < (-1:ℤ) by decide,ite_false,sum_const,nsmul_eq_mul,hc,hT]
    ring
  let T := range (D*r.toNat)
  have hT : (T.card:ℤ) = D*r := by
    dsimp [T]
    rw [card_range,Nat.cast_mul,Int.toNat_of_nonneg (by omega)]
  have h := edge_atom (T:=T) (x:=-r) (y:=1) hq (by decide) (by rw [hT,hc];ring)
  refine ⟨ι ⊕ ℕ,s.disjSum T,Sum.elim (fun _ => -r) (fun _ => 1),
    Sum.elim q (fun _ => 0),h.1,h.2.1,h.2.2,?_,?_,?_⟩
  · intro k _
    cases k <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega
  · intro k _
    cases k <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega
  rw [sum_disjSum,←he]
  simp only [Sum.elim_inl,Sum.elim_inr,show 0 < (1:ℤ) by decide,ite_true,
    show ¬ 0 < -r by omega,ite_false,sum_const,nsmul_eq_mul,hc,hT]
  ring

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {H R : Type} [AddCommGroup H] [CommRing R] {l K : ℕ}
variable {ι I : Type} {s : Finset ι} {t A : Finset I} {q : ι → H} {g : I → H}
variable {m : ℕ} {u : I → Finset ι} {F : H → R} {coeff : R →+ ZMod l}

def FirstOrder (F : H → R) (coeff : R →+ ZMod l) (K : ℕ) :=
  ∀ (I : Type) (s : Finset I) (v : I → H), s.card+1=K →
    ∃ L : H →+ ZMod l, ∀ x, L x = coeff (F x * ∏ i ∈ s,F (v i))

def FlatTop (F : H → R) (coeff : R →+ ZMod l) (K : ℕ) :=
  ∀ (I : Type) (s : Finset I) (v : I → H), s.card=K →
    (∀ t ⊆ s,t.Nonempty → (∑ i ∈ t,v i) ≠ 0) → coeff (∏ i ∈ s,F (v i)) = 1

def Bins (s : Finset ι) (t : Finset I) (m : ℕ) (u : I → Finset ι) :=
  (t : Set I).PairwiseDisjoint u ∧ ∀ i ∈ t,u i ⊆ s ∧ (u i).card=m

lemma one_replace (L : H →+ ZMod l) (w : H)
    (hm : 0 < m) (hs : m < s.card)
    (h : ∀ T ⊆ s,T.card=m → L ((∑ j ∈ T,q j)+w)=1)
    {i : ι} (hi : i ∈ s) : L (m • q i+w)=1 := by
  have he : ∀ j ∈ s,L (q j)=L (q i) := by
    intro j hj
    have hl : s.card-1 ≤ (s.erase i).card := pred_card_le_card_erase
    have hr : (s.erase i).card-1 ≤ ((s.erase i).erase j).card := pred_card_le_card_erase
    obtain ⟨T,hT,hT'⟩ := exists_subset_card_eq (show m-1 ≤ ((s.erase i).erase j).card by omega)
    have hni : i ∉ T := fun h => (mem_erase.mp (mem_erase.mp (hT h)).2).1 rfl
    have hnj : j ∉ T := fun h => (mem_erase.mp (hT h)).1 rfl
    have ht : T ⊆ s := (hT.trans (erase_subset _ _)).trans (erase_subset _ _)
    have h₀ := h _ (insert_subset hi ht) (by rw [card_insert_of_notMem hni];omega)
    have h₁ := h _ (insert_subset hj ht) (by rw [card_insert_of_notMem hnj];omega)
    rw [sum_insert hni,map_add,map_add] at h₀
    rw [sum_insert hnj,map_add,map_add] at h₁
    exact add_right_cancel (add_right_cancel (h₁.trans h₀.symm))
  obtain ⟨T,hT,hT'⟩ := exists_subset_card_eq hs.le
  have h₀ := h T hT hT'
  rw [map_add,map_sum,sum_congr rfl (fun j hj => he j (hT hj)),sum_const,hT'] at h₀
  rwa [map_add,map_nsmul]

structure MixedBins (s : Finset ι) (t A : Finset I) (m : ℕ) (u : I → Finset ι) : Prop where
  dis : (t : Set I).PairwiseDisjoint u
  sub : ∀ i ∈ t,u i ⊆ s
  size : ∀ i ∈ t,(u i).card=if i ∈ A then 1 else m

noncomputable def slot (A : Finset I) (u : I → Finset ι) (q : ι → H)
    (g : I → H) (m : ℕ) (i : I) :=
  (if i ∈ A then m else 1) • (∑ j ∈ u i,q j) + g i

lemma MixedBins.room (U : MixedBins s t A m u) (hm : 0 < m)
    (hc : t.card*m < s.card) {i : I} (hi : i ∈ t) :
    m < (s \ (t.erase i).biUnion u).card ∧ u i ⊆ s \ (t.erase i).biUnion u := by
  have hsub : (t.erase i).biUnion u ⊆ s := biUnion_subset.mpr
    (fun j hj => U.sub j (mem_erase.mp hj).2)
  have hd : (↑(t.erase i) : Set I).PairwiseDisjoint u :=
    fun _ hj _ hk hne => U.dis (mem_erase.mp hj).2 (mem_erase.mp hk).2 hne
  constructor
  · have hle : ∑ j ∈ t.erase i,(u j).card ≤ ∑ _j ∈ t.erase i,m := by
      refine sum_le_sum (fun j hj => ?_)
      rw [U.size j (mem_erase.mp hj).2]
      split <;> omega
    rw [← card_biUnion hd,sum_const,smul_eq_mul] at hle
    rw [card_sdiff_of_subset hsub]
    rw [← card_erase_add_one hi,add_mul,one_mul] at hc
    omega
  intro x hx
  refine mem_sdiff.mpr ⟨U.sub _ hi hx,fun h => ?_⟩
  obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (U.dis (mem_erase.mp hj).2 hi (mem_erase.mp hj).1) hx' hx

lemma MixedBins.patch {i : I} (U : MixedBins s t (insert i A) m u)
    (hi' : i ∉ A) {T : Finset ι} (hT : T ⊆ s \ (t.erase i).biUnion u) (hc : T.card=m) :
    MixedBins s t A m (fun j => if j=i then T else u j) := by
  have hs : T ⊆ s := hT.trans sdiff_subset
  have hd : ∀ j ∈ t,j ≠ i → Disjoint T (u j) := by
    intro j hj hn
    exact disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp (hT hx)).2
      (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hn,hj⟩,hx'⟩))
  constructor
  · intro j hj k hk hjk
    by_cases hji : j=i
    · subst j
      simpa [Function.onFun,hjk.symm] using hd k hk hjk.symm
    by_cases hki : k=i
    · subst k
      simpa [Function.onFun,hji] using (hd j hj hji).symm
    simpa [Function.onFun,hji,hki] using U.dis hj hk hjk
  · intro j hj
    split
    · exact hs
    exact U.sub j hj
  intro j hj
  by_cases hji : j=i
  · subst j
    simp [hi',hc]
  simp [hji,U.size j hj]

lemma MixedBins.push_one (linear : FirstOrder F coeff K) (hm : 0 < m) (hc : t.card*m < s.card)
    (hk : t.card=K) {i : I} (hi : i ∈ t) (hi' : i ∉ A) (U : MixedBins s t (insert i A) m u)
    (prior : ∀ r, MixedBins s t A m r → coeff (∏ j ∈ t,F (slot A r q g m j))=1) :
    coeff (∏ j ∈ t,F (slot (insert i A) u q g m j))=1 := by
  obtain ⟨hs,hsub⟩ := U.room hm hc hi
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (u i).card=1 by rw [U.size i hi];simp)
  have hxi := hsub (show x ∈ u i by rw [hx];simp)
  obtain ⟨L,hL⟩ := linear _ (t.erase i) (slot (insert i A) u q g m) ((card_erase_add_one hi).trans hk)
  rw [←mul_prod_erase t (fun j => F (slot (insert i A) u q g m j)) hi,←hL]
  have hslot : slot (insert i A) u q g m i = m • q x+g i := by simp [slot,hx]
  rw [hslot]
  refine one_replace L (g i) hm hs ?_ hxi
  intro T hT hT'
  let r := fun j => if j=i then T else u j
  have pre := prior r (U.patch hi' hT hT')
  have heq : ∏ j ∈ t.erase i,F (slot (insert i A) u q g m j) =
      ∏ j ∈ t.erase i,F (slot A r q g m j) := by
    refine prod_congr rfl ?_
    intro j hj
    simp [slot,r,(mem_erase.mp hj).1]
  rw [hL,heq]
  have hr : slot A r q g m i = (∑ j ∈ T,q j)+g i := by simp [slot,r,hi']
  rw [←hr,mul_prod_erase _ (fun j => F (slot A r q g m j)) hi]
  exact pre

end ZeroMass

noncomputable section
namespace Labels
open Finset
open scoped Classical
variable {J : Type} [Fintype J] {l : ℕ} [Fact l.Prime] {e : J → ℕ}

abbrev Tag (l : ℕ) (e : J → ℕ) := (i : J) → ZMod (l ^ e i)
abbrev Alg (l : ℕ) (e : J → ℕ) := AddMonoidAlgebra (ZMod l) (Tag l e)
def K (l : ℕ) (e : J → ℕ) := ∑ i, (l ^ e i - 1)

def F (x : Tag l e) : Alg l e := 1 - AddMonoidAlgebra.single x 1

def atZero : Alg l e →+ ZMod l where
  toFun a := a.coeff 0
  map_zero' := by simp
  map_add' a b := by simp

lemma van {I : Type} (s : Finset I) (v : I → Tag l e) (hs : K l e < s.card) :
    ∏ i ∈ s, F (v i) = 0 := by
  unfold F
  simp_rw [← neg_sub (AddMonoidAlgebra.single _ _) 1, prod_neg]
  rw [GoldbachOlsonCoordinateProof.prod_single_sub_one_eq_zero s v hs, mul_zero]

lemma expansion {I : Type} (s : Finset I) (v : I → Tag l e) (x : Tag l e) :
    AddMonoidAlgebra.coeff (∏ i ∈ s, F (v i)) x =
      ∑ t ∈ s.powerset, if ∑ i ∈ t, v i = x then (-1 : ZMod l)^t.card else 0 := by
  have hx : ∀ i, F (v i) = AddMonoidAlgebra.single (v i) (-1) +
        AddMonoidAlgebra.single 0 1 := by
    intro i
    rw [F, AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.one_def]
    abel
  simp_rw [hx, prod_add, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, sum_const_zero,
    Finset.sum_apply', Finsupp.single_apply, add_zero, prod_const, one_pow, mul_one]

lemma flat (I : Type) (s : Finset I) (v : I → Tag l e)
    (h : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, v i) ≠ 0) :
    atZero (∏ i ∈ s, F (v i)) = 1 := by
  change AddMonoidAlgebra.coeff _ 0 = _
  rw [expansion, sum_eq_single (∅ : Finset I)]
  · simp
  · intro t ht hne
    exact ite_eq_right (h t (mem_powerset.mp ht) (nonempty_iff_ne_empty.mpr hne))
  · simp

lemma cap : QuotaMoves.Cap (Tag l e) (K l e + 1) := by
  intro I s v hs
  obtain ⟨i,hi⟩ := hs.nonempty
  have hh := flat I (s.erase i) v (by
    intro t ht hn hz
    have he := hs.least t (ht.trans (erase_subset _ _)) hn hz
    subst t
    exact notMem_erase _ _ (ht hi))
  by_contra! h
  rw [van _ _ (by rw [card_erase_of_mem hi]; omega),map_zero] at hh
  exact zero_ne_one hh

lemma push {I : Type} (s : Finset I) (v : I → Tag l e) (y : Tag l e) :
    ∃ (T : Finset (Option I)) (w : Option I → Tag l e), T.card = s.card + 1 ∧
      ∏ i ∈ T, F (w i) = F y * ∏ i ∈ s, F (v i) :=
  ⟨insertNone s,fun i => i.elim y v,card_insertNone _,prod_insertNone _ _⟩

lemma nil {I : Type} (s : Finset I) (v : I → Tag l e) (y : Tag l e)
    (hs : K l e ≤ s.card) : F y * ∏ i ∈ s, F (v i) = 0 := by
  obtain ⟨T,w,ht,hw⟩ := push s v y
  rw [← hw, van _ _ (by omega)]

lemma linear (I : Type) (s : Finset I) (v : I → Tag l e) (hs : s.card + 1 = K l e) :
    ∃ L : Tag l e →+ ZMod l, ∀ x, L x = atZero (F x * ∏ i ∈ s, F (v i)) := by
  let a := ∏ i ∈ s, F (v i)
  have h0 : F (0 : Tag l e) = 0 := by rw [F, ← AddMonoidAlgebra.one_def,sub_self]
  refine ⟨{ toFun := fun x => atZero (F x * a)
            map_zero' := by rw [h0,zero_mul,map_zero]
            map_add' := ?_ }, fun _ => rfl⟩
  intro x y
  have he : F (x+y) = F x + F y - F x * F y := by
    simp only [F,sub_mul,mul_sub,one_mul,mul_one,AddMonoidAlgebra.single_mul_single]
    abel
  obtain ⟨T,w,ht,hw⟩ := push s v y
  have hz : F x * (F y * a) = 0 := by
    dsimp only [a]
    rw [← hw, nil _ _ _ (by omega)]
  rw [he,sub_mul,mul_assoc,hz,sub_zero,add_mul,map_add]

lemma covers {I : Type} (s : Finset I) (v : I → Tag l e) (hs : s.card = K l e)
    (h : atZero (∏ i ∈ s, F (v i)) = 1) (x : Tag l e) :
    ∃ t ⊆ s, ∑ i ∈ t, v i = x := by
  have hv := nil s v (-x) hs.ge
  rw [F,sub_mul,one_mul,sub_eq_zero] at hv
  have hc := AddMonoidAlgebra.coeff_single_mul_add (∏ i ∈ s, F (v i)) 1 (-x) x
  rw [← hv, neg_add_cancel, one_mul] at hc
  change AddMonoidAlgebra.coeff _ 0 = _ at h
  rw [h,expansion] at hc
  by_contra! hne
  rw [sum_eq_zero (fun t ht => ite_eq_right (hne t (mem_powerset.mp ht)))] at hc
  exact one_ne_zero hc

end Labels
end

noncomputable section
namespace Labels
open Finset
open scoped Classical
variable {J : Type} [Fintype J] {l : ℕ} [Fact l.Prime] {e : J → ℕ}

omit [Fintype J] in
lemma repeatable {I : Type} (s : Finset I) (v : I → Tag l e) (y : Tag l e) (h : ℕ) :
    ∃ (A : Type) (T : Finset A) (w : A → Tag l e), T.card = s.card + h ∧
      ∏ i ∈ T, F (w i) = F y ^ h * ∏ i ∈ s, F (v i) := by
  induction h with
  | zero => exact ⟨I,s,v,rfl,by simp⟩
  | succ h ih =>
    obtain ⟨A,T,w,ht,hw⟩ := ih
    refine ⟨Option A,insertNone T,fun i => i.elim y w,by rw [card_insertNone,ht]; omega,?_⟩
    rw [prod_insertNone,pow_succ',mul_assoc,← hw]
    rfl

lemma collapse (I : Type) (s : Finset I) (v : I → Tag l e)
    (hs : 2*K l e ≤ s.card)
    (all : ∀ t ⊆ s, t.card = K l e → atZero (∏ i ∈ t, F (v i)) = 1)
    (o : I) (ho : o ∈ s) :
    atZero (F (v o) ^ K l e) = 1 := by
  suffices hh : ∀ h : ℕ, ∀ r ⊆ s, r.card + h = K l e →
      atZero (F (v o) ^ h * ∏ i ∈ r, F (v i)) = 1 by
    simpa using hh (K l e) ∅ (empty_subset _) (by simp)
  intro h
  induction h with
  | zero =>
    intro r hr hk
    simpa using all r hr hk
  | succ h ih =>
    intro r hr hk
    obtain ⟨u,hu,ku⟩ := exists_subset_card_eq (s := s \ r) (n := K l e)
      (by rw [card_sdiff_of_subset hr]; omega)
    have us : u ⊆ s := hu.trans sdiff_subset
    obtain ⟨b,hb,kb⟩ := exists_subset_card_eq (s := (s \ u).erase o) (n := K l e - 1)
      (by have h₁ := pred_card_le_card_erase (s := s \ u) (a := o)
          rw [card_sdiff_of_subset us] at h₁
          omega)
    have bs : b ⊆ s := (hb.trans (erase_subset _ _)).trans sdiff_subset
    obtain ⟨A,T,w,ht,hw⟩ := repeatable r v (v o) h
    obtain ⟨L,hL⟩ := linear A T w (by omega)
    obtain ⟨M,hM⟩ := linear I b v (by omega)
    have key : ∀ i ∈ s, i ∉ b → M (v i) = 1 := by
      intro i hi hn
      have := all (insert i b) (insert_subset hi bs) (by rw [card_insert_of_notMem hn]; omega)
      rw [hM,← prod_insert (f := fun i => F (v i)) hn]
      exact this
    have eq : ∀ i ∈ u, L (v i) = M (v i) := by
      intro i hi
      have hi' := mem_sdiff.mp (hu hi)
      have hnb : i ∉ b := fun hn => (mem_sdiff.mp (mem_erase.mp (hb hn)).2).2 hi
      rw [key i hi'.1 hnb,hL,hw,mul_left_comm,← prod_insert (f := fun i => F (v i)) hi'.2]
      apply ih _ (insert_subset hi'.1 hr)
      rw [card_insert_of_notMem hi'.2]; omega
    obtain ⟨t,htu,hv⟩ := covers u v ku (all u us ku) (v o)
    have hl : L (v o) = M (v o) := by
      rw [← hv,map_sum,map_sum]
      exact sum_congr rfl fun i hi => eq i (htu hi)
    rw [pow_succ',mul_assoc,← hw,← hL,hl]
    exact key o ho (fun hbo => notMem_erase _ _ (hb hbo))

end Labels
end

noncomputable section
namespace Labels
open Finset
open scoped Classical
variable {J : Type} [Fintype J] {l : ℕ} [Fact l.Prime] {e : J → ℕ}

local instance labelsCharP : CharP (Alg l e) l :=
  charP_of_injective_algebraMap (algebraMap (ZMod l) _).injective l

lemma repeated_zero (i j : J) (hi : 0 < e i) (hj : 0 < e j) (hne : i ≠ j)
    (z : Tag l e) : F z ^ K l e = 0 := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ e ⟨i,mem_univ _⟩
  obtain ⟨b,hb,hba⟩ : ∃ b, 0 < e b ∧ b ≠ a := by
    by_cases h : i = a
    · exact ⟨j,hj,h ▸ hne.symm⟩
    exact ⟨i,hi,h⟩
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  have hk : l ^ e a ≤ K l e := by
    have hb' : 1 < l ^ e b := one_lt_pow₀ hl hb.ne'
    have h : ∑ k ∈ ({b,a} : Finset J), (l ^ e k - 1) ≤ K l e :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_pair hba] at h
    omega
  have hx : l ^ e a • z = 0 := by
    funext k
    rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr
      (pow_dvd_pow l (ha k (mem_univ k))),zero_mul]
  have hnil : F z ^ (l ^ e a) = 0 := by
    rw [F,sub_pow_char_pow, AddMonoidAlgebra.single_pow, one_pow, one_pow, hx,
      ← AddMonoidAlgebra.one_def,sub_self]
  exact pow_eq_zero_of_le hk hnil

end Labels
end

noncomputable section
namespace Labels
open Finset
open scoped Classical
variable {J : Type} [Fintype J] {l : ℕ} [Fact l.Prime] {e : J → ℕ}


lemma hit_from_free {G : Type} [AddCommGroup G] {I : Type} (A : Finset I) (f : I → G)
    (h : ∀ U ⊆ A, U.Nonempty → (∑ i ∈ U, f i) ≠ 0) :
    QuotaMoves.Attained G (A.card+1) := by
  let q : Option I → G := fun i => i.elim (-(∑ i ∈ A, f i)) f
  have hz : ∑ i ∈ insertNone A, q i = 0 := by rw [sum_insertNone]; simp [q]
  have kill : ∀ X ⊆ insertNone A, none ∉ X → (∑ i ∈ X, q i) = 0 → X = ∅ := by
    intro X hx hn he
    have h₀ : (eraseNone X).map Function.Embedding.some = X := by
      rw [map_some_eraseNone,erase_eq_of_notMem hn]
    have hs : eraseNone X ⊆ A :=
      fun _ hi => some_mem_insertNone.mp (hx (mem_eraseNone.mp hi))
    rw [← h₀,sum_map] at he
    have he' : eraseNone X = ∅ := by
      by_contra! hne
      exact h _ hs hne he
    rw [he',map_empty] at h₀
    exact h₀.symm
  refine ⟨_,insertNone A,q,⟨insertNone_nonempty,hz,?_⟩,card_insertNone _⟩
  intro X hx hne he
  have hn : none ∈ X := by
    by_contra h₁
    exact hne.ne_empty (kill X hx h₁ he)
  have h₁ := kill (insertNone A \ X) sdiff_subset (by simp [hn])
    (by rw [sum_sdiff_eq_sub hx,hz,he,sub_self])
  exact Subset.antisymm hx (sdiff_eq_empty_iff_subset.mp h₁)

lemma hit : QuotaMoves.Attained (Tag l e) (K l e + 1) := by
  let A : Finset (Σ _ : J, ℕ) := univ.sigma fun i => range (l ^ e i - 1)
  let v : (Σ _ : J, ℕ) → Tag l e := fun a => Pi.single a.1 1
  have hA : A.card = K l e := by simp [A,card_sigma,K]
  rw [← hA]
  apply hit_from_free A v
  rintro U hU ⟨⟨k,m⟩,hk⟩ hz
  let f : (Σ _ : J, ℕ) → ℕ := fun a => if k = a.1 then 1 else 0
  have ht : (∑ a ∈ A, f a) = l ^ e k - 1 := by
    unfold A
    rw [sum_sigma, sum_eq_single k]
    · simp [f]
    · intro b _ hb
      simp [f,hb.symm]
    · simp
  have hpos : 0 < ∑ a ∈ U, f a :=
    lt_of_lt_of_le (b := f ⟨k,m⟩) (by simp [f]) (single_le_sum (by intros; omega) hk)
  have hlt : ∑ a ∈ U, f a < l ^ e k := by
    have h₁ : (∑ a ∈ U, f a) ≤ ∑ a ∈ A, f a := sum_le_sum_of_subset hU
    omega
  have hcast : ((∑ a ∈ U, f a : ℕ) : ZMod (l ^ e k)) = 0 := by
    have hx := congrFun hz k
    unfold Tag at v
    change (∑ i ∈ U, v i) k = 0 at hx
    simp only [Finset.sum_apply] at hx
    rw [Nat.cast_sum,← hx]
    refine sum_congr rfl ?_
    rintro ⟨j,n⟩ _
    by_cases h : k = j
    · subst j; simp [v,f]
    simp [v,f,h]
  exact (not_le.mpr hlt) (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).mp hcast))

end Labels
end

noncomputable section
namespace Labels
open Finset
open scoped Classical
variable {J : Type} [Fintype J] {l : ℕ} [Fact l.Prime] {e : J → ℕ}


lemma forbidden (i j : J) (hi : 0 < e i) (hj : 0 < e j) (hne : i ≠ j)
    (I : Type) (s : Finset I) (v : I → Tag l e) (hs : 2 * K l e ≤ s.card)
    (hall : ∀ t ⊆ s, t.card = K l e → atZero (∏ i ∈ t, F (v i)) = 1) :
    False := by
  have hp : 0 < K l e := by
    by_contra! hk
    have h := repeated_zero i j hi hj hne (0 : Tag l e)
    rw [Nat.eq_zero_of_le_zero hk,pow_zero] at h
    exact one_ne_zero h
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < s.card by omega)
  have hh := collapse I s v hs hall o ho
  rw [repeated_zero i j hi hj hne,map_zero] at hh
  exact zero_ne_one hh

end Labels
end

namespace ZeroMass
open Finset
open scoped Classical
variable {H R : Type} [AddCommGroup H] [CommRing R] {l K : ℕ}
variable {ι I : Type} {s : Finset ι} {t A : Finset I} {q : ι → H} {g : I → H}
variable {m : ℕ} {u : I → Finset ι} {F : H → R} {coeff : R →+ ZMod l}

lemma push_side (linear : FirstOrder F coeff K) (hm : 0 < m) (hc : t.card*m < s.card)
    (hk : t.card=K)
    (prior : ∀ r, Bins s t m r → coeff (∏ j ∈ t,F ((∑ x ∈ r j,q x)+g j))=1)
    (e : I ↪ ι) (he : Set.range e ⊆ s) :
    coeff (∏ j ∈ t,F (m • q (e j)+g j))=1 := by
  have aux : ∀ A ⊆ t, ∀ u, MixedBins s t A m u → coeff (∏ i ∈ t,F (slot A u q g m i))=1 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _ u U
      have h : Bins s t m u := ⟨U.dis,fun i hi => ⟨U.sub i hi,by rw [U.size i hi];simp⟩⟩
      simpa [slot] using prior u h
    | insert i A hi ih =>
      intro hsub u U
      obtain ⟨hi',hA⟩ := insert_subset_iff.mp hsub
      exact U.push_one linear hm hc hk hi' hi (ih hA)
  let r := fun i => ({e i}:Finset ι)
  have hr : MixedBins s t t m r := by
    refine ⟨?_,?_,?_⟩
    · intro i _ j _ hij
      exact disjoint_singleton.mpr (e.injective.ne hij)
    · exact fun i _ => singleton_subset_iff.mpr (he ⟨i,rfl⟩)
    intro i hi
    simp [r,hi]
  have hh := aux t (Subset.refl _) r hr
  rw [←hh]
  congr 1
  refine prod_congr rfl ?_
  intro i hi
  simp [slot,r,hi]

lemma push_both {w : Finset ι} {n : ℕ}
    (linear : FirstOrder F coeff K) (hm : 0 < m) (hn : 0 < n)
    (hc : t.card*m < s.card) (hd : t.card*n < w.card) (hk : t.card=K)
    (prior : ∀ r u,Bins s t m r → Bins w t n u →
      coeff (∏ j ∈ t,F ((∑ x ∈ r j,q x)+(∑ x ∈ u j,q x)))=1)
    (e : I ↪ ι) (he : Set.range e ⊆ s) (b : I ↪ ι) (hb : Set.range b ⊆ w) :
    coeff (∏ j ∈ t,F (m • q (e j)+n • q (b j)))=1 := by
  refine push_side (q:=q) (g:=fun j => n • q (b j)) linear hm hc hk ?_ e he
  intro r hr
  have hh := push_side (q:=q) (g:=fun j => ∑ x ∈ r j,q x) linear hn hd hk
    (fun u hu => by
      rw [←prior r u hr hu]
      exact congrArg coeff (prod_congr rfl (fun i _ => congrArg F (add_comm _ _)))) b hb
  rw [←hh]
  exact congrArg coeff (prod_congr rfl (fun i _ => congrArg F (add_comm _ _)))

end ZeroMass

namespace ZeroMass
open Finset
open scoped Classical
variable {H R : Type} [AddCommGroup H] [CommRing R] {l K : ℕ}
variable {ι I : Type} {s : Finset ι} {t A : Finset I} {q : ι → H} {g : I → H}
variable {m : ℕ} {u : I → Finset ι} {F : H → R} {coeff : R →+ ZMod l}

variable {f : ι → ℤ} {D n : ℕ}

lemma nonzero_bins {P N : Finset ι} {x y : ℤ} {v : I → Finset ι}
    (hmin : ∀ w ⊆ s,w.Nonempty → (∑ i ∈ w,(f i,q i)) = 0 → w=s)
    (hP : P ⊆ s) (hN : N ⊆ s) (hd : Disjoint P N)
    (hx : ∀ i ∈ P,f i=x) (hy : ∀ i ∈ N,f i=y)
    (hb : (m:ℤ)*x+(n:ℤ)*y=0) (hm : 0 < m) (hc : t.card*m < P.card)
    (hu : Bins P t m u) (hv : Bins N t n v) :
    ∀ r ⊆ t,r.Nonempty → ∑ j ∈ r,((∑ i ∈ u j,q i)+(∑ i ∈ v j,q i)) ≠ 0 := by
  intro r hr hn he
  have h₁ : (r : Set I).PairwiseDisjoint u := fun _ hi _ hj hi' => hu.1 (hr hi) (hr hj) hi'
  have h₂ : (r : Set I).PairwiseDisjoint v := fun _ hi _ hj hi' => hv.1 (hr hi) (hr hj) hi'
  have h₃ : r.biUnion u ⊆ P := biUnion_subset.mpr (fun i hi => (hu.2 _ (hr hi)).1)
  have h₄ : r.biUnion v ⊆ N := biUnion_subset.mpr (fun i hi => (hv.2 _ (hr hi)).1)
  have h₅ := hd.mono h₃ h₄
  have hcard : (r.biUnion u).card=r.card*m := by
    rw [card_biUnion h₁,sum_congr rfl (fun i hi => (hu.2 i (hr hi)).2),sum_const,smul_eq_mul]
  have hne : (r.biUnion u ∪ r.biUnion v).Nonempty := by
    have h₀ : (r.biUnion u).Nonempty := card_pos.mp (hcard.symm ▸ mul_pos hn.card_pos hm)
    exact h₀.mono subset_union_left
  have hb' : ∑ i ∈ r.biUnion u ∪ r.biUnion v,f i = 0 := by
    rw [sum_union h₅,sum_biUnion h₁,sum_biUnion h₂,←sum_add_distrib]
    refine sum_eq_zero ?_
    intro j hj
    rw [sum_congr rfl (fun i hi => hx i ((hu.2 j (hr hj)).1 hi)),
      sum_congr (s₁:=v j) rfl (fun i hi => hy i ((hv.2 j (hr hj)).1 hi)),sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,(hu.2 j (hr hj)).2,(hv.2 j (hr hj)).2,hb]
  have he' := hmin _ (union_subset (h₃.trans hP) (h₄.trans hN)) hne
    (line_split.mpr ⟨hb',by rw [sum_union h₅,sum_biUnion h₁,sum_biUnion h₂,←sum_add_distrib];exact he⟩)
  have hrev : P ⊆ r.biUnion u := by
    intro i hi
    have hh := hP hi
    rw [←he'] at hh
    exact (mem_union.mp hh).resolve_right (fun h => disjoint_left.mp hd hi (h₄ h))
  have hl := card_le_card hrev
  rw [hcard] at hl
  exact hc.not_ge (hl.trans (Nat.mul_le_mul_right m (card_le_card hr)))

theorem normalized_labels {m n : ℤ} (F : H → R) (coeff : R →+ ZMod l)
    (flat : FlatTop F coeff (D-1)) (linear : FirstOrder F coeff (D-1))
    (hD : 0 < D) (_hsum : (∑ i ∈ s,(f i,q i)) = 0)
    (hmin : ∀ w ⊆ s,w.Nonempty → (∑ i ∈ w,(f i,q i)) = 0 → w=s)
    (hm : 1 < m) (hn : 1 < n)
    (hup : ∀ i ∈ s.filter (fun i => 0 < f i), f i=n)
    (hdn : ∀ i ∈ s.filter (fun i => f i < 0), -f i=m)
    (hcardup : ((s.filter (fun i => 0 < f i)).card:ℤ) = D*m)
    (hcarddn : ((s.filter (fun i => f i < 0)).card:ℤ) = D*n) :
    ∃ (I : Type) (s : Finset I) (v : I → H), 2*(D-1) ≤ s.card ∧
      ∀ t ⊆ s,t.card=D-1 → coeff (∏ i ∈ t,F (v i)) = 1 := by
  let P := s.filter fun i => 0 < f i
  let N := s.filter fun i => f i < 0
  have hP : P ⊆ s := filter_subset _ _
  have hN : N ⊆ s := filter_subset _ _
  have hd : Disjoint P N := disjoint_left.mpr
    (fun i hi hj => (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le)
  have hp' : P.card = D*m.toNat := by
    apply Nat.cast_injective (R:=ℤ)
    rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega)]
    exact hcardup
  have hn' : N.card = D*n.toNat := by
    apply Nat.cast_injective (R:=ℤ)
    rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega)]
    exact hcarddn
  let I := Fin (2*(D-1))
  have hi : Fintype.card I = 2*(D-1) := Fintype.card_fin _
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card I ≤ P.card by rw [hp',hi,mul_comm 2];exact Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨b,hb⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card I ≤ N.card by rw [hn',hi,mul_comm 2];exact Nat.mul_le_mul (by omega) (by omega))
  refine ⟨I,univ,fun j => m.toNat • q (e j)+n.toNat • q (b j),by rw [card_univ,hi],?_⟩
  intro t _ ht
  have hc : t.card*m.toNat < P.card := by
    rw [ht,hp']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hd' : t.card*n.toNat < N.card := by
    rw [ht,hn']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  refine push_both (q:=q) linear (by omega) (by omega) hc hd' ht ?_ e he b hb
  intro u v hu hv
  have hy : ∀ i ∈ N,f i= -m := fun i hi => by have := hdn i hi;omega
  have he' : (m.toNat:ℤ)*n+(n.toNat:ℤ)*(-m)=0 := by
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    ring
  exact flat _ _ _ ht (nonzero_bins hmin hP hN hd hup hy he' (by omega) hc hu hv)

end ZeroMass

theorem Conjectures.Goldbach.PrimePowerLabelEndpoints : (by
  classical
  exact ∀ (J : Type) [Fintype J] (l : ℕ) [Fact l.Prime] (e : J → ℕ),
    let H := (i : J) → ZMod (l ^ e i)
    let D : ℕ := (∑ i, (l ^ e i - 1))+1
    (∀ h z : ℤ, 1 ≤ h → 0 ≤ z → ((∀ (ι : Type) (s : Finset ι) (p : ι → ℤ × H) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
                (max v.1 0 + 0) + max (g i) 0 ≤ h ∧
                (max (-v.1) 0 + 0) + max (-(g i)) 0 ≤ h) → (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z) ↔ (D:ℤ)*(h*h) ≤ z+1)) ∧
    (∀ i j, 0 < e i → 0 < e j → i ≠ j → ∀ p r A B C W : ℤ, 1 ≤ p → 1 ≤ r → 0 ≤ A → 0 ≤ B → 0 ≤ C →
    (0 < C ∨ 0 < A ∧ 0 < B) → 0 < W →
    let val := fun m n : ℤ => A*m+B*n+C*(m*n)
    (∀ m n : ℤ, 1 ≤ m → 1 ≤ n → m ≤ r → n ≤ p → IsCoprime m n → val m n ≤ W) →
    ((∃ (ι : Type) (s : Finset ι) (f : ι → ℤ) (q : ι → H),
      s.Nonempty ∧ (∑ k ∈ s, (f k,q k)) = 0 ∧
      (∀ t ⊆ s, t.Nonempty → (∑ k ∈ t, (f k,q k)) = 0 → t = s) ∧
      (∀ k ∈ s, f k ≠ 0) ∧ (∀ k ∈ s, -r ≤ f k ∧ f k ≤ p) ∧
      (∑ k ∈ s, if 0 < f k then A+C*f k else B) = (D:ℤ)*W) ↔ val 1 p = W ∨ val r 1 = W))) := by
  classical
  intro J _ l _ e
  let H := Labels.Tag l e
  let D := Labels.K l e + 1
  have hD : 0 < D := Nat.succ_pos _
  have cap : ZeroMass.LineCap H D := by
    intro I s v hs hz hm
    exact Labels.cap I s v ⟨hs,hz,hm⟩
  have hit : ZeroMass.LineAttained H D := by
    obtain ⟨I,s,v,hs,hc⟩ := Labels.hit (e := e) (l := l)
    exact ⟨I,s,v,⟨hs.nonempty,hs.zero,hs.least⟩,hc⟩
  have flat : ZeroMass.FlatTop (Labels.F (e := e) (l := l)) Labels.atZero (D-1) :=
    fun I s v _ => Labels.flat I s v
  have linear : ZeroMass.FirstOrder (Labels.F (e := e) (l := l)) Labels.atZero (D-1) :=
    Labels.linear
  constructor
  · intro h z hh hz
    exact QuotaMoves.exact_one (Labels.cap (e := e) (l := l)) Labels.hit hh hz
  intro i j hi hj hij p r A B C W hp hr ha hb hc hca hw
  dsimp only
  intro hbound
  constructor
  · rintro ⟨I,s,f,q,hs,hsum,hmin,hnz,hf,hcost⟩
    by_contra! hne
    obtain ⟨m,n,hm,hn,_,hu,hv,hU,hV⟩ :=
      ZeroMass.flat_endpoint (D := D) (q := q) (f := f) (s := s)
        hD cap hp hr ha hb hc hca hw hbound hs hsum hmin hnz hf hcost hne.1 hne.2
    obtain ⟨L,t,v,ht,hall⟩ := ZeroMass.normalized_labels
      (D := D) (f := f) (q := q) (s := s) (m := m) (n := n)
      Labels.F Labels.atZero flat linear hD hsum hmin hm hn hu hv hU hV
    exact Labels.forbidden i j hi hj hij L t v ht hall
  · intro hor
    exact ZeroMass.attained_endpoint (A:=A) (B:=B) (C:=C) (W:=W) hit hp hr hor
