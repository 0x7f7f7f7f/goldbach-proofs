import Conjectures.Collatz.InverseUniformGrowth.G058
import Conjectures.Collatz.InverseUniformGrowth.G062
section
 



noncomputable section

namespace Ternary.Clock.Alphabet

open Words Shortcut Discount Finset Filter

variable {I : Type*} [Fintype I] {r l s : ℕ} (A : Alphabet I l s)

 
def winners (r k t : ℕ) : Finset ((Fin r → I) × (Fin r → I)) := by
  classical
  exact univ.filter fun p => ∃ c : Fin r → Repair l, A.joint.time c ≤ k ∧
    extended t (A.build c p.1 p.2)

theorem winners_iff {k t : ℕ} {p : (Fin r → I) × (Fin r → I)} :
    p ∈ A.winners r k t ↔ ∃ c : Fin r → Repair l, A.joint.time c ≤ k ∧
      extended t (A.build c p.1 p.2) := by
  classical
  simp only [winners,mem_filter,mem_univ,true_and]

theorem inject_winners (r k t : ℕ) : (A.winners r k t).card ≤ (pruned k t).card := by
  classical
  have h (p : (Fin r → I) × (Fin r → I)) :
      ∃ x, p ∈ A.winners r k t → x ∈ pruned k t ∧
        ∃ c, Shortcut.word k x = A.build c p.1 p.2 := by
    by_cases hp : p ∈ A.winners r k t
    · obtain ⟨c,hc,he⟩ := A.winners_iff.mp hp
      have hw := mem_codes.mpr ⟨A.build_valid c p.1 p.2,(A.build_sum c p.1 p.2).trans_le hc⟩
      obtain ⟨x,hx,hword⟩ := realize_pruned hw he
      exact ⟨x,fun _ => ⟨hx,c,hword⟩⟩
    · exact ⟨0,fun h => False.elim (hp h)⟩
  let f p := Classical.choose (h p)
  apply card_le_card_of_injOn f (fun p hp => ((h p).choose_spec hp).1)
  intro p hp q hq he
  obtain ⟨c,hp'⟩ := ((h p).choose_spec hp).2
  obtain ⟨c',hq'⟩ := ((h q).choose_spec hq).2
  have hw := hp'.symm.trans ((congrArg (Shortcut.word k) he).trans hq')
  obtain ⟨hx,hy⟩ := A.recover_inputs hw
  exact Prod.ext hx hy

private theorem power_choice (l : ℕ) :
    ∃ b : ℕ, ((b+1:ℕ) : ℝ) = 2 * (((8 * Fintype.card (Digit l) : ℕ) : ℝ)^extra l)^2 := by
  let n := 2 * ((8 * Fintype.card (Digit l))^extra l)^2
  have hn : 0 < n := by unfold n; positivity
  refine ⟨n-1,?_⟩
  rw [Nat.sub_add_cancel hn]
  unfold n
  push_cast
  rfl

include A in
 
theorem count_one (hN : 3^width l < Fintype.card I) :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, t % 3 = 1 →
      (Fintype.card I : ℝ)^(2*r) ≤ 2 * (4 * (3:ℝ)^width l)^r *
        ((pruned ((base s+1)*r) t).card : ℝ) := by
  classical
  obtain ⟨b,hb⟩ := power_choice l
  filter_upwards [A.leaf_cap hN b,eventually_gt_atTop 0] with r hcap hr
  intro t ht
  let Z := (univ : Finset (Fin r → I))
  have hs : 0 < area Z Z := by
    have hi : 0 < Fintype.card I := lt_trans (by positivity) hN
    simp only [area,Z,card_univ,Fintype.card_fun,Fintype.card_fin]
    positivity
  have h := affordable hr hs (A.unit_tree ht r) (A.winners r ((base s+1)*r) t) hb (hcap t)
    (by
      intro k P Q h hk x hx y hy
      obtain ⟨c,hc,he⟩ := h
      rw [winners_iff]
      refine ⟨c,?_,he _ hx _ hy⟩
      rw [add_mul,one_mul]
      exact hc.trans (Nat.add_le_add_left hk _))
  simp only [area,Z,card_univ,Fintype.card_fun,Fintype.card_fin,Digit,
    ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [mul_comm 2 r,pow_mul,pow_two]
  exact h.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (A.inject_winners ..)) (by positivity))

private theorem double_root (k t : ℕ) :
    (pruned k (2*t)).card ≤ (pruned (k+1) t).card := by
  apply card_le_card
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_pre.mpr ?_,h₂⟩
  rw [Function.iterate_succ_apply',mem_pre.mp h₁]
  simp [T]

include A in
 
theorem count_units (hN : 3^width l < Fintype.card I) :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t →
      (Fintype.card I : ℝ)^(2*r) ≤ 2 * (4*(3:ℝ)^width l)^r *
        ((pruned ((base s+1)*r+1) t).card : ℝ) := by
  filter_upwards [A.count_one hN] with r h
  intro t ht
  rcases show t % 3 = 1 ∨ (2*t) % 3 = 1 by omega with hu | hu
  · exact (h _ hu).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (pruned_card_mono t (Nat.le_succ _))) (by positivity))
  · exact (h _ hu).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (double_root _ _)) (by positivity))

end Ternary.Clock.Alphabet
end
end

section
 



noncomputable section

namespace Ternary.Clock

open Words Shortcut Finset Filter

private def raiseFirst : List ℕ → List ℕ
  | [] => []
  | a :: w => (a+1) :: w

private theorem raise_inj : Function.Injective raiseFirst := by
  intro u v h
  cases u <;> cases v <;> simp_all [raiseFirst]

 
theorem positive_words (n k : ℕ) :
    ∃ F : Finset (List ℕ), F.card = Nat.choose n k ∧
      ∀ w ∈ F, Valid w ∧ w.length = k+1 ∧ w.sum = n+1 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨{[1]},by simp,by simp [Valid]⟩
    | succ k => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨{[n+2]},by simp,by simp [Valid]⟩
    | succ k =>
      obtain ⟨F,hF,hf⟩ := ih k
      obtain ⟨G,hG,hg⟩ := ih (k+1)
      have hd : Disjoint (F.image (List.cons 1)) (G.image raiseFirst) := by
        apply disjoint_left.mpr
        intro w hw hw'
        obtain ⟨x,_,rfl⟩ := mem_image.mp hw
        obtain ⟨y,hy,he⟩ := mem_image.mp hw'
        have hv := (hg y hy).1
        cases y with
        | nil => simp [raiseFirst] at he
        | cons a y =>
          have h := (valid_cons.mp hv).1
          have he' := (List.cons.inj he).1
          omega
      refine ⟨F.image (List.cons 1) ∪ G.image raiseFirst,?_,?_⟩
      · rw [card_union_of_disjoint hd,card_image_of_injective _ raise_inj,
          card_image_of_injective _ (show Function.Injective (List.cons (α := ℕ) 1) from
            fun _ _ h => (List.cons.inj h).2),hF,hG,Nat.choose_succ_succ]
      · intro w hw
        rcases mem_union.mp hw with hw | hw
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
          obtain ⟨hv,hl,hs⟩ := hf x hx
          rw [valid_cons,List.length_cons,List.sum_cons]
          exact ⟨⟨by decide,hv⟩,by omega,by omega⟩
        · obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
          obtain ⟨hv,hl,hs⟩ := hg y hy
          cases y with
          | nil => simp at hl
          | cons a w =>
            rw [List.length_cons] at hl
            rw [List.sum_cons] at hs
            simp only [raiseFirst,valid_cons,List.length_cons,List.sum_cons]
            exact ⟨⟨by omega,(valid_cons.mp hv).2⟩,by omega,by omega⟩

theorem block_bound (a : ℕ) (ha : 0 < a) (hN : 3^(a+a+2) < Nat.choose (4*a-1) (a-1)) :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t →
      (Nat.choose (4*a-1) (a-1) : ℝ)^(2*r) ≤
        2 * (4 * (3 : ℝ)^(a+a+2))^r *
          ((pruned ((4*(a+a+2)+1)*r+1) t).card : ℝ) := by
  obtain ⟨F,hF,hf⟩ := positive_words (4*a-1) (a-1)
  have h₁ : a-1+1 = a := by omega
  have h₂ : 4*a-1+1 = 4*a := by omega
  rw [h₁,h₂] at hf
  let A : Alphabet F a (4*a) :=
    { word := fun w => w.val
      valid := fun w => (hf _ w.property).1
      length := fun w => (hf _ w.property).2.1
      total := fun w => (hf _ w.property).2.2
      inj := Subtype.val_injective }
  have hc : Fintype.card F = Nat.choose (4*a-1) (a-1) := by rw [Fintype.card_coe,hF]
  have hB : base (4*a) = 4*(a+a+2) := by unfold base; omega
  have h := A.count_units (by rw [hc]; exact hN)
  rw [hc,hB] at h
  exact h

end Ternary.Clock

namespace Ternary.Shortcut

open Filter


 
theorem uniform_pruned_lower :
    ∀ b : ℝ, 0 < b → b < 4/3 →
      ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, ¬3 ∣ t → b^k ≤ ((pruned k t).card : ℝ) :=
  uniform_lower_of_blocks Clock.block_bound

end Ternary.Shortcut
end
end
