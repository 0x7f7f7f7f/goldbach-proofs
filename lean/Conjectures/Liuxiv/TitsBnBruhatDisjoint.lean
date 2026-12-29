import Mathlib

theorem Conjectures.Liuxiv.TitsBnBruhatDisjoint : (∀ (G W : Type) [Group G] [Group W] (B N : Subgroup G) (p : N →* W)
  (S : Set W),
  B ⊔ N = ⊤ → Function.Surjective p →
  (∀ n : N, p n = 1 ↔ n.val ∈ B) →
  Subgroup.closure S = ⊤ → (∀ s ∈ S, s * s = 1 ∧ s ≠ 1) →
  let cell := fun w g => ∃ n : N, p n = w ∧ ∃ a b : B, g = a.val * n.val * b.val
  (∀ s : N, p s ∈ S → ∀ w : N, ∀ b : B,
    cell (p w) (s.val * b.val * w.val) ∨ cell (p (s*w)) (s.val * b.val * w.val)) →
  (∀ s : N, p s ∈ S → ∃ b : B, s.val * b.val * s.val ∉ B) →
  ∀ g : G, ∃! w : W, cell w g) := by
  intro G W _ _ B N p S hgen hp hker hS hs cell hstep _ g
  have ind (P : W → Prop) (h1 : P 1)
      (hm : ∀ s ∈ S, ∀ w, P w → P (s * w)) (w : W) : P w := by
    have hw : w ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top _
    refine Subgroup.closure_induction_left (p := fun w _ => P w)
      h1 (fun s h w _ => hm s h w) ?_ hw
    intro s h w _ ih
    rw [inv_eq_of_mul_eq_one_right (hs s h).1]
    exact hm s h w ih
  have left (a : B) {w : W} {x : G} (hx : cell w x) : cell w (a.val * x) := by
    obtain ⟨n, hn, b, c, rfl⟩ := hx
    exact ⟨n, hn, a * b, c, by simp [mul_assoc]⟩
  have right (b : B) {w : W} {x : G} (hx : cell w x) : cell w (x * b.val) := by
    obtain ⟨n, hn, a, c, rfl⟩ := hx
    exact ⟨n, hn, a, c * b, by simp [mul_assoc]⟩
  have step (t : N) (ht : p t ∈ S) {w : W} {x : G} (hx : cell w x) :
      cell w (t.val * x) ∨ cell (p t * w) (t.val * x) := by
    obtain ⟨n, rfl, a, b, rfl⟩ := hx
    rw [← mul_assoc, ← mul_assoc, ← map_mul]
    exact (hstep t ht n a).imp (right b) (right b)
  have uniq : ∀ w x, cell w x → ∀ v, cell v x → v = w := by
    apply ind
    · rintro x ⟨n, hn, a, b, rfl⟩ v ⟨m, hm, c, d, he⟩
      have hx := B.mul_mem (B.mul_mem a.property ((hker n).mp hn)) b.property
      rw [he] at hx
      have hy := B.mul_mem (B.mul_mem (B.inv_mem c.property) hx) (B.inv_mem d.property)
      rw [← hm, hker]
      simpa [mul_assoc] using hy
    · intro s h w ih
      rintro x ⟨n, hn, a, b, rfl⟩ v hv
      obtain ⟨t, ht⟩ := hp s
      subst s
      have hv' : cell v (n.val * b.val) := by
        simpa [mul_assoc] using left a⁻¹ hv
      have hw : cell w (t.val * (n.val * b.val)) := by
        refine ⟨t * n, ?_, 1, b, by simp [mul_assoc]⟩
        rw [map_mul, hn, ← mul_assoc, (hs _ h).1, one_mul]
      rcases step t h hv' with h1 | h2
      · have he := ih _ hw _ h1
        subst v
        exact (ih _ hv' _ ⟨n, hn, 1, b, by simp⟩).symm
      · have he := ih _ hw _ h2
        rw [← he, ← mul_assoc, (hs _ h).1, one_mul]
  let covered := fun x : G => ∃ w, cell w x
  have multN : ∀ w, ∀ n : N, p n = w → ∀ x, covered x → covered (n.val * x) := by
    apply ind
    · rintro n hn x ⟨v, hv⟩
      exact ⟨v, left ⟨n.val, (hker n).mp hn⟩ hv⟩
    · intro s h w ih n hn x hx
      obtain ⟨t, ht⟩ := hp s
      subst s
      have htn : p (t⁻¹ * n) = w := by rw [map_mul, map_inv, hn, inv_mul_cancel_left]
      obtain ⟨v, hv⟩ := ih _ htn x hx
      have ht := step t h hv
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left] at ht
      exact ht.elim (fun ha => ⟨_, ha⟩) (fun ha => ⟨_, ha⟩)
  have mult (a : G) (ha : a ∈ (B : Set G) ∪ (N : Set G)) (x : G) (hx : covered x) :
      covered (a * x) := by
    rcases ha with h | h
    · obtain ⟨v, hv⟩ := hx
      exact ⟨v, left ⟨a, h⟩ hv⟩
    · exact multN _ ⟨a, h⟩ rfl _ hx
  have hg : g ∈ Subgroup.closure ((B : Set G) ∪ (N : Set G)) := by
    rw [← Subgroup.sup_eq_closure, hgen]
    exact Subgroup.mem_top _
  have hcov : covered g := by
    refine Subgroup.closure_induction_left (p := fun x _ => covered x)
      ⟨1, 1, map_one p, 1, 1, by simp⟩ (fun a ha x _ => mult a ha x) ?_ hg
    intro a ha x _ hx
    apply mult a⁻¹ _ x hx
    exact ha.imp (fun h => B.inv_mem h) (fun h => N.inv_mem h)
  obtain ⟨w, hw⟩ := hcov
  exact ⟨w, hw, uniq w g hw⟩
