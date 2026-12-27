import Mathlib

theorem Conjectures.GeneralizedRamanujan.InvariantWeightSlice : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (H : Module.End ℂ V), let D := fun m : ℕ => Submodule.span ℂ {x : V | ∃ k : ℕ, m ≤ k ∧ H x = (k : ℂ) • x}; ∀ (S : Submodule ℂ V), (∀ x ∈ S, H x ∈ S) → ∀ (m : ℕ) (x : V), x ∈ S → x ∈ D m → ∃ y ∈ S, H y = (m : ℂ) • y ∧ x - y ∈ D (m+1)) := by
  classical
  intro V _ _ H D S hs m x hx hd
  let W := fun n : ℕ => Submodule.span ℂ {v : V | ∃ k : ℕ, m ≤ k ∧ k ≤ m+n ∧ H v = (k:ℂ) • v}
  have mono : Monotone W := by
    intro n l e
    apply Submodule.span_mono
    rintro v ⟨k,hk,hb,he⟩
    exact ⟨k,hk,by omega,he⟩
  have bd (v : V) (h : v ∈ D m) : ∃ n, v ∈ W n := by
    induction h using Submodule.span_induction with
    | mem a h =>
      obtain ⟨k,hk,he⟩ := h
      exact ⟨k,Submodule.subset_span ⟨k,hk,by omega,he⟩⟩
    | zero => exact ⟨0,(W 0).zero_mem⟩
    | add a b _ _ ha hb =>
      obtain ⟨i,hi⟩ := ha
      obtain ⟨j,hj⟩ := hb
      exact ⟨i+j,(W _).add_mem (mono (Nat.le_add_right i j) hi) (mono (Nat.le_add_left j i) hj)⟩
    | smul c a _ ha =>
      obtain ⟨i,hi⟩ := ha
      exact ⟨i,(W i).smul_mem c hi⟩
  obtain ⟨n,hn⟩ := bd x hd
  clear hd
  induction n generalizing x with
  | zero =>
    refine ⟨x,hx,?_,by rw [sub_self]; exact (D _).zero_mem⟩
    apply Module.End.mem_eigenspace_iff.mp
    suffices W 0 ≤ H.eigenspace (m:ℂ) from this hn
    apply Submodule.span_le.mpr
    rintro v ⟨k,hk,hb,he⟩
    obtain rfl : k = m := by omega
    exact Module.End.mem_eigenspace_iff.mpr he
  | succ n ih =>
    let t := m+n.succ
    have ne : (m:ℂ) - (t:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ t by unfold t; omega))
    let F : V →ₗ[ℂ] V := ((m:ℂ) - (t:ℂ))⁻¹ • (H - (t:ℂ) • LinearMap.id)
    have fx : F x ∈ S := S.smul_mem _ (S.sub_mem (hs x hx) (S.smul_mem _ hx))
    have split : F x ∈ W n ∧ x - F x ∈ D (m+1) := by
      clear fx hx
      induction hn using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb =>
        rw [map_add, add_sub_add_comm]
        exact ⟨(W _).add_mem ha.1 hb.1,(D _).add_mem ha.2 hb.2⟩
      | smul c a _ ha =>
        rw [map_smul, ← smul_sub]
        exact ⟨(W _).smul_mem c ha.1,(D _).smul_mem c ha.2⟩
      | mem a h =>
        obtain ⟨k,hk,hb,he⟩ := h
        change H a = (k:ℂ) • a at he
        change k ≤ t at hb
        have e : F a = ((m:ℂ) - (t:ℂ))⁻¹ • (((k:ℂ) - (t:ℂ)) • a) := by
          rw [sub_smul, ← he]; rfl
        rw [e]
        constructor
        · rcases hb.eq_or_lt with rfl|h
          · simp
          · exact (W _).smul_mem _ ((W _).smul_mem _ (Submodule.subset_span
              ⟨k,hk,by unfold t at h; omega,he⟩))
        · rcases hk.eq_or_lt with rfl|h
          · rw [inv_smul_smul₀ ne, sub_self]
            exact (D _).zero_mem
          · have ha : a ∈ D (m+1) := Submodule.subset_span ⟨k,h,he⟩
            exact (D _).sub_mem ha ((D _).smul_mem _ ((D _).smul_mem _ ha))
    obtain ⟨y,hy,he,h⟩ := ih (F x) fx split.1
    exact ⟨y,hy,he,by simpa only [sub_add_sub_cancel] using (D _).add_mem split.2 h⟩
