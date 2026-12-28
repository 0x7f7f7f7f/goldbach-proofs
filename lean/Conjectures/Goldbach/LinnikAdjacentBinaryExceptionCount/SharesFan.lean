import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesCone

/-! Certificates for finite covers of pointed polyhedral cones.

A step chooses a ray and a subset of the defining halfspaces.
The least ratio of the point's slack to the ray's slack gives a projection
onto one of these faces.  A dropped inequality need not be redundant.
For soundness we only have to prevent later steps from using it again.
The dimension of the span of the residual cone decreases at every step. -/
namespace AdjacentPair.Shares.Cone
open Finset Filter MeasureTheory
open scoped Classical Topology

inductive Fan (P H : Type) where
  | stop
  | step (p : P) (faces : List (H × Fan P H))

namespace Fan

variable {P H : Type} {k : ℕ}

def leaves : ℕ → Fan P H → List (List P)
  | 0, _ => [[]]
  | _ + 1, .stop => []
  | n+1, .step p b => b.flatMap fun a => (a.2.leaves n).map (p :: ·)

variable [DecidableEq H]

/-- The ray's incidence with a wall is recorded as a signed integer. -/
def valid (s : H → P → ℤ) : ℕ → List H → List H → Fan P H → Bool
  | 0, _, _, _ => true
  | _ + 1, _, _, .stop => false
  | n+1, h, a, .step p b =>
    let h' := b.map Prod.fst ++ h.filter (fun f => decide (s f p ≤ 0))
    !b.isEmpty && a.all (fun f => decide (s f p = 0)) &&
    b.all (fun u => decide (u.1 ∈ h) && decide (0 < s u.1 p) &&
      u.2.valid s n h' (u.1 :: a))

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def span (v : P → E) (ps : List P) (x : E) : Prop :=
  ∃ w : Fin ps.length → ℝ, (∀ i, 0 ≤ w i) ∧ x = ∑ i, w i • v (ps.get i)

omit [FiniteDimensional ℝ E] in
theorem span_cons {v : P → E} {ps : List P} {p : P} {x : E} {r : ℝ}
    (hr : 0 ≤ r) (h : span v ps (x - r • v p)) : span v (p :: ps) x := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨Fin.cons r w, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact hr
    | succ i => simpa using hw i
  · simp only [List.length_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.get_cons_zero]
    change x = r • v p + ∑ i, w i • v (ps.get i)
    rw [← he]
    abel

def space (f : H → E →ₗ[ℝ] ℝ) (a : List H) : Submodule ℝ E :=
  ⨅ i ∈ a, LinearMap.ker (f i)

omit [DecidableEq H] [FiniteDimensional ℝ E] in
theorem mem_space {f : H → E →ₗ[ℝ] ℝ} {a : List H} {x : E} :
    x ∈ space f a ↔ ∀ i ∈ a, f i x = 0 := by
  simp [space, Submodule.mem_iInf]

theorem cover {s : H → P → ℤ} {f : H → E →ₗ[ℝ] ℝ} {v : P → E}
    (hv : ∀ i p, 0 < s i p → 0 < f i (v p))
    (hv' : ∀ i p, s i p ≤ 0 → f i (v p) ≤ 0)
    (hv0 : ∀ i p, s i p = 0 → f i (v p) = 0)
    {n : ℕ} {h a : List H} {b : Fan P H} {x : E} (hb : b.valid s n h a = true)
    (hd : Module.finrank ℝ (space f a) ≤ n)
    (hx : ∀ i ∈ h, 0 ≤ f i x) (ha : x ∈ space f a) :
    ∃ ps ∈ b.leaves n, span v ps x := by
  induction n generalizing h a b x with
  | zero =>
    have h0 : space f a = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    rw [h0, Submodule.mem_bot] at ha
    exact ⟨[],by simp [leaves],fun _ => 0,fun _ => le_rfl,by simp [ha]⟩
  | succ n ih =>
    cases b with
    | stop => simp [valid] at hb
    | step p b =>
      simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hb
      have hp : v p ∈ space f a := mem_space.mpr fun i hi => hv0 i p (hb.1.2 _ hi)
      have hpos (u : H × Fan P H) (hu : u ∈ b) := hv _ _ (hb.2 u hu).1.2
      let d (u : H × Fan P H) := f u.1 x / f u.1 (v p)
      have hne : b.toFinset.Nonempty := by
        cases b with
        | nil => simp at hb
        | cons t b => exact ⟨t, by simp⟩
      obtain ⟨u,hu,hd'⟩ := exists_min_image b.toFinset d hne
      rw [List.mem_toFinset] at hu
      have hr : 0 ≤ d u := div_nonneg (hx _ (hb.2 u hu).1.1) (hpos u hu).le
      let y := x - d u • v p
      have hy (i : H) : f i y = f i x - d u * f i (v p) := by simp [y]
      have ha' : y ∈ space f (u.1 :: a) := by
        refine mem_space.mpr fun i hi => ?_
        rw [hy]
        rcases List.mem_cons.mp hi with rfl | hi
        · exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hpos u hu).ne').symm
        · rw [mem_space.mp ha _ hi,mem_space.mp hp _ hi,mul_zero,sub_zero]
      have hd'' : Module.finrank ℝ (space f (u.1 :: a)) ≤ n := by
        have hs : space f (u.1 :: a) < space f a := by
          refine lt_of_le_of_ne ?_ ?_
          · exact fun z hz => mem_space.mpr fun i hi => mem_space.mp hz _ (by simp [hi])
          · intro he
            rw [← he] at hp
            exact (hpos u hu).ne' (mem_space.mp hp _ (by simp))
        exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hs).trans_le hd)
      obtain ⟨ps,hps,hys⟩ := ih (hb.2 u hu).2 hd'' (x := y) (by
        intro i hi
        rw [hy]
        apply sub_nonneg.mpr
        rcases List.mem_append.mp hi with hi | hi
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
          exact (le_div_iff₀ (hpos t ht)).mp (hd' t (List.mem_toFinset.mpr ht))
        · obtain ⟨hi,he⟩ := List.mem_filter.mp hi
          exact le_trans (mul_nonpos_of_nonneg_of_nonpos hr (hv' _ _ (of_decide_eq_true he)))
            (hx _ hi)) ha'
      exact ⟨p :: ps,List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨ps,hps,rfl⟩⟩,
        span_cons hr hys⟩

theorem cover_full {s : H → P → ℤ} {f : H → (Fin k → ℝ) →ₗ[ℝ] ℝ}
    {v : P → Fin k → ℝ}
    (hv : ∀ i p, 0 < s i p → 0 < f i (v p))
    (hv' : ∀ i p, s i p ≤ 0 → f i (v p) ≤ 0)
    (hv0 : ∀ i p, s i p = 0 → f i (v p) = 0)
    {h : List H} {b : Fan P H} {x : Fin k → ℝ}
    (hb : b.valid s k h [] = true) (hx : ∀ i ∈ h, 0 ≤ f i x) :
    ∃ ps ∈ b.leaves k, span v ps x := by
  refine cover hv hv' hv0 hb ?_ hx (mem_space.mpr (by simp))
  simpa using Submodule.finrank_le (space f ([] : List H))

end
end Fan
end AdjacentPair.Shares.Cone
