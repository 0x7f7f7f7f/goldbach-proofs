import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.RowSolve
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Slice
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Homogeneous
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Embedded

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] [CharP K 3] {S : Finset L} {d : K}

theorem single (hS : table S) (l u : L → K) (hd : d ≠ 0)
    (ho : l theta ≠ 0 ∨ obs l ≠ 0) (v : Raw K) :
    FrozenCrit S l u d v ↔ ∃ a : K, a ≠ 0 ∧ v = a • emb (last K) := by
  rw [crit_raw hS]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (crit_iff hS l u d hd w).mp hw with ⟨a, ha, rfl⟩ | ⟨_, _, _, _, _, hs, _⟩
    · exact ⟨a, ha, map_smul emb _ _⟩
    · have h := system_obs hs
      exact (ho.elim (fun k => k h.1) (fun k => k h.2)).elim
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a • last K, (crit_iff hS l u d hd _).mpr (Or.inl ⟨a, ha, rfl⟩),
      (map_smul emb _ _).symm⟩

private theorem affine (hS : table S) (l u : L → K) (hd : d ≠ 0)
    (ht : l theta = 0) (hb : obs l = 0) :
    ∃ n : Space K, top n ∧ ∀ v : Space K,
      crit S l u d v ↔ ((∃ r : K, r ≠ 0 ∧ v = r • last K) ∨
        ∃ r t : K, r ≠ 0 ∧ v = r • point (n + t • dir K)) := by
  obtain ⟨n, hn, hs, hc⟩ := system_exists hS l ht hb (-u theta / d)
  have hj : d * coord n low + u theta = 0 := by
    rw [hc, mul_comm, div_mul_cancel₀ _ hd, neg_add_cancel]
  refine ⟨n, hn, fun v => ?_⟩
  rw [crit_iff hS l u d hd]
  apply or_congr_right
  constructor
  · rintro ⟨r, m, hr, hm, _, hm', hj', rfl⟩
    have hlow : coord m low = coord n low :=
      mul_left_cancel₀ hd (add_right_cancel (hj'.trans hj.symm))
    obtain ⟨t, he⟩ := system_param hm' hs hlow
    refine ⟨r, t, hr, ?_⟩
    rw [point_eq hm (top_add hn (top_smul t (top_dir K))) he]
  · rintro ⟨r, t, hr, rfl⟩
    obtain ⟨hs', hc'⟩ := system_line hs t
    refine ⟨r, _, hr, top_add hn (top_smul t (top_dir K)), ht, hs', ?_, rfl⟩
    rw [hc', hj]

theorem conic (hS : table S) (l u : L → K) (hd : d ≠ 0)
    (ht : l theta = 0) (hb : obs l = 0) :
    ∃ p q : Raw K, LinearIndependent K ![p,q,emb (last K)] ∧
      ∀ v, FrozenCrit S l u d v ↔ ∃ s t c : K, (s ≠ 0 ∨ t ≠ 0) ∧ c ≠ 0 ∧
        v = c • ((s ^ 2) • p + (s * t) • q + (t ^ 2) • emb (last K)) := by
  obtain ⟨n, hn, hv⟩ := affine hS l u hd ht hb
  refine ⟨emb (-point n), emb (-lin n), ?_, ?_⟩
  · have e : emb ∘ ![-point n,-lin n,last K] =
        ![emb (-point n), emb (-lin n), emb (last K)] := by
      funext i
      fin_cases i <;> rfl
    rw [← e]
    exact (line_indep hn).map' emb (LinearMap.ker_eq_bot.mpr (emb_inj K))
  · intro v
    rw [crit_raw hS]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨s, t, c, hst, hc, ew⟩ := (homogeneous hn w).mp ((hv w).mp hw)
      refine ⟨s,t,c,hst,hc,?_⟩
      rw [ew, map_smul, map_add, map_add, map_smul, map_smul, map_smul]
    · rintro ⟨s,t,c,hst,hc,rfl⟩
      refine ⟨_, (hv _).mpr ((homogeneous hn _).mpr ⟨s,t,c,hst,hc,rfl⟩), ?_⟩
      rw [map_smul, map_add, map_add, map_smul, map_smul, map_smul]

end EFC
