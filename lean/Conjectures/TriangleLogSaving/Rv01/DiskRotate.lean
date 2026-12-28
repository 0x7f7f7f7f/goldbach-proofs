import Conjectures.TriangleLogSaving.Rv01.DiskSignal

noncomputable section
namespace TriangleRv01.Circle.Scene
open Low Finset MeasureTheory
open PrimeRows (X rough row P r_pos r_le r_fact r_free r_out)
open scoped Classical
variable {c : Case} (s : Scene c) {q m n : ℕ}

include s in
lemma switch_index (hq : c.adjacent q) (hn : n ∈ Icc 1 c.K)
    (hv : n.factorization c.p = 1) :
    ∃ i : Fin (c.K+1), i.val ∈ PrimeRows.I c.K ∧ row q n i.val = 1 ∧
      ∀ m ∈ Icc 1 c.K, m.factorization c.p = 0 → row q m i.val = 0 := by
  rcases hq with he|he
  · subst q
    refine ⟨⟨c.p,Nat.lt_succ_of_le s.a.e.p_le⟩,
      PrimeRows.memI.mpr ⟨s.a.e.legal.prime.pos,s.a.e.p_le⟩,?_,?_⟩
    · simp only [row,if_pos s.a.e.p_mem,hv,Nat.cast_one]
    intro m hm hu
    simp only [row,if_pos s.a.e.p_mem,hu,Nat.cast_zero]
  have ho : c.p ∉ P q := by rw [he,← s.a.prev]; exact s.a.p_out
  obtain ⟨hp,hk⟩ := mem_Icc.mp hn
  have hm : (rough q n).factorization c.p = 1 := by rw [r_fact _ hp,if_neg ho,hv]
  have hp' := r_pos q hp
  have hl : 1 < rough q n := by
    by_contra hh
    have he' : rough q n = 1 := by omega
    simp [he'] at hm
  have hx := r_out (r_free q hp) hl
  have hu := (r_le q n).trans hk
  refine ⟨⟨rough q n,Nat.lt_succ_of_le hu⟩,PrimeRows.memI.mpr ⟨hp',hu⟩,?_,?_⟩
  · simp [row,hx,hl]
  intro m hm' hv'
  have ht : rough q n ≠ rough q m := by
    intro he'
    rw [he',r_fact _ (mem_Icc.mp hm').1,if_neg ho,hv'] at hm
    contradiction
  simp [row,hx,ht]

lemma change_phase (hq : c.adjacent q) (hm : m ∈ Icc 1 c.K)
    {i : Fin (c.K+1)} (hi : i.val ∈ PrimeRows.I c.K) (x : X c.K) (t : ℝ) :
    c.phase q s.a.e.twist (Function.update x i (t+1/2)) m =
      c.phase q s.a.e.twist (Function.update x i t) m + (row q m i.val:ℝ)*Real.pi := by
  let e := s.a.above q hq
  let f := fun j : Fin (c.K+1) =>
    if j.val ∈ PrimeRows.I c.K then (row q m j.val:ℝ) else 0
  have he (u : ℝ) : PrimeRows.angle q (Function.update x i u) m =
      2*Real.pi*(∑ j, f j * Function.update x i u j) := by
    have hqk : q ≤ c.K := e.q_le.trans e.p_le
    rw [PrimeRows.angle_row hqk _ hm]
    exact congrArg (2*Real.pi*·) (PrimeRows.all_coord
      (f:=fun j => (row q m j:ℝ)) (Function.update x i u)).symm
  have hu (u : ℝ) : ∑ j, f j * Function.update x i u j =
      (row q m i.val:ℝ)*u + ∑ j ∈ univ.erase i, f j*x j := by
    rw [← add_sum_erase _ _ (mem_univ i),Function.update_self]
    change (if i.val ∈ PrimeRows.I c.K then (row q m i.val:ℝ) else 0)*u + _ = _
    rw [if_pos hi]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [Case.phase,Pi.add_apply,he,hu]
  ring

lemma zero_phase (hq : c.adjacent q) {i : Fin (c.K+1)}
    (hi : i.val ∈ PrimeRows.I c.K)
    (h : ∀ m ∈ Icc 1 c.K, m.factorization c.p = 0 → row q m i.val = 0)
    (x : X c.K) (t : ℝ) :
    s.poly q 0 (Function.update x i (t+1/2)) = s.poly q 0 (Function.update x i t) := by
  unfold poly
  refine congrArg ((s.constant:ℂ) + ·) ?_
  refine sum_congr rfl ?_
  intro m hm
  by_cases ht : m.factorization c.p = 0
  · rw [tone,tone,s.change_phase hq hm hi,h m hm ht,Int.cast_zero,zero_mul,add_zero]
  simp only [zero_pow ht,zero_mul]

end TriangleRv01.Circle.Scene
end
