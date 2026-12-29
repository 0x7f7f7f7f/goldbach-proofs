import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitOrbit
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitIw

/-! A finite averaging system valid simultaneously on every Iwahori-fixed function. -/
namespace LiuSplit.Hecke

open LiuInert.Inert (Scale)
open Matrix

variable {k H : Type} [NontriviallyNormedField k] [Group H]
  {n q : ℕ} {ord : k → ℤ} {π : k} {g : H →* Mat k n}
  {w w' : Equiv.Perm (Idx n)} {a b h h' t : H}

open scoped Classical

private noncomputable def delta (J : Subgroup H) (x : H) : ℂ := if x ∈ J then 1 else 0

private lemma delta_fixed (J : Subgroup H) : Fixed J (delta J) := by
  intro a ha
  funext x
  have he : x*a ∈ J ↔ x ∈ J :=
    ⟨fun h => by simpa only [mul_inv_cancel_right] using J.mul_mem h (J.inv_mem ha),
      fun h => J.mul_mem h ha⟩
  simp only [rt, delta, he]

private lemma transfer {J : Subgroup H} {u : H → ℂ} (hu : Fixed J u)
    (he : rt a (delta J) = rt b (delta J)) : rt a u = rt b u := by
  have hm : a⁻¹*b ∈ J := by
    have h := congrFun he a⁻¹
    by_contra hn
    simp [rt, delta, hn] at h
  calc
    rt a u = rt a (rt (a⁻¹*b) u) := congrArg (rt a) (hu _ hm).symm
    _ = rt b u := by rw [← rt_mul, mul_inv_cancel_left]

private lemma smooth_delta (s : Scale k q ord π) (hg : model g)
    {L : Idx n → k} (hL : ∀ i, L i ≠ 0) (ht : g t = diagonal L) :
    smooth g (rt t (delta (level s g (std n)))) := by
  have hinv : g t⁻¹ = diagonal (fun i => (L i)⁻¹) := by
    have he : g t * diagonal (fun i => (L i)⁻¹) = 1 := by
      rw [ht, diagonal_mul_diagonal]
      simp [hL]
    calc
      _ = g t⁻¹ * (g t * diagonal (fun i => (L i)⁻¹)) := by rw [he, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  obtain ⟨m, hm⟩ := s.finite_bound (fun p : Idx n × Idx n => (L p.1)⁻¹ * L p.2)
  have hr : 0 < (q : ℝ)^m := pow_pos s.ds.pos _
  refine ⟨1 / (q : ℝ)^m, div_pos one_pos hr, ?_⟩
  intro a ha x
  have he : g (t⁻¹*a*t) - 1 = g t⁻¹ * (g a - 1) * g t := by
    rw [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
  have hs (i j) : ‖(g (t⁻¹*a*t) - 1) i j‖ < 1 := by
    rw [he, hinv, ht, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hm (i,j)) (norm_nonneg _)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ hr).mp (ha i j))
  have hi : Iw g (t⁻¹*a*t) := by
    constructor
    · intro i j
      have hb := s.ds.add_le (hs i j).le (show ‖(1 : Mat k n) i j‖ ≤ 1 from by
        rw [Matrix.one_apply]
        split <;> simp)
      rwa [Matrix.sub_apply, sub_add_cancel] at hb
    · intro i j hij
      have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
      simpa only [Matrix.sub_apply, Matrix.one_apply_ne hn, sub_zero] using hs i j
  change delta _ (x*a*t) = delta _ (x*t)
  rw [show x*a*t = (x*t)*(t⁻¹*a*t) by group]
  exact congrFun (delta_fixed _ _ ((iw_eq_level s hg _).mp hi)) (x*t)

/-- The orbit of the translated indicator indexes the relevant right cosets.
The representatives can be chosen to include the identity. -/
private lemma finite_reps {J : Subgroup H} (ho : (orbit J (rt t (delta J))).Finite) :
    ∃ (m : ℕ) (a : Fin m → H), 0 < m ∧ (∀ i, a i ∈ J) ∧ (∃ i, a i = 1) ∧
      ∀ u, Fixed J u → Fixed J (avg (fun i => a i*t) u) := by
  let O := orbit J (rt t (delta J))
  let : Fintype O := ho.fintype
  let y₀ : O := ⟨rt t (delta J), ⟨1, rt_one _⟩⟩
  have hh (y : O) : ∃ r : H, r ∈ J ∧ rt (r*t) (delta J) = y.val ∧
      (y.val = rt t (delta J) → r = 1) := by
    by_cases he : y.val = rt t (delta J)
    · exact ⟨1, J.one_mem, by rw [one_mul, he], fun _ => rfl⟩
    · obtain ⟨a, ha⟩ := y.property
      exact ⟨a.val, a.property, (rt_mul _ _ _).trans ha, fun h => (he h).elim⟩
  choose r hr using hh
  let e := (Fintype.equivFin O).symm
  refine ⟨Fintype.card O, fun i => r (e i), Fintype.card_pos_iff.mpr ⟨y₀⟩,
    fun i => (hr _).1, ⟨e.symm y₀, ?_⟩, ?_⟩
  · change r (e (e.symm y₀)) = 1
    rw [e.apply_symm_apply]
    exact (hr y₀).2.2 rfl
  intro u hu z hz
  have mem (b : H) (hb : b ∈ J) (y : O) : rt b y.val ∈ O := by
    obtain ⟨a, ha⟩ := y.property
    rw [← ha]
    exact ⟨⟨b*a.val, J.mul_mem hb a.property⟩, rt_mul _ _ _⟩
  let p : Equiv.Perm O := {
    toFun y := ⟨rt z y.val, mem _ hz y⟩
    invFun y := ⟨rt z⁻¹ y.val, mem _ (J.inv_mem hz) y⟩
    left_inv y := Subtype.ext (by simp [← rt_mul])
    right_inv y := Subtype.ext (by simp [← rt_mul]) }
  let perm := (e.trans p).trans e.symm
  have he (i) : e (perm i) = p (e i) := e.apply_symm_apply _
  have ht (i) : rt (z*(r (e i)*t)) u = rt (r (e (perm i))*t) u := by
    apply transfer hu
    rw [rt_mul z, (hr _).2.1, (hr _).2.1, he]
    rfl
  funext x
  simp only [rt, avg, Pi.smul_apply, Finset.sum_apply]
  refine congrArg ((Fintype.card O : ℂ)⁻¹ • ·) ?_
  refine Eq.trans (Finset.sum_congr rfl ?_)
    (Equiv.sum_comp perm (fun i => u (x*(r (e i)*t))))
  intro i _
  simpa only [rt, mul_assoc] using congrFun (ht i) x

theorem reps [LocallyCompactSpace k] (s : Scale k q ord π) (hg : model g)
    {L : Idx n → k} (hL : ∀ i, L i ≠ 0) (ht : g t = diagonal L) :
    ∃ (m : ℕ) (a : Fin m → H), 0 < m ∧ (∀ i, Iw g (a i)) ∧ (∃ i, a i = 1) ∧
      ∀ u, IwFixed g u → IwFixed g (avg (fun i => a i*t) u) := by
  obtain ⟨m, a, hm, ha, h1, hav⟩ := finite_reps
    (finite_level_orbit s (smooth_delta s hg hL ht) (std n))
  refine ⟨m, a, hm, fun i => (iw_eq_level s hg _).mpr (ha i), h1, ?_⟩
  intro u hu b hb
  exact hav u (fun z hz => hu z ((iw_eq_level s hg _).mpr hz)) b ((iw_eq_level s hg _).mp hb)

end LiuSplit.Hecke
