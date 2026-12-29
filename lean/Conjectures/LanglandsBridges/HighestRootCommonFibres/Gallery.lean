import Conjectures.LanglandsBridges.HighestRootCommonFibres.Realized
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Uniqueness
import Conjectures.LanglandsBridges.HighestRootCommonFibres.RetractStep

noncomputable section
open scoped Classical
namespace HRC
open EIC (I L Rt Op ip ip_add_right)
open ERL (F O inc)

variable {k : Type} [Field k] {n : ℕ}
variable {m a : L} {l : List I}

theorem retracts_field (k : Type) [Field k] [NeZero (2 : F k)] : retracts k :=
  fun l _ hg => retract_step l hg

private theorem cross_scale {u v : Op (F k)} (hu : u ∈ up k l) (hv : v ∈ up k l)
    (a m : L) : ∃ w ∈ up k l, scale k a * (u * (scale k m * v)) = scale k (a + m) * w := by
  obtain ⟨u',hu',he⟩ := up_scale hu m
  exact ⟨u' * v, (up k l).mul_mem hu' hv, by rw [← mul_assoc u, he, scale_add]; simp only [mul_assoc]⟩

private theorem origin (hn : n = 2 ∨ n = 3) (q : ℕ) (i : Fin n) :
    ip (lam i) (q • delta i) = ((0 : ℤ) - q) * ((n : ℤ) + 1) := by
  let f : L →+ ℤ := AddMonoidHom.mk' (ip (lam i)) (ip_add_right (lam i))
  change f (q • delta i) = _
  rw [map_nsmul, nsmul_eq_mul]
  change (q : ℤ) * ip (lam i) (delta i) = _
  rw [lam_delta hn]
  ring

private theorem step_formula {i : Fin n} {q : ℕ} {w : G k} {p : List (L × O k) × Bool}
    {c d z u : Op (F k)} (hw : path q i w = c * z)
    (hp : scale k (if p.2 then theta else 0) *
      (word (p.1.map (fun e => (e.1, inc k e.2))) * c) = d * (scale k a * u)) :
    path q i (w ++ [p]) = d * (scale k a * (u * z)) := by
  have h : path q i (w ++ [p]) =
      scale k (if p.2 then theta else 0) * word (p.1.map (fun e => (e.1, inc k e.2))) *
        path q i w := by
    simp only [path, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [h, hw, ← mul_assoc, mul_assoc _ (word _) c, hp]
  simp only [mul_assoc]

-- Each step increases the functional by at most n + 1. If equality holds
-- at the end, retain a single flag matching every initial segment of the input.
theorem gallery (hret : retracts k) (hn : n = 2 ∨ n = 3)
    (q : ℕ) (i : Fin n) (l : List I) (w : G k)
    (hw : ∀ p ∈ w, ∀ b ∈ p.1, Rt b.1) :
    ∃ m : L, ip (lam i) m ≤ ((w.length : ℤ) - q) * ((n : ℤ) + 1) ∧
      ∃ u ∈ up k l, ∃ c ∈ Kgrp k,
        path q i w = c * (scale k m * u) ∧
        (oriented i l → ip (lam i) m = ((w.length : ℤ) - q) * ((n : ℤ) + 1) →
          realized q i w (scale k m * u)) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨q • delta i, ?_, 1, (up k l).one_mem, 1, (Kgrp k).one_mem,
      ?_, fun _ _ => realized_nil k q i⟩
    · simpa only [List.length_nil, Nat.cast_zero] using (origin hn q i).le
    · rw [one_mul,mul_one]
      rfl
  | append_singleton w p ih =>
    obtain ⟨m,hm,v,hv,c,hc,he,hr⟩ :=
      ih (fun b hb => hw b (List.mem_append_left _ hb))
    have hword := word_Kgrp p.1 (hw p (List.mem_append_right _ (List.mem_singleton_self _)))
    obtain ⟨a,ha,d,hd,u,hu,hp,heq⟩ := step_form hret hn i l p.2 ((Kgrp k).mul_mem hword hc)
    obtain ⟨v',hv',he'⟩ := cross_scale hu hv a m
    have hstep := step_formula (p := p) he hp
    have hadd : (((w ++ [p]).length : ℤ) - q) * ((n : ℤ) + 1) =
        ((w.length : ℤ) - q) * ((n : ℤ) + 1) + ((n : ℤ) + 1) := by
      rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨a+m, by rw [ip_add_right,hadd]; omega, v', hv', d, hd, ?_, ?_⟩
    · rw [← he']
      exact hstep
    · intro hor htop
      rw [ip_add_right,hadd] at htop
      obtain ⟨h1,h2,h3⟩ := heq hor (by omega)
      rw [← he']
      exact realized_next hn (hr hor (by omega)) hd h1 h2 h3 hstep

end HRC
