import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Descent

noncomputable section
open scoped Classical
namespace MCV

variable {c : Cub ℚ} {f g : Func}

def Bounded (c : Cub ℚ) (f : Func) : Prop :=
  f ∈ cubicAlg c ∧ ∃ d : ℕ, 0 < d ∧ ∀ (n : ℕ) (p : P),
    p.totalDegree ≤ n → Descends (R c) p →
    f^(d*n) * (fun A => ev A p) ∈ cubicAlg c

theorem Denom.bounded (hf : Denom c f) (hm : f ∈ cubicAlg c) : Bounded c f := by
  refine ⟨hm, 1, by decide, ?_⟩
  intro n p hp hd
  rw [one_mul]
  exact hf n p hp hd

theorem Bounded.mul (hf : Bounded c f) (hg : g ∈ cubicAlg c) : Bounded c (f * g) := by
  rcases hf with ⟨hm, d, hd, h⟩
  refine ⟨(cubicAlg c).mul_mem hm hg, d, hd, ?_⟩
  intro n p hp he
  rw [mul_pow, mul_right_comm]
  exact (cubicAlg c).mul_mem (h n p hp he) ((cubicAlg c).pow_mem hg _)

theorem Bounded.add (hf : Bounded c f) (hg : Bounded c g) : Bounded c (f + g) := by
  rcases hf with ⟨fm, d, hd, h⟩
  rcases hg with ⟨gm, e, he, j⟩
  let S := cubicAlg c
  refine ⟨S.add_mem fm gm, d+e, by omega, ?_⟩
  intro n p hp hx
  let u : Func := fun A => ev A p
  rw [add_mul, add_pow, Finset.sum_mul]
  refine S.sum_mem fun i _ => ?_
  have hn : ((d*n+e*n).choose i : Func) ∈ S := S.natCast_mem _
  rw [mul_right_comm (_ * _) _ u]
  refine S.mul_mem ?_ hn
  by_cases hi : d*n ≤ i
  · have ei : i = i - d*n + d*n := by omega
    rw [mul_right_comm (f^i)]
    refine S.mul_mem ?_ (S.pow_mem gm _)
    rw [ei, pow_add, mul_assoc]
    exact S.mul_mem (S.pow_mem fm _) (h n p hp hx)
  · have ei : d*n+e*n-i = d*n+e*n-i-e*n + e*n := by omega
    rw [mul_assoc]
    refine S.mul_mem (S.pow_mem fm _) ?_
    rw [ei, pow_add, mul_assoc]
    exact S.mul_mem (S.pow_mem gm _) (j n p hp hx)

theorem Bounded.saturates {d : ℕ} (hd : 0 < d) (hf : Bounded c (detF ^ d)) :
    Saturates c := by
  obtain ⟨_, b, hb, h⟩ := hf
  refine ⟨d*b, Nat.mul_pos hd hb, ?_⟩
  intro n p hp he
  have hh := h n p hp he
  rw [← pow_mul, ← Nat.mul_assoc] at hh
  exact hh

end MCV
