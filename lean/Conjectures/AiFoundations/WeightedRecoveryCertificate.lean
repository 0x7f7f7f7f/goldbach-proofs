import Mathlib

/-!
把候选方案排除的重叠事件配给一批必然冲突的可接受点。
每个点可用的总额度不超过自己的质量，每个事件可拆分给多个点。
由此得到任意竞争方案的失败率下界，分配比例为一时证得原方案最优。
-/
noncomputable section
namespace ContrastCharge

open Finset
open scoped Classical

variable {W I : Type} [Fintype W] [Fintype I]
variable {w : W → ℝ} {good other : W → Prop} {cover : I → W → Prop}
variable {flow : I → W → ℝ} {a : ℝ}

def mass (w : W → ℝ) (P : W → Prop) := ∑ x, if P x then w x else 0

def used (cover : I → W → Prop) (good other : W → Prop) (i : I) :=
  ∃ x, ¬good x ∧ other x ∧ cover i x

theorem saved (pos : ∀ x, 0 ≤ w x)
    (h : ∀ x, ¬good x → ∃ i, cover i x) (other : W → Prop) :
    mass w (fun x => ¬good x ∧ other x) ≤
      ∑ i, if used cover good other i then mass w (cover i) else 0 := by
  have split (i : I) :
      (if used cover good other i then mass w (cover i) else 0) =
      ∑ x, if used cover good other i ∧ cover i x then w x else 0 := by
    by_cases e : used cover good other i <;> simp [e,mass]
  simp_rw [split]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have nn (i : I) (_ : i ∈ univ) :
      0 ≤ if used cover good other i ∧ cover i x then w x else 0 := by
    split
    · exact pos x
    exact le_rfl
  split
  · rename_i hx
    obtain ⟨i,hi⟩ := h x hx.1
    have b : used cover good other i := ⟨x,hx.1,hx.2,hi⟩
    simpa only [ite_eq_left (And.intro b hi)] using single_le_sum nn (mem_univ i)
  exact sum_nonneg nn

theorem paid (nonneg : ∀ i y, 0 ≤ flow i y)
    (cap : ∀ y, ∑ i, flow i y ≤ w y)
    (demand : ∀ i, a*mass w (cover i) ≤ ∑ y, flow i y)
    (conflict : ∀ i y, 0 < flow i y → good y ∧ ∀ x, cover i x → other x → ¬other y) :
    a*(∑ i, if used cover good other i then mass w (cover i) else 0) ≤
      mass w (fun y => good y ∧ ¬other y) := by
  let f := fun i y => if used cover good other i then flow i y else 0
  refine le_trans (b := ∑ i, ∑ y, f i y) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : used cover good other i
    · simpa [f,h] using demand i
    simp [f,h]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  split
  · refine le_trans (sum_le_sum fun i _ => ?_) (cap y)
    unfold f
    split
    · exact le_rfl
    exact nonneg i y
  rename_i bad
  refine sum_nonpos fun i _ => ?_
  unfold f
  split
  · rename_i hu
    by_contra! hn
    obtain ⟨x,_,ho,hc⟩ := hu
    exact bad ⟨(conflict i y hn).1,(conflict i y hn).2 x hc ho⟩
  exact le_rfl

/-- 只要冲突点能支付被排除事件质量的 a 倍，任何竞争方案都至少损失原损失的 a 倍。 -/
theorem guarantee (ha : 0 ≤ a) (le : a ≤ 1) (pos : ∀ x, 0 ≤ w x)
    (h : ∀ x, ¬good x → ∃ i, cover i x)
    (nonneg : ∀ i y, 0 ≤ flow i y)
    (cap : ∀ y, ∑ i, flow i y ≤ w y)
    (demand : ∀ i, a*mass w (cover i) ≤ ∑ y, flow i y)
    (conflict : ∀ i y, 0 < flow i y → good y ∧ ∀ x, cover i x → other x → ¬other y) :
    a*mass w (fun x => ¬good x) ≤ mass w (fun x => ¬other x) := by
  have main := (mul_le_mul_of_nonneg_left (saved pos h other) ha).trans
    (paid nonneg cap demand conflict)
  suffices e : a*mass w (fun x => ¬good x) - a*mass w (fun x => ¬good x ∧ other x) ≤
      mass w (fun x => ¬other x) - mass w (fun x => good x ∧ ¬other x) by linarith
  unfold mass
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases g : good x <;> by_cases o : other x <;>
    simp [g,o,mul_le_of_le_one_left (pos x) le]

/-- 足额分配直接得到最优性上界。 -/
theorem optimal (pos : ∀ x, 0 ≤ w x)
    (h : ∀ x, ¬good x → ∃ i, cover i x)
    (nonneg : ∀ i y, 0 ≤ flow i y)
    (cap : ∀ y, ∑ i, flow i y ≤ w y)
    (demand : ∀ i, mass w (cover i) ≤ ∑ y, flow i y)
    (conflict : ∀ i y, 0 < flow i y → good y ∧ ∀ x, cover i x → other x → ¬other y) :
    mass w (fun x => ¬good x) ≤ mass w (fun x => ¬other x) := by
  simpa only [one_mul] using guarantee zero_le_one le_rfl pos h nonneg cap
    (by simpa only [one_mul] using demand) conflict

end ContrastCharge
end

theorem Conjectures.AiFoundations.WeightedRecoveryCertificate : (by
  classical
  exact
    ∀ (W I : Type) [Fintype W] [Fintype I] (w : W → ℝ)
      (good other : W → Prop) (cover : I → W → Prop) (flow : I → W → ℝ) (a : ℝ),
    let mass := fun (P : W → Prop) => ∑ x, if P x then w x else 0
    0 ≤ a → a ≤ 1 → (∀ x, 0 ≤ w x) →
    (∀ x, ¬good x → ∃ i, cover i x) →
    (∀ i y, 0 ≤ flow i y) → (∀ y, ∑ i, flow i y ≤ w y) →
    (∀ i, a*mass (cover i) ≤ ∑ y, flow i y) →
    (∀ i y, 0 < flow i y → good y ∧ ∀ x, cover i x → other x → ¬other y) →
    a*mass (fun x => ¬good x) ≤ mass (fun x => ¬other x)) := by
  intro W I iW iI w good other cover flow a
  exact ContrastCharge.guarantee (w := w) (good := good) (other := other)
    (cover := cover) (flow := flow) (a := a)
