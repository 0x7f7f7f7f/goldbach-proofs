import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Base

noncomputable section
open Finset
open scoped Classical
namespace Depth

variable {r K : ℕ}

private theorem prevCast (S : Finset ℕ) (t : ℕ) :
    ((insert 0 ((S.image (Nat.cast : ℕ → ℝ)).filter (fun s => s < (t:ℝ)))).max'
      (by exact ⟨0,mem_insert_self _ _⟩)) =
    ((S.filter (fun s => s < t)).sup id : ℕ) := by
  let D := insert (0:ℝ) ((S.image (Nat.cast : ℕ → ℝ)).filter (fun s => s < (t:ℝ)))
  have hD : D.Nonempty := ⟨0,mem_insert_self _ _⟩
  refine le_antisymm (max'_le _ _ _ ?_) ?_
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · positivity
    obtain ⟨hy,hlt⟩ := mem_filter.mp hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    exact_mod_cast (show n ≤ (S.filter (fun s => s < t)).sup id from
      le_sup (f := id) (mem_filter.mpr ⟨hn, by exact_mod_cast hlt⟩))
  by_cases h : (S.filter (fun s => s < t)).Nonempty
  · obtain ⟨n,hn,eq⟩ := exists_mem_eq_sup _ h id
    rw [eq,id_eq]
    have hn' := mem_filter.mp hn
    exact le_max' D _ (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image_of_mem _ hn'.1, by exact_mod_cast hn'.2⟩))
  · rw [not_nonempty_iff_eq_empty.mp h,sup_empty]
    simpa using le_max' D 0 (mem_insert_self _ _)

theorem grid (m : (Fin r → ℕ) → ℤ) (Y : Fin r → Fin K → ℕ) :
    let S := (Finset.univ : Finset (Fin r × Fin K)).image (fun u => Y u.1 u.2)
    let prev := fun t => (S.filter (fun s => s < t)).sup id
    layer (val (K:=K) m) (fun u => (Y u.1 u.2 : ℝ)) =
    ((∑ t ∈ S, ((t - prev t : Nat) : Int) *
        m (fun i => (Finset.univ.filter (fun a : Fin K => t ≤ Y i a)).card) : ℤ) : ℝ) := by
  intro S prev
  have himg : univ.image (fun u : Fin r × Fin K => (Y u.1 u.2 : ℝ)) =
      S.image (Nat.cast : ℕ → ℝ) := by simp [S,image_image,Function.comp_def]
  let prevR := fun (T : Finset ℝ) (t:ℝ) => (insert 0 (T.filter (fun s => s < t))).max' (by exact ⟨0, mem_insert_self _ _⟩)
  let G := fun (T : Finset ℝ) => ∑ t ∈ T, (t - prevR T t) *
      (val (K:=K) m (univ.filter (fun u => t ≤ (Y u.1 u.2:ℝ))) : ℝ)
  refine (congrArg G himg).trans ?_
  dsimp only [G]
  rw [sum_image (show Set.InjOn (Nat.cast : ℕ → ℝ) ↑S from Nat.cast_injective.injOn),Int.cast_sum]
  refine sum_congr rfl fun t _ => ?_
  have ht : prev t ≤ t := Finset.sup_le fun b hb => (mem_filter.mp hb).2.le
  simp only [prevR,prevCast, Int.cast_mul,Int.cast_sub,Int.cast_natCast, Nat.cast_sub ht, val, mem_filter, mem_univ,
    true_and,Nat.cast_le]
  rfl

theorem floorDist (p : ℕ) (hp : 2 ≤ p) (n : Fin r → ℕ) (u : Fin r × Fin K) :
    |(((max 1 (n u.1) - 1) / p^u.2.val : ℕ) : ℝ) - coords K p (fun i => n i) u| ≤ 1 := by
  let d := p^u.2.val
  have hd : 0 < d := by dsimp [d]; positivity
  let a := n u.1
  have h : max 1 a - 1 = a - 1 := by omega
  have lo : (a-1) / d * d ≤ a := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hi : a ≤ d * ((a-1) / d + 1) := by have := Nat.lt_mul_div_succ (a-1) hd; omega
  have hd' : 0 < (d:ℝ) := by positivity
  unfold coords
  rw [h, ← Nat.cast_pow]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h' : (a:ℝ) / d ≤ (((a-1)/d : ℕ):ℝ) + 1 := by
      rw [div_le_iff₀ hd',mul_comm]
      exact_mod_cast hi
    change -1 ≤ (((a-1)/d : ℕ):ℝ) - (a:ℝ)/d
    linarith
  · have h' : (((a-1)/d : ℕ):ℝ) ≤ (a:ℝ) / d := (le_div_iff₀ hd').mpr (by exact_mod_cast lo)
    exact (sub_nonpos.mpr h').trans zero_le_one
