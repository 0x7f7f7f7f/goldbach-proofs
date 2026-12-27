import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Reduced
import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Upper

/-! 在单个等差数列上比较余类计数。只要覆盖所有约化模数就能恢复全部原模数。 -/

open Finset
namespace DM02

variable {D M m k d N : ℕ} {A B S : Finset ℕ}

def stretch (M : ℕ) (A : Finset ℕ) := A.image (fun x => M*x)

theorem stretch_subset (ha : A ⊆ Icc 0 (m*k)) (hle : M*(m*k) ≤ N) :
    stretch M A ⊆ Icc 0 N := by
  intro x hx
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
  exact mem_Icc.mpr ⟨Nat.zero_le _,(Nat.mul_le_mul_left M (mem_Icc.mp (ha ha')).2).trans hle⟩

theorem stretch_injective (hM : 0 < M) : Function.Injective (stretch M) :=
  image_injective (fun _ _ h => Nat.eq_of_mul_eq_mul_left hM h)

theorem stretch_fibre (hM : 0 < M) (hd : 1 ≤ d) (j : ℕ) (A : Finset ℕ) :
    (fibre (stretch M A) d j).card =
      ∑ r ∈ range (reduceMod M d), (fibre A (reduceMod M d) r).card *
        (if (M*r) % d = j then 1 else 0) := by
  let q := reduceMod M d
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d M))
    (Nat.gcd_pos_of_pos_left _ hd)
  have hdiv : d ∣ M*q := by
    have h : d.gcd M * q = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    exact h.symm.dvd.trans (mul_dvd_mul_right (Nat.gcd_dvd_right _ _) q)
  let w := fun r : ℕ => if (M*r) % d = j then (1:ℕ) else 0
  have he : (fibre (stretch M A) d j).card = ∑ x ∈ A, w (x % q) := by
    have ht : (fibre (stretch M A) d j).card =
        ∑ x ∈ stretch M A, if x % d = j then (1:ℕ) else 0 := by simp [fibre]
    rw [ht,stretch,sum_image]
    · refine sum_congr rfl fun x _ => ?_
      have hx : (M*(x % q)) % d = (M*x) % d :=
        Nat.ModEq.of_dvd hdiv ((Nat.mod_modEq x q).mul_left' M)
      simp only [w,hx]
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hM h
  rw [he,← sum_fiberwise_of_maps_to (s:=A) (t:=range q) (g:=fun x => x % q)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)) (fun x => w (x % q))]
  refine sum_congr rfl fun r _ => ?_
  change _ = (fibre A q r).card * w r
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2

theorem stretch_same (hM : 0 < M) (hs : ∀ d ∈ Icc 1 D, reduceMod M d ∈ S)
    (h : ∀ q ∈ S, ∀ r ∈ range D, (fibre A q r).card = (fibre B q r).card) :
    Same D (stretch M A) (stretch M B) := by
  intro d hd j _
  rw [stretch_fibre hM (mem_Icc.mp hd).1,stretch_fibre hM (mem_Icc.mp hd).1]
  refine sum_congr rfl fun r hr => ?_
  have hrD : r < D := lt_of_lt_of_le (mem_range.mp hr)
    ((Nat.div_le_self _ _).trans (mem_Icc.mp hd).2)
  rw [h _ (hs _ hd) _ (mem_range.mpr hrD)]

/-- 保留可替换的步长和模数集合。距离上限、表长和计数容量均为整数条件。 -/
theorem stretch_collision (hd : 1 ≤ D) (hM : 0 < M)
    (hs : ∀ d ∈ Icc 1 D, reduceMod M d ∈ S)
    (hsize : (k+1)^(S.card*D) < m^k) (hle : M*(m*k) ≤ N) :
    ∃ A B, Pair D N A B ∧ A.card = B.card ∧ A.card ≤ k := by
  let code : (Fin k → Fin m) → (↥S × Fin D) → Fin (k+1) := fun f i =>
    ⟨(fibre (sample f) i.1.val i.2.val).card, Nat.lt_succ_of_le
      ((card_le_card (filter_subset _ _)).trans (sample_size f).le)⟩
  have hcount : Fintype.card ((↥S × Fin D) → Fin (k+1)) <
      Fintype.card (Fin k → Fin m) := by
    simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using hsize
  obtain ⟨f,g,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcount
  have hpair : Same D (stretch M (sample f)) (stretch M (sample g)) := by
    apply stretch_same hM hs
    intro q hq r hr
    exact congrArg Fin.val (congrFun he (⟨q,hq⟩,⟨r,mem_range.mp hr⟩))
  have hp := cancel_common hd (stretch_subset (sample_interval f) hle)
    (stretch_subset (sample_interval g) hle) ((stretch_injective hM).ne (sample_inj.ne hne)) hpair
  refine ⟨_,_,hp,hp.2.2.2.2.2.card hd,?_⟩
  exact (card_le_card sdiff_subset).trans (card_image_le.trans (sample_size f).le)

end DM02
