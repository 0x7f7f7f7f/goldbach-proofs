import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Corr
import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Fill

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

structure Code (N q : ℕ) (w G : Seq) (U : Finset ℕ) where
  A : Bool → Finset ℕ
  sub : ∀ p, A p ⊆ Icc 1 N
  count : ∀ p, (A p).card*q = N
  exact_on : ∀ k ∈ U, C (value q (A false)) N k = C (value q (A true)) N k
  close : ∀ p, ∀ x ≤ N,
    |mass (value q (A p)) x - mass (dir N w p) x - mass G x| ≤ 2000*q

variable {N q W J n b a : ℕ} {T U : Finset ℕ} {d H f G w : Seq}

lemma encode (hd : Long N q W b a G d T) (he : Short N q w (diff W J H))
    (hne : N % 2 = 0) (hq : 3 ≤ q) (hb : b ≤ 1) (hn : 100 ≤ n)
    (hsz : N = (2*n+b)*q) (hN : N = J+W)
    (hh : ∀ y ∈ Icc 1 J, H y ≠ 0 → Disjoint U (touch N W T y))
    (hu : U ⊆ range N) (hw : mass w N = 0) : Nonempty (Code N q w G U) := by
  let e := diff W J H
  obtain ⟨f,hf,hbit,hfm,hfc⟩ := fill_both hd he hne hq hb hn hsz
  let A (p : Bool) := (Icc 1 N).filter fun i => f i+d i+dir N e p i = 1
  have ha (p : Bool) (i : ℕ) (hi : i ∈ Icc 1 N) :
      value q (A p) i = table N q f d e p i := by
    rcases hbit p i hi with h|h <;> change f i + d i + dir N e p i = _ at h <;>
      simp [value,A,table,h,hi]
  have hm (p : Bool) (x : ℕ) (hx : x ≤ N) :
      mass (value q (A p)) x =
        (q:ℝ)*(mass f x+mass d x+mass (dir N e p) x) - x := by
    rw [mass_congr (ha p) hx]
    unfold table mass
    rw [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_add_distrib]
    simp
  refine ⟨⟨A,fun p => filter_subset _ _,?_,?_,?_⟩⟩
  · intro p
    have hd' : mass (dir N e p) N = 0 := by
      cases p
      · exact he.bal
      · exact (mass_rev e N).trans he.bal
    have hc : ((A p).card:ℝ) = mass f N+mass d N+mass (dir N e p) N := by
      unfold A mass
      rw [← sum_boole,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rcases hbit p i hi with h|h <;> change f i + d i + dir N e p i = _ at h <;> simp [h]
    rw [hfm,hd.bal,hd',add_zero] at hc
    have hh : (A p).card = 2*n+b := by exact_mod_cast hc
    rw [hh,← hsz]
  · intro k hk
    rw [C_congr (ha false),C_congr (ha true)]
    exact corr_eq hN hf hd.zero hd.bound hh hk (mem_range.mp (hu hk)) q
  · intro p x hx
    rw [hm p x hx]
    have h₁ := abs_le.mp (hfc x hx)
    have h₂ := abs_le.mp (hd.close x hx)
    have h₃ := abs_le.mp (close_dir he.close he.bal hw p x hx)
    change -(4*(q:ℝ)) ≤ (q:ℝ)*mass (dir N e p) x - mass (dir N w p) x ∧
      (q:ℝ)*mass (dir N e p) x - mass (dir N w p) x ≤ 4*q at h₃
    rw [abs_le]; constructor <;> linarith only [h₁,h₂,h₃,Nat.cast_nonneg (α := ℝ) q]

end
end GS03
