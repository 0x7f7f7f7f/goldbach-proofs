import Conjectures.LanglandsBridges.HighestRootCommonFibres.Roots
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Signs

noncomputable section
open scoped Classical
namespace HRC.Fund
open EIC

variable {n : ℕ} {r : L}

def wt (r : L) (i : Fin n) := xi i + r
def Block (n : ℕ) (r : L) : Prop := ∀ j : Fin n, Rt (wt r j)
def Quiet (n : ℕ) (v : L) : Prop := ∀ a b : Fin n, ip v (Aroot a b) = 0

theorem gamma_block (hn : n = 2 ∨ n = 3) (i : Fin n) : Block n (-delta i) := by
  intro j
  simpa only [wt,← sub_eq_add_neg,gamma] using gamma_rt hn i j

theorem wt_sub (r : L) (a b : Fin n) : wt r a - wt r b = Aroot a b := by
  simp only [wt,Aroot,add_sub_add_right_eq_sub]

theorem wt_plus (r : L) (a b : Fin n) : Aroot a b + wt r b = wt r a := by
  rw [← wt_sub r a b,sub_add_cancel]

theorem wt_inj (hn : n = 2 ∨ n = 3) (r : L) : Function.Injective (wt (n := n) r) := by
  intro j i he
  by_contra hn'
  apply rt_ne_zero (Aroot_rt hn hn')
  rw [← wt_sub r j i,he,sub_self]

theorem wt_ip (hn : n = 2 ∨ n = 3) (hr : Block n r) (j l : Fin n) :
    ip (wt r j) (wt r l) = if j = l then 2 else 1 := by
  by_cases h : j = l
  · rw [ite_eq_left h,h,ip_self (hr l)]
  rw [ite_eq_right h,← rt_sub_iff (hr j) (hr l),wt_sub]
  exact Aroot_rt hn h

theorem wt_ar (hn : n = 2 ∨ n = 3) (hr : Block n r) (j a b : Fin n) :
    ip (wt r j) (Aroot a b) =
      (if j = a then 1 else 0) - (if j = b then 1 else 0) := by
  rw [← wt_sub r a b,ip_sub_right,wt_ip hn hr,wt_ip hn hr]
  split_ifs <;> decide

theorem wt_not_ar (hn : n = 2 ∨ n = 3) (hr : Block n r) {a b : Fin n}
    (hab : a ≠ b) (j : Fin n) : wt r j ≠ Aroot a b := by
  intro he
  have h := wt_ar hn hr j a b
  rw [he,ip_self (Aroot_rt hn hab)] at h
  split_ifs at h <;> omega

theorem ar_reverse (a b : Fin n) : -Aroot a b = Aroot b a := neg_sub _ _

def coeff (K : Type) [Field K] (a b : Fin n) := sign K (Aroot a b) (xi b)

theorem coeff_eq (hn : n = 2 ∨ n = 3) {a b : Fin n} (h : a ≠ b)
    (K : Type) [Field K] : coeff K a b = if a < b then 1 else -1 := by
  have hp : ∀ i j : Fin n, i ≠ j → (D (Aroot i j) (xi j) % 2 = 0 ↔ i < j) := by
    rcases hn with rfl|rfl <;> decide +kernel
  simp only [coeff,sign,hp a b h]

theorem coeff_sign (K : Type) [Field K] (r : L) (a b : Fin n) :
    coeff K a b * sign K (Aroot a b) (wt r b) =
      sign K (xi a) r * sign K (xi b) r := by
  rw [wt,sign_add_right,coeff,← mul_assoc,sign_sq,one_mul,Aroot,sign_sub_left]

theorem coeff_sign_neg (hn : n = 2 ∨ n = 3) (K : Type) [Field K] (r : L)
    {a b : Fin n} (hab : a ≠ b) :
    coeff K a b * sign K (Aroot a b) (-wt r a) =
      -(sign K (xi a) r * sign K (xi b) r) := by
  rw [sign_neg_right,← wt_plus r a b,sign_add_right,sign_self K (Aroot_rt hn hab),
    neg_one_mul,mul_neg,coeff_sign]

private theorem few (hn : n = 2 ∨ n = 3) (f : Fin n → ℤ)
    (h : ∀ a b, f a - f b ≤ 1) :
    (∀ a b, f a = f b) ∨
    (∃ a, ∀ j, j ≠ a → f a - f j = 1) ∨
    (∃ a, ∀ j, j ≠ a → f j - f a = 1) := by
  by_contra! hh
  obtain ⟨⟨a,b,hab⟩,hhi,hlo⟩ := hh
  have hne : ∃ a b, f a - f b = 1 := by
    have h1 := h a b
    have h2 := h b a
    rcases lt_or_gt_of_ne hab with he|he
    · exact ⟨b,a,by omega⟩
    · exact ⟨a,b,by omega⟩
  obtain ⟨a,b,hab⟩ := hne
  obtain ⟨c,hc,hc'⟩ := hhi a
  obtain ⟨d,hd,hd'⟩ := hlo b
  have h1 := h c b
  have h2 := h a d
  have h5 := h a c
  have h6 := h d b
  have h3 : f c = f a := by omega
  have h4 : f d = f b := by omega
  have hn1 : a ≠ b := by intro he; rw [he] at hab; omega
  have hn2 : a ≠ d := by intro he; rw [he] at hab; omega
  have hn3 : c ≠ b := by intro he; rw [he] at h3; omega
  have hn4 : c ≠ d := by intro he; rw [he] at h3; omega
  omega

-- Off the subsystem every weight lies in a trivial, natural or dual block.
theorem classify (hn : n = 2 ∨ n = 3) (v : L) (hv : Rt v) :
    (∃ a b : Fin n, a ≠ b ∧ v = Aroot a b) ∨ Quiet n v ∨
    (∃ r, Block n r ∧ ∃ i : Fin n, v = wt r i) ∨
    (∃ r, Block n r ∧ ∃ i : Fin n, v = -wt r i) := by
  by_cases hc : ∃ a b : Fin n, a ≠ b ∧ v = Aroot a b
  · exact Or.inl hc
  right
  push Not at hc
  let f := fun j : Fin n => ip v (xi j)
  have h (a b : Fin n) : f a - f b ≤ 1 := by
    by_cases hab : a = b
    · rw [hab,sub_self]; decide
    have hne : v ≠ -Aroot a b := by rw [ar_reverse]; exact hc b a (Ne.symm hab)
    change ip v (xi a) - ip v (xi b) ≤ 1
    rw [← ip_sub_right,ip_comm]
    exact (ip_bound (Aroot_rt hn hab) hv (hc a b hab) hne).2
  rcases few hn f h with hs|⟨i,hi⟩|⟨i,hi⟩
  · left
    intro a b
    rw [Aroot,ip_sub_right]
    exact sub_eq_zero.mpr (hs a b)
  · right; left
    refine ⟨v - xi i,?_,i,by rw [wt]; abel⟩
    intro j
    by_cases hj : j = i
    · rw [hj,wt,add_sub_cancel]
      exact hv
    have he : wt (v - xi i) j = v - Aroot i j := by unfold wt Aroot; abel
    rw [he,rt_sub_iff hv (Aroot_rt hn (Ne.symm hj)),Aroot,ip_sub_right]
    exact hi j hj
  · right; right
    refine ⟨-v - xi i,?_,i,by rw [wt]; abel⟩
    intro j
    by_cases hj : j = i
    · rw [hj,wt,add_sub_cancel]
      exact rt_neg hv
    have he : wt (-v - xi i) j = -(v - Aroot j i) := by unfold wt Aroot; abel
    rw [he]
    apply rt_neg
    rw [rt_sub_iff hv (Aroot_rt hn hj),Aroot,ip_sub_right]
    exact hi j hj

end HRC.Fund
