import Conjectures.TriangleLogSaving.Pf06Tail.Part39
import Conjectures.TriangleLogSaving.Pf06Tail.Part47

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

def gain (δ : ℝ) (X : ℕ) := L X ^ (δ/2)

theorem gain_top (p : 0 < δ) : Tendsto (gain δ) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp L_top

theorem gain_square (l : 0 < L X) : gain δ X ^ 2 = L X ^ δ := by
  rw [gain,sq,← Real.rpow_add l,add_halves]

structure Window (X : ℕ) (δ : ℝ) : Prop where
  l : 1 ≤ L X
  m : 1 ≤ quota X
  n : 1 ≤ size X
  pos : 1 ≤ gain δ X
  major : (size X:ℝ) ≤ 2 * L X * quota X
  minor : L X * quota X ≤ size X
  many : (size X:ℝ) ≤ 2^cols X (1-δ)
  upper : size X * L X * gain δ X ^ 2 ≤ 2 * (2:ℝ)^cols X (1+δ)
  lower : (2:ℝ)^cols X (1-δ) * gain δ X ^ 2 ≤ size X * L X

theorem window (p : 0 < δ) (q : δ < 1) : ∀ᶠ X : ℕ in atTop, Window X δ := by
  have y : Tendsto (fun X : ℕ => L X ^ (1-δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1-δ)).comp L_top
  filter_upwards [n_scale,eventually_quota,quota_factor,y.eventually (eventually_ge_atTop 2),
    (gain_top p).eventually (eventually_ge_atTop 1)] with X s m u e a
  have h := zero_lt_one.trans_le s.1
  obtain ⟨w,z⟩ := column_bounds s.1 s.2.2 (sub_nonneg.mpr q.le)
  have t := (column_bounds s.1 s.2.2 (by linarith : 0 ≤ 1+δ)).2.le
  change size X * L X ^ (1+δ) ≤ _ at t
  rw [Real.rpow_add h,Real.rpow_one,← gain_square h,← mul_assoc] at t
  change size X * L X ^ (1-δ) < _ at z
  refine ⟨s.1,m.1,s.2.2,a,u,?_,?_,t,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ h).mp (Nat.floor_le (by positivity : 0 ≤ (size X:ℝ)/L X))
  · linarith only [z,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) (size X))]
  · rw [gain_square h]
    apply (mul_le_mul_of_nonneg_right w (Real.rpow_pos_of_pos h δ).le).trans
    change size X * L X ^ (1-δ) * L X ^ δ ≤ _
    rw [mul_assoc,← Real.rpow_add h,sub_add_cancel,Real.rpow_one]

theorem Window.gp (w : Window X δ) : 0 < gain δ X := zero_lt_one.trans_le w.pos

theorem Window.np (w : Window X δ) : (0:ℝ) < size X := by exact_mod_cast w.n

theorem Window.lp (w : Window X δ) : 0 < L X := zero_lt_one.trans_le w.l

end Flow

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

open Broad

def High (g : Table) (X : ℕ) (δ A : ℝ) :=
  (2:ℝ)^cols X (1+δ) * pair g (primes X) (cols X (1+δ)) ≤ A*(size X:ℝ)^2 * gain δ X

def Low (g : Table) (X : ℕ) (δ : ℝ) :=
  (size X:ℝ)^2/32768 ≤ (2:ℝ)^cols X (1-δ) *
    cap (row g (cols X (1-δ))) (primes X) (middle X) * gain δ X

def Endpoints (g : Table) (X : ℕ) (δ A : ℝ) :=
  gain δ X * peak (row g (cols X (1+δ))) (primes X) (cuts X) ≤ 2*A * quota X ∧
    quota X ≤ cap (row g (cols X (1-δ))) (primes X) (middle X)

theorem Window.high (w : Window X δ) (p : 0 ≤ A) (i : High g X δ A) :
    gain δ X * peak (row g (cols X (1+δ))) (primes X) (cuts X) ≤ 2*A * quota X := by
  let k := cols X (1+δ)
  let m := peak (row g k) (primes X) (cuts X)
  have v : 2*(m:ℝ) ≤ pair g (primes X) k := by
    unfold pair m
    exact_mod_cast twice_peak_le_off (row g k) (primes X) (cuts X)
  have b := (mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ 2^k)).trans i
  have u : size X * L X * gain δ X ^ 2 ≤ 2 * (2:ℝ)^k := w.upper
  have s := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) m)
  have n := w.np
  have l := w.lp
  have t := w.gp
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < size X * L X * gain δ X)
  change _ * (_ * (m:ℝ)) ≤ _
  linarith only [s,b,mul_le_mul_of_nonneg_left w.major
    (by positivity : 0 ≤ A*size X*gain δ X)]

theorem Window.low (w : Window X δ) (a : 32768 ≤ gain δ X) (i : Low g X δ) :
    quota X ≤ cap (row g (cols X (1-δ))) (primes X) (middle X) := by
  let k := cols X (1-δ)
  let m := cap (row g k) (primes X) (middle X)
  have v : (size X:ℝ)^2/32768 ≤ (2:ℝ)^k * m * gain δ X := i
  have u : (2:ℝ)^k * gain δ X ^ 2 ≤ size X * L X := w.lower
  have n := w.np
  have l := w.lp
  have t := w.gp
  suffices (quota X:ℝ) ≤ (m:ℝ) by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < size X * L X)
  linarith only [mul_le_mul_of_nonneg_left w.minor n.le,
    mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right v t.le,mul_le_mul_of_nonneg_left a (sq_nonneg (size X:ℝ))]

theorem Window.ends (w : Window X δ) (a : 32768 ≤ gain δ X) (p : 0 ≤ A)
    (i : High g X δ A) (l : Low g X δ) : Endpoints g X δ A :=
  ⟨w.high p i,w.low a l⟩

end Flow

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

open Broad

def Initial (g : Table) (X r : ℕ) (B : ℝ) :=
  (2:ℝ)^r * pair g (primes X) r ≤ B*(size X:ℝ)^2 ∧
    size X ≤ 128 * cap (row g r) (primes X) (middle X)

def Keeps (g : Table) (r : ℕ) :=
  ∀ n : ℕ, ∀ j < r, g n j = primeTable n j

theorem Keeps.row_eq (y : Keeps g r) : row g r = row primeTable r :=
  funext fun n => funext fun j => y n _ j.isLt

theorem initial (h : Seed B X r) (y : Keeps g r) : Initial g X r B := by
  unfold Initial pair
  rw [y.row_eq]
  refine ⟨le_trans ?_ h.2,h.1.2.1⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold collisions
  rw [edges_diag]
  exact Nat.cast_le.mpr (by omega)

theorem level_small (b : ℝ) : ∀ᶠ X : ℕ in atTop, Broad.level b X ≤ cols X 0 := by
  filter_upwards [F_top.eventually (eventually_ge_atTop 1),
    F_top.eventually (eventually_ge_atTop (log b))] with X i j
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  rw [zero_mul,add_zero]
  linarith only [j,log_nonneg i]

def Start (X r : ℕ) (δ B : ℝ) :=
  Window X δ ∧ 32768 ≤ gain δ X ∧ r ≤ cols X (1-δ) ∧ cols X (1-δ) ≤ cols X (1+δ) ∧
    ∀ g : Table, Keeps g r → Initial g X r B

def Supply (b B : ℝ) :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ X : ℕ in atTop, Start X (Broad.level b X) δ B

theorem supply : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ Supply b B := by
  obtain ⟨b,B,p,q,v⟩ := seeds
  refine ⟨b,B,p,q,fun δ d u => ?_⟩
  filter_upwards [v,level_small b,window d u,(gain_top d).eventually (eventually_ge_atTop 32768),
    F_top.eventually (eventually_ge_atTop 0)] with X e s w a f
  exact ⟨w,a,s.trans (columns_mono f (by linarith)),columns_mono f (by linarith),
    fun _ y => initial (e _ le_rfl) y⟩

theorem first (s : Start X r δ B) (h : Keeps g r) :
    (size X:ℝ)^2/32768 ≤ 2^r *
      mixed g (lo (primes X) (middle X)) (hi (primes X) (middle X)) r
        (ratio (cols X (1-δ)) r) :=
  starting g _ _ _ s.1.many (s.2.2.2.2 g h).2

end Flow

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

open Broad

def Charges (g : Table) (X r : ℕ) (δ : ℝ) :=
  driftSum g (primes X) r (cols X (1+δ)) ≤ (size X:ℝ)^2 * gain δ X ∧
  -((size X:ℝ)^2/65536) ≤ shiftSum g (lo (primes X) (middle X))
    (hi (primes X) (middle X)) r (cols X (1-δ))

theorem charges_high (s : Start X r δ B) (p : 0 ≤ B) (h : Keeps g r) (e : Charges g X r δ) :
    High g X δ (B+1) := by
  have y := s.2.2.2.2 g h
  unfold High
  rw [drift_total _ _ (s.2.2.1.trans s.2.2.2.1)]
  exact (add_le_add y.1 e.1).trans (by
    linarith only [mul_le_mul_of_nonneg_left s.1.pos
      (by positivity : 0 ≤ B*(size X:ℝ)^2)])

theorem charges_low (s : Start X r δ B) (h : Keeps g r) (e : Charges g X r δ) :
    Low g X δ := by
  have y := s.2.2.2.2 g h
  have m := cap_bound g (primes X) (middle X) s.2.2.1 s.1.many y.2
  change (size X:ℝ)^2/32768 + _ ≤ _ at m
  have v : (size X:ℝ)^2/65536 ≤ (2:ℝ)^cols X (1-δ) *
      cap (row g (cols X (1-δ))) (primes X) (middle X) := by
    linarith only [m,e.2]
  unfold Low
  apply le_trans _ (mul_le_mul_of_nonneg_right v s.1.gp.le)
  linarith only [mul_le_mul_of_nonneg_left s.2.1 (sq_nonneg (size X:ℝ)),sq_nonneg (size X:ℝ)]

theorem charges_end (s : Start X r δ B) (p : 0 ≤ B) (h : Keeps g r) (e : Charges g X r δ) :
    Endpoints g X δ (B+1) :=
  s.1.ends s.2.1 (by positivity) (charges_high s p h e) (charges_low s h e)

theorem prime_keeps (r : ℕ) : Keeps primeTable r := fun _ _ _ => rfl

theorem target_of_ends (A : ℝ)
    (e : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ X : ℕ in atTop, Endpoints primeTable X δ A) :
    Target := by
  apply target_iff.mpr
  intro δ p q
  have y := e δ p q
  refine ⟨fun ε v => ?_,1,zero_lt_one,?_⟩
  · filter_upwards [y,eventually_quota,(gain_top p).eventually (eventually_gt_atTop (2*A/ε)),
      window p q] with X a m g w
    apply lt_of_mul_lt_mul_left _ w.gp.le
    apply lt_of_le_of_lt a.1
    have u : (0:ℝ) < quota X := by exact_mod_cast m.1
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ v).mp g) u]
  filter_upwards [y] with X a
  rw [one_mul]
  exact Nat.cast_le.mpr (a.2.trans (le_sup (f := cap (row primeTable (cols X (1-δ))) (primes X))
    (middle_mem X)))

theorem charges_reduce :
    ∃ b : ℝ, 0 < b ∧
      ((∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ X : ℕ in atTop,
        Charges primeTable X (Broad.level b X) δ) → Target) := by
  obtain ⟨b,B,p,q,s⟩ := supply
  refine ⟨b,p,fun h => target_of_ends (B+1) ?_⟩
  intro δ d u
  filter_upwards [h δ d u,s δ d u] with X a w
  exact charges_end w q.le (prime_keeps _) a

end Flow

end
end GoldbachResearchTail.PF06.Balance
