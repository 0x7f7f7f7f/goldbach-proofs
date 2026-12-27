import Conjectures.GaussianBeal.CubesLarge.SieveRow0
import Conjectures.GaussianBeal.CubesLarge.SieveRow1
import Conjectures.GaussianBeal.CubesLarge.SieveRow2
import Conjectures.GaussianBeal.CubesLarge.SieveRow3
import Conjectures.GaussianBeal.CubesLarge.SieveRow4
import Conjectures.GaussianBeal.CubesLarge.SieveRow5
import Conjectures.GaussianBeal.CubesLarge.SieveRow6
import Conjectures.GaussianBeal.CubesLarge.SieveRow7
import Conjectures.GaussianBeal.CubesLarge.SieveRow8
import Conjectures.GaussianBeal.CubesLarge.SieveRow9
import Conjectures.GaussianBeal.CubesLarge.SieveRow10
import Conjectures.GaussianBeal.CubesLarge.SieveRow11
import Conjectures.GaussianBeal.CubesLarge.SieveRow12
import Conjectures.GaussianBeal.CubesLarge.SieveRow13
import Conjectures.GaussianBeal.CubesLarge.SieveRow14
import Conjectures.GaussianBeal.CubesLarge.SieveRow15
import Conjectures.GaussianBeal.CubesLarge.SieveRow16
import Conjectures.GaussianBeal.CubesLarge.SieveRow17
import Conjectures.GaussianBeal.CubesLarge.SieveRow18
import Conjectures.GaussianBeal.CubesLarge.SieveRow19
import Conjectures.GaussianBeal.CubesLarge.SieveRow20
import Conjectures.GaussianBeal.CubesLarge.SieveRow21
import Conjectures.GaussianBeal.CubesLarge.SieveRow22
import Conjectures.GaussianBeal.CubesLarge.SieveRow23
import Conjectures.GaussianBeal.CubesLarge.SieveRow24
import Conjectures.GaussianBeal.CubesLarge.SieveRow25
import Conjectures.GaussianBeal.CubesLarge.SieveRow26
import Conjectures.GaussianBeal.CubesLarge.SieveRow27
import Conjectures.GaussianBeal.CubesLarge.SieveRow28
import Conjectures.GaussianBeal.CubesLarge.SieveRow29
import Conjectures.GaussianBeal.CubesLarge.SieveRow30
import Conjectures.GaussianBeal.CubesLarge.SieveRow31
import Conjectures.GaussianBeal.CubesLarge.SieveRow32
import Conjectures.GaussianBeal.CubesLarge.SieveRow33
import Conjectures.GaussianBeal.CubesLarge.SieveRow34
import Conjectures.GaussianBeal.CubesLarge.SieveRow35

namespace CubesLarge.Scan

def jobs : List Task := j0 ++ j1 ++ j2 ++ j3 ++ j4 ++ j5 ++ j6 ++ j7 ++ j8 ++ j9 ++ j10 ++ j11 ++ j12 ++ j13 ++ j14 ++ j15 ++ j16 ++ j17 ++ j18 ++ j19 ++ j20 ++ j21 ++ j22 ++ j23 ++ j24 ++ j25 ++ j26 ++ j27 ++ j28 ++ j29 ++ j30 ++ j31 ++ j32 ++ j33 ++ j34 ++ j35

theorem allOK : jobs.all run = true := by
  simp only [jobs, List.all_append, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, ok30, ok31, ok32, ok33, ok34, ok35, Bool.and_true]

def possible (r : Nat) : Bool :=
  decide (17 ≤ r) && spanB (fun m => !(r % m == 0)) 2 (r - 2)

theorem poss {r : Nat} (hr : Nat.Prime r) (hr17 : 17 ≤ r) : possible r = true := by
  have clear (n : Nat) (hn : n ≤ r - 2) :
      spanB (fun m => !(r % m == 0)) 2 n = true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [spanB, Bool.and_eq_true]
      refine ⟨?_, ih (by omega)⟩
      have hz : r % (2+n) ≠ 0 := by
        intro he
        rcases (Nat.dvd_prime hr).mp (Nat.dvd_of_mod_eq_zero he) with a|a <;> omega
      simp [hz]
  simp [possible, hr17, clear (r-2) le_rfl]

def cover (r : Nat) : Bool :=
  !possible r || spanB (fun x =>
    decide (2^170 ≤ (x*x)^r) || (jobs.map Prod.fst).contains (r*32+x)) 1 31

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem covered : spanB cover 0 316 = true := by decide +kernel

theorem obtain_task {r x y : Nat} (hr : Nat.Prime r) (hr17 : 17 ≤ r) (hrmax : r < 316)
    (hxy : y ≤ x) (hx : 1 ≤ x) (hn : (x*x+y*y)^r < 2^170) :
    ∃ s t, test r 0 x y s = true ∧ (x % 3 = 0 → y % 3 = 0 → test r 1 x y t = true) := by
  have hx32 : x < 32 := by
    by_contra! hlo
    have h1 : (32 * 32 : Nat) ≤ x*x+y*y := (Nat.mul_le_mul hlo hlo).trans (by omega)
    have h2 : 2^170 ≤ (x*x+y*y)^r :=
      (show 2^170 ≤ (32*32:Nat)^17 by decide).trans
        ((Nat.pow_le_pow_left h1 17).trans (Nat.pow_le_pow_right (by omega) hr17))
    omega
  have hC := readSpan covered (Nat.zero_le r) (by omega)
  simp only [cover, poss hr hr17, Bool.not_true, Bool.false_or] at hC
  have hxC := readSpan hC hx (by omega)
  have hs : (x*x)^r < 2^170 := lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_add_right _ _) r) hn
  simp only [not_le.mpr hs, decide_false, Bool.false_or] at hxC
  obtain ⟨⟨z,s,t⟩,hm,hz⟩ := List.mem_map.mp (List.mem_of_elem_eq_true hxC)
  change z = r * 32 + x at hz
  subst z
  have hT := List.all_eq_true.mp allOK _ hm
  change spanB (fun y => check ((r*32+x)/32) ((r*32+x) % 32) y s t) 0
    ((r*32+x) % 32 + 1) = true at hT
  rw [show (r*32+x)/32 = r by omega, show (r*32+x) % 32 = x by omega] at hT
  have hY := readSpan hT (Nat.zero_le y) (by omega)
  simp only [check, not_le.mpr hn, decide_false, Bool.false_or, Bool.and_eq_true] at hY
  refine ⟨s,t,hY.1,?_⟩
  intro h3 h4
  simpa [h3,h4] using hY.2

end CubesLarge.Scan
