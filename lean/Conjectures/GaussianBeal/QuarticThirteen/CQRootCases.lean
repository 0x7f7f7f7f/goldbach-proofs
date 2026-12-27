import Conjectures.GaussianBeal.QuarticThirteen.CQRootBase
namespace QuarticOdd.Root

variable {k : ℕ} {c p q r s t n m : G} {f : Form}
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def factors3 : List G :=
  [⟨1,0⟩, ⟨0,1⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨3,0⟩, ⟨0,3⟩, ⟨-3,0⟩, ⟨0,-3⟩]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem factors3_complete (t : G) (ht : t ∣ 3) : t ∈ factors3 := by
  obtain ⟨u, hu⟩ := ht
  have hn : t.norm * u.norm = 9 := by
    rw [← Zsqrtd.norm_mul, ← hu]
    decide
  have hnp := GaussianInt.norm_nonneg t
  have hup := GaussianInt.norm_nonneg u
  have hupos : 1 ≤ u.norm := by
    by_contra! h
    have : u.norm = 0 := by omega
    rw [this, mul_zero] at hn
    omega
  have hle : t.norm ≤ 9 := by nlinarith
  obtain ⟨a,b⟩ := t
  let v := u.norm
  have hv : (a*a - (-1)*b*b)*v = 9 := hn
  change a*a - (-1)*b*b ≤ 9 at hle
  have ha : -3 ≤ a := by nlinarith [sq_nonneg b]
  have hb : a ≤ 3 := by nlinarith [sq_nonneg b]
  have hc : -3 ≤ b := by nlinarith [sq_nonneg a]
  have hd : b ≤ 3 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;>
    first | decide | (norm_num at hv <;> omega)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def units : List G := [⟨1,0⟩,⟨0,1⟩,⟨-1,0⟩,⟨0,-1⟩]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem units_cover {u : G} (h : u ∣ 1) : u ∈ units := by
  have v := factors3_complete u (h.trans (one_dvd 3))
  have le := normDvd (show (1:G) ≠ 0 by decide) h
  simp only [factors3,List.mem_cons,List.not_mem_nil] at v
  rcases v with h|h|h|h|h|h|h|h|h <;> first | contradiction | (subst u;first | decide | revert le;decide)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem prime_three : Prime (3:G) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def allT (k : ℕ) (n m : G) (l : ℕ) : List G :=
  (units.map fun u => n^k*u) ++
  if l=0 then [] else (factors3.map fun u => (⟨(m^k*u).re / 3, (m^k*u).im / 3⟩ : G))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def div3 (x : G) : G := ⟨x.re/3,x.im/3⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem mulThree (x : G) : div3 (3*x) = x := by
  apply Zsqrtd.ext <;> norm_num [div3,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem allT_cover {l : ℕ} (hc : c≠0) (h : Hit k c f p q) (hw : IsCoprime r s)
    (hv : V f r s = 0) (ht : t=p*s-q*r)
    (hn : n ∣ c) (cn : IsCoprime (3*H f r s) n)
    (hm : m ∣ c) (cm : IsCoprime (H f r s) m) (hmn : m=n*3^l)
    (d : c ∣ m * H f r s ^ 16) :
    t ∈ allT k n m l := by
  obtain ⟨d0,c0⟩ := tDvd h hw hv ht
  have d1 := tLower h hv ht hn cn
  have d2 : t ∣ m^k := by
    have a := d0.trans (pow_dvd_pow_of_dvd d k)
    rw [mul_pow] at a
    exact c0.symm.pow_right.pow_right.dvd_of_dvd_mul_right a
  have firstcase : t ∣ n^k → t ∈ allT k n m l := by
    intro td
    have nn : n≠0 := ne_zero_of_dvd_ne_zero hc hn
    obtain ⟨u,hu⟩ := d1
    rw [hu] at td
    have ud : u ∣ 1 := (mul_dvd_mul_iff_left (pow_ne_zero k nn)).mp (by simpa only [mul_one] using td)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨u,units_cover ud,hu.symm⟩)
  by_cases hl : l=0
  · apply firstcase
    simpa only [hmn,hl,pow_zero,mul_one] using d2
  by_cases hd : (3:G) ∣ t
  · obtain ⟨u,hu⟩ := tUpper h hv ht hm cm hd
    have mn : m≠0 := ne_zero_of_dvd_ne_zero hc hm
    have ud : u ∣ 3 := (mul_dvd_mul_iff_left (pow_ne_zero k mn)).mp (by
      rw [←hu,mul_comm _ (3:G)]
      exact mul_dvd_mul_left _ d2)
    unfold allT
    rw [if_neg hl]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨u,factors3_complete u ud,?_⟩)
    change div3 (m^k*u) = t
    rw [←hu,mulThree]
  · apply firstcase
    rw [hmn,mul_pow] at d2
    exact (prime_three.coprime_iff_not_dvd.mpr hd).symm.pow_right.pow_right.dvd_of_dvd_mul_right d2
end QuarticOdd.Root
