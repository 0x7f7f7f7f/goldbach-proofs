import Conjectures.GaussianBeal.QuinticSevenGap.Hits

namespace QSG

theorem crt_id (n : Nat) : crt (n % 9) (n % 13) = n % 117 := by
  have h : 91*(n % 9) + 27*(n % 13) + 117*(7*(n/9) + 3*(n/13)) = n + 117*n := by
    have h9 := Nat.mod_add_div n 9
    have h13 := Nat.mod_add_div n 13
    omega
  have r := congrArg (· % 117) h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at r
  exact r

theorem one_sound {x y a b i j : Nat} (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j))
    (ok : checkOne x y a b = true) :
    blocked x y (a + 117*i) (b + 117*j) = true := by
  have h1 := screen1_hit hi hj surv
  simp only [checkOne,Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with hz | ok
  · rw [hz,Nat.zero_testBit] at h1
    cases h1
  have h2 := screen2_hit hi hj surv h1
  rcases ok with hz | ok
  · rw [hz,Nat.zero_testBit] at h2
    cases h2
  apply checkPoint_sound hi surv
  have hs := sparse_sound (show 420*j+i < 2 ^ 17 by omega) h2 ok
  rw [Nat.zero_add] at hs
  exact hs

theorem spot_sound {x y u v : Nat} (hu : u < 26615) (hv : v < 26615)
    (h9 : (u % 9, v % 9) ∈ l9 x y) (h13 : (u % 13, v % 13) ∈ l13 x y)
    (surv : G33.Survive x y 7 u v) (ok : spot x y = true) :
    blocked x y u v = true := by
  simp only [spot,List.all_eq_true] at ok
  have h := ok _ h9 _ h13
  change checkOne x y (crt (u % 9) (u % 13)) (crt (v % 9) (v % 13)) = true at h
  rw [crt_id u, crt_id v] at h
  have he : G33.Survive x y 7 (u % 117 + 117*(u/117)) (v % 117 + 117*(v/117)) := by
    rwa [Nat.mod_add_div, Nat.mod_add_div]
  have r := one_sound (show u / 117 < 228 by omega) (show v / 117 < 228 by omega) he h
  rwa [Nat.mod_add_div,Nat.mod_add_div] at r

end QSG
