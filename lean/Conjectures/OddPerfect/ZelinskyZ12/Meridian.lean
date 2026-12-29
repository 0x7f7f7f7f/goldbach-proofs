import Conjectures.OddPerfect.ZelinskyZ12.Second

-- SPDX-License-Identifier: Apache-2.0

/-!
# A candidate separator for the square of the half difference

Take one Newton step starting at the difference between the half sum
and the smaller root's asymptotic bound. Reject only after checking two
strict inequalities. The original test covers the other cases.
-/

namespace Zed12.Meridian
open Second
noncomputable section

def point (d T y s : ℕ) :=
  let J := Nat.sub (Nat.mul s s)
    (Nat.div (Nat.sub (Nat.mul (Nat.add T T) s) (Nat.add T 3)) d)
  let r := Nat.sub s (Nat.div T d)
  let a := Nat.div (Nat.add r (Nat.div J r)) 2
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (Half.check 3 d T y s) true
       (Nat.ble (Nat.add J 1) (Nat.mul (Nat.add a 1) (Nat.add a 1))))
    (Half.check 3 d T y s)
    (Nat.ble J (Nat.mul a a))

theorem between (k a : ℕ) :
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false true
        (Nat.ble (Nat.add (k*k) 1) (Nat.mul (Nat.add a 1) (Nat.add a 1))))
      false (Nat.ble (k*k) (Nat.mul a a)) = false := by
  by_cases h : k ≤ a
  · have ht : Nat.ble (k*k) (Nat.mul a a) = true := Nat.ble_eq.mpr (Nat.mul_le_mul h h)
    rw [ht]
  · have ht : Nat.ble (Nat.add (k*k) 1) (Nat.mul (Nat.add a 1) (Nat.add a 1)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      have ha : a+1 ≤ k := Nat.lt_of_not_ge h
      exact (Nat.not_succ_le_self _ ((Nat.ble_eq.mp hh).trans (Nat.mul_le_mul ha ha)))
    rw [ht]
    cases Nat.ble (k*k) (Nat.mul a a) <;> rfl

theorem point_false {d T P R y z w s : ℕ} (h : Half.Pair d T P R z w s)
    (hy : y < z) (py : y.Prime) (pz : z.Prime) (pw : w.Prime) :
    point d T y s = false := by
  let r := s - T/d
  let J := s*s-((T+T)*s-(T+3))/d
  let a := (r+J/r)/2
  change Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (Half.check 3 d T y s) true
       (Nat.ble (J+1) ((a+1)*(a+1))))
    (Half.check 3 d T y s) (Nat.ble J (a*a)) = false
  rw [Half.check_false h 3 hy py pz pw, show J = (s-z)*(s-z) from h.delta]
  exact between _ _

theorem bypass (test : ℕ → Bool) (m : ℕ)
    (h : Bool.rec (motive := fun _ => Bool) (Newton.visit 1 0 Fermat.loc16384 test 600 m)
        true (Nat.beq m 0) = true) :
    Newton.visit 1 0 Fermat.loc16384 test 600 m = true := by
  cases he : Nat.beq m 0 with
  | false => rw [he] at h; exact h
  | true => rw [Nat.beq_eq.mp he]; rfl

def narrow (f : ℕ → ℕ → ℕ → ℕ) (l n common y : ℕ) :=
  let e := Nat.sub y 1431699456
  let r := Nat.mod common e
  let b := Nat.div (Nat.div l 12298579985273978880) (Nat.mul y (Nat.sub y 1))
  let x := Nat.add (Nat.mul (Nat.sub b 1) e) r
  let T := Nat.mul 4295098368 (Nat.sub y 1)
  let d := Nat.mul e 3
  let m := f n e x
  Bool.rec (motive := fun _ => Bool) (Newton.visit 1 0 Fermat.loc16384 (fun j => point d T y (Nat.add x (Nat.mul e j))) 600
        m) true (Nat.beq m 0)

def way (f : ℕ → ℕ → ℕ → ℕ) (l n common y : ℕ) :=
  Bool.or (Nat.ble 2 (Nat.gcd y bulk10))
    (Bool.or (Nat.ble 2 (Nat.gcd y bulk16))
      (Bool.or (Nat.ble 2 (Nat.gcd (Nat.sub y 1431699456) 2049763330878996480))
        (narrow f l n common y)))

set_option maxRecDepth 16000 in
theorem narrow_spec {common l h n a y z w N : ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (hf : Half.Window 17 257 65539 1431699456 1 f)
    (ht : 1431699456 < a ∧ 12298579985273978880*(4295098368*4295098368) ≤ l ∧
      3 ≤ n ∧ h ≤ l + 12298579985273978880*(a*(a-1))*(n-3))
    (H : Frame 17 257 65539 y z w) (hl : l ≤ rad8 17 257 65539 y z w)
    (hh : rad8 17 257 65539 y z w ≤ h) (ha : a ≤ y)
    (hdv : y - 1431699456 ∣ N)
    (hq : 4099526661757992960*common ≡ 2049763330878996481 [MOD JointSum.remove N 4099526661757992960])
    (hc : way f l n common y = true) : False := by
  obtain ⟨h₀,h₁,hn,hw⟩ := ht
  let e := y-1431699456
  have he : 0 < e := by omega
  have hy : y = 1431699456+e := by omega
  obtain ⟨s,hp⟩ := H.half
  have hd : gap (A5 17 257 65539) (C5 17 257 65539) y = e*3 := by
    have hj : gap (A5 17 257 65539) (C5 17 257 65539) y + 4295098368 = 3*y :=
      H.gap_formula
    omega
  rw [hd] at hp
  obtain ⟨hm,hg⟩ := shift hp hy
  have ho := H.sixth.odd
  rw [Nat.odd_iff] at ho
  have ho' : e % 2 = 1 := by omega
  have H₁ := prime_gcd10 H.sixth.prime (by omega)
  have H₂ := prime_gcd16 H.sixth.prime (by omega)
  unfold way at hc
  change Nat.gcd (Nat.sub y 1431699456) 2049763330878996480 = 1 at hg
  rw [H₁,H₂,hg] at hc
  rw [show Nat.ble 2 1 = false by rfl, Bool.false_or, Bool.false_or, Bool.false_or] at hc
  unfold narrow at hc
  replace hc := bypass _ _ hc
  have hdv' := trim hdv ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho')).mul_right
      (show e.Coprime 2049763330878996480 from hg))
  have hr := (Nat.mod_lt common he).le
  let r := Nat.mod common e
  have hmr : 4099526661757992960*r ≡ 2049763330878996481 [MOD e] :=
    ((Nat.mod_modEq common e).mul_left _).trans (hq.of_dvd hdv')
  have hgs : s ≡ r [MOD e] := Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho')).mul_right
      (show e.Coprime 2049763330878996480 from hg)) (hm.trans hmr.symm)
  let V := 12298579985273978880*(y*(y-1))
  have hv : 0 < V := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  have hvl : V ≤ l := by
    have hy' : 3*y < 3*4295098368 := H.sixth.hi
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))).trans h₁
  have hw' : h ≤ l + V*(n-3) := hw.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (by omega)))) _)
  let u := (1431699455*y)*(4295098368*(y-1)+3)
  have hu : u ≤ V := by
    have hh' : 4295098368*(y-1)+3 ≤ 8590196736*(y-1) := by omega
    exact (Nat.mul_le_mul_left (1431699455*y) hh').trans_eq (by unfold V; ring)
  have hs : V*s = e*rad8 17 257 65539 y z w + u := by
    have he' : e*3*rad8 17 257 65539 y z w + 4295098365*y*(4295098368*(y-1)+3) =
      4295098365*y*(4295098368*(y-1)+4295098368*(y-1))*s := hp.linear
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    unfold V u
    linear_combination -he'
  obtain ⟨j,hj,hs'⟩ := window he hv hvl hn hw' hl hh hu hs hgs hr
  unfold V at hs'
  rw [← Nat.div_div_eq_div_mul] at hs'
  have ht' := hp.half
  rw [hs'] at ht'
  have hb := hf H (e := e) (by omega) ho' hj ht'
  rw [show j = 1*j+0 by omega] at hb
  have hd' : point (e*3) (C5 17 257 65539*(y-1)) y
      ((l / 12298579985273978880 / (y*(y-1))-1)*e + r + e*j) = true :=
    Newton.visit_spec (i := j) (b := 1) (s := 0) (by decide) hc hb
  rw [← hs',point_false hp H.yz H.sixth.prime H.lastPair.pz H.lastPair.pw] at hd'
  exact Bool.false_ne_true hd'

def fastRow (f : ℕ → ℕ → ℕ → ℕ) (l n common y : ℕ) :=
  disjoin (Nat.ble 2 (Nat.gcd y bulk10)) (Nat.ble 2 (Nat.gcd y bulk16))
    (Nat.ble 2 (Nat.gcd (Nat.sub y 1431699456) 2049763330878996480))
    (narrow f l n common y)

theorem fastRow_eq (f : ℕ → ℕ → ℕ → ℕ) (l n common : ℕ) :
    fastRow f l n common = way f l n common := by
  funext j
  exact disjoin_eq _ _ _ _

/- In the loop the two Newton formulae are expanded, then 64 instances
   of the six residues are arranged into three fixed levels. All three levels
   agree with the general scan by arithmetic on the indices. -/
def center (d T y s : ℕ) :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (Half.check 3 d T y s) true
       (Nat.ble (Nat.add (Nat.sub (Nat.mul s s)
    (Nat.div (Nat.sub (Nat.mul (Nat.add T T) s) (Nat.add T 3)) d)) 1) (Nat.mul (Nat.add (Nat.div (Nat.add (Nat.sub s (Nat.div T d)) (Nat.div (Nat.sub (Nat.mul s s)
    (Nat.div (Nat.sub (Nat.mul (Nat.add T T) s) (Nat.add T 3)) d)) (Nat.sub s (Nat.div T d)))) 2) 1) (Nat.add (Nat.div (Nat.add (Nat.sub s (Nat.div T d)) (Nat.div (Nat.sub (Nat.mul s s)
    (Nat.div (Nat.sub (Nat.mul (Nat.add T T) s) (Nat.add T 3)) d)) (Nat.sub s (Nat.div T d)))) 2) 1))))
    (Half.check 3 d T y s)
    (Nat.ble (Nat.sub (Nat.mul s s)
    (Nat.div (Nat.sub (Nat.mul (Nat.add T T) s) (Nat.add T 3)) d)) (Nat.mul (Nat.div (Nat.add (Nat.sub s (Nat.div T d)) (Nat.div (Nat.sub (Nat.mul s s)
    (Nat.div (Nat.sub (Nat.mul (Nat.add T T) s) (Nat.add T 3)) d)) (Nat.sub s (Nat.div T d)))) 2) (Nat.div (Nat.add (Nat.sub s (Nat.div T d)) (Nat.div (Nat.sub (Nat.mul s s)
    (Nat.div (Nat.sub (Nat.mul (Nat.add T T) s) (Nat.add T 3)) d)) (Nat.sub s (Nat.div T d)))) 2)))

def sweep (f : ℕ → ℕ → ℕ → ℕ) (l n common y : ℕ) :=
  Bool.rec (motive := fun _ => Bool) (Newton.visit 1 0 Fermat.loc16384 (fun j => center (Nat.mul (Nat.sub y 1431699456) 3) (Nat.mul 4295098368 (Nat.sub y 1)) y (Nat.add (Nat.add (Nat.mul (Nat.sub (Nat.div (Nat.div l 12298579985273978880) (Nat.mul y (Nat.sub y 1))) 1) (Nat.sub y 1431699456)) (Nat.mod common (Nat.sub y 1431699456))) (Nat.mul (Nat.sub y 1431699456) j))) 600
        (f n (Nat.sub y 1431699456) (Nat.add (Nat.mul (Nat.sub (Nat.div (Nat.div l 12298579985273978880) (Nat.mul y (Nat.sub y 1))) 1) (Nat.sub y 1431699456)) (Nat.mod common (Nat.sub y 1431699456))))) true (Nat.beq (f n (Nat.sub y 1431699456) (Nat.add (Nat.mul (Nat.sub (Nat.div (Nat.div l 12298579985273978880) (Nat.mul y (Nat.sub y 1))) 1) (Nat.sub y 1431699456)) (Nat.mod common (Nat.sub y 1431699456)))) 0)

def probe (f : ℕ → ℕ → ℕ → ℕ) (l n common y : ℕ) :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sweep f l n common y)
        true (Nat.ble 2 (Nat.gcd (Nat.sub y 1431699456) 2049763330878996480)))
      true (Nat.ble 2 (Nat.gcd y bulk16))) true (Nat.ble 2 (Nat.gcd y bulk10))

theorem center_eq : center = point := by
  funext d T y s
  rfl

theorem sweep_eq (f : ℕ → ℕ → ℕ → ℕ) (l n c y : ℕ) :
    sweep f l n c y = narrow f l n c y := by
  unfold sweep narrow
  rw [center_eq]

theorem probe_eq (f : ℕ → ℕ → ℕ → ℕ) (l n c : ℕ) :
    probe f l n c = fastRow f l n c := by
  funext y
  unfold probe fastRow disjoin
  rw [sweep_eq]

def line2 (f : ℕ → ℕ → ℕ → ℕ) (l n c x : ℕ) :=
  (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 119)) (probe f l n c (Nat.add x 113))) (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 109)) (probe f l n c (Nat.add x 107)))) (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 103)) (probe f l n c (Nat.add x 97)))) (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 89)) (probe f l n c (Nat.add x 83))) (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 79)) (probe f l n c (Nat.add x 77)))) (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 73)) (probe f l n c (Nat.add x 67))))) (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 59)) (probe f l n c (Nat.add x 53))) (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 49)) (probe f l n c (Nat.add x 47)))) (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 43)) (probe f l n c (Nat.add x 37)))) (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 29)) (probe f l n c (Nat.add x 23))) (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 19)) (probe f l n c (Nat.add x 17)))) (Bool.rec (motive := fun _ => Bool) false (probe f l n c (Nat.add x 13)) (probe f l n c (Nat.add x 7))))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem line2_eq (f : ℕ → ℕ → ℕ → ℕ) (l n c : ℕ) :
    line2 f l n c = Slice.scan 30 (batch6 (fastRow f l n c)) 2 := by
  funext x
  rw [← probe_eq]
  rfl

def line4 (f : ℕ → ℕ → ℕ → ℕ) (l n c x : ℕ) :=
  (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (line2 f l n c (Nat.add x 360)) (line2 f l n c (Nat.add x 240))) (Bool.rec (motive := fun _ => Bool) false (line2 f l n c (Nat.add x 120)) (line2 f l n c (Nat.add x 0))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem line4_eq (f : ℕ → ℕ → ℕ → ℕ) (l n c : ℕ) :
    line4 f l n c = Slice.scan 30 (batch6 (fastRow f l n c)) 4 := by
  funext x
  unfold line4
  simp only [line2_eq]
  rfl

def line6 (f : ℕ → ℕ → ℕ → ℕ) (l n c x : ℕ) :=
  (Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (line4 f l n c (Nat.add x 1440)) (line4 f l n c (Nat.add x 960))) (Bool.rec (motive := fun _ => Bool) false (line4 f l n c (Nat.add x 480)) (line4 f l n c (Nat.add x 0))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem line6_eq (f : ℕ → ℕ → ℕ → ℕ) (l n c : ℕ) :
    line6 f l n c = Slice.scan 30 (batch6 (fastRow f l n c)) 6 := by
  funext x
  unfold line6
  simp only [line4_eq]
  rfl

def line (f : ℕ → ℕ → ℕ → ℕ) (l n x : ℕ) :=
  let D := JointSum.remove (JointSum.product 1 1431699456 6 x) 4099526661757992960
  let common := Half.start65539 0 0 D
  Bool.and (Nat.beq (Nat.mod (Nat.mul 4099526661757992960 common) D)
    (Nat.mod 2049763330878996481 D)) <|
  line6 f l n common x

theorem grouped {l h n a k j : ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (hf : Half.Window 17 257 65539 1431699456 1 f)
    (ht : a % 30 = 0 ∧ 1431699456 < a ∧ 12298579985273978880*(4295098368*4295098368) ≤ l ∧
      3 ≤ n ∧ h ≤ l + 12298579985273978880*(a*(a-1))*(n-3))
    (hc : Slice.Group (Slice.scan 1920 (line f l n) k) (1920*2^k) j a) :
    Slice 17 257 65539 l h a (a+1920*2^(k+j)) := by
  intro y z w H hl hh ha hy
  let i := (y-a)/1920
  have hi : i < 2^(k+j) := by unfold i; omega
  have hX := Slice.scan_spec (Slice.whole hc) hi
  let X := a + 1920*i
  have hx : X % 30 = 0 := by have := ht.1; unfold X; omega
  have hy₁ : X ≤ y := by unfold X i; omega
  have hy₂ : y < X + 30*2^6 := by unfold X i; omega
  have hp := H.before
  simp only [line, line6_eq, batch6_eq, fastRow_eq, Bool.and_eq_true, Nat.beq_eq] at hX
  have h₀ : 1431699456 < X := by unfold X; have := ht.2.1; omega
  exact narrow_spec hf ht.2 H hl hh ha
    (bundle hx h₀ hy₁ hy₂ H.sixth.prime hp.2.1) hX.1
    (Slice.six_spec hx hy₁ hy₂ H.sixth.prime hp.1 hp.2.1 hX.2)

end
end Zed12.Meridian
