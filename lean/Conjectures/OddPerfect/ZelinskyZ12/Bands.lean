import Conjectures.OddPerfect.ZelinskyZ12.Compact
import Conjectures.OddPerfect.ZelinskyZ12.Maps

-- SPDX-License-Identifier: Apache-2.0

/- A common enclosure for the possible value of d*z-T on an interval of y.
   Pairing offsets around a common center reduces the number of factors.
   The gcd test only rules out divisors above the lower endpoint. -/

namespace Zed12.Bands
open Gate
noncomputable section

def Symmetric (n : ℕ) (xs : List ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  (∀ j : Fin n, Parcel.dist2 (2*j.val) (n-1) ∈ xs) ∧
    ∀ d p, f d p = (xs.map (Parcel.elem ((p+(n-1)*d)*(p+(n-1)*d)) (d*d))).prod

theorem symmetric_pair (d p i j : ℕ) :
    p+j*d ∣ Parcel.elem ((p+i*d)*(p+i*d)) (d*d) (Parcel.dist2 j i) := by
  let t := j-i+(i-j)
  change p+j*d ∣ (p+i*d)*(p+i*d)-t*t*(d*d)
  rw [show t*t*(d*d)=(t*d)*(t*d) by ring,Nat.mul_self_sub_mul_self_eq]
  rcases le_total j i with hj|hj
  · have hx : i = j+t := by unfold t; omega
    have he : p+i*d-t*d=p+j*d := by rw [hx,Nat.add_mul];omega
    rw [he]
    exact dvd_mul_left _ _
  · have hx : j = i+t := by unfold t; omega
    have he : p+i*d+t*d=p+j*d := by rw [hx,Nat.add_mul i t d,Nat.add_assoc]
    rw [he]
    exact dvd_mul_right _ _

theorem partition {d T m a n k : ℕ} (hd : 0 < d) (hm : m < a)
    (hb : a ≤ m+n*(d+d)) (hk : T+d+a=(d+d)*k) :
    ∃ j < n, a = Thin.remainder d T m + (2*j)*d := by
  let w := d+d
  have hw : 0 < w := by unfold w; omega
  let j := (a-(m+1))/w
  have hj : j < n := (Nat.div_lt_iff_lt_mul hw).mpr (by unfold w; omega)
  have hlow : w*j ≤ a-(m+1) := Nat.mul_div_le _ _
  have hhigh : a-(m+1) < w*j+w := by
    rw [← Nat.mul_succ]
    exact Nat.lt_mul_div_succ _ hw
  let p := a-w*j
  have hp : m < p := by unfold p; omega
  have hp' : p ≤ m+(d+d) := by change p ≤ m+w; unfold p; omega
  have he : T+d+p=(d+d)*(k-j) := by
    rw [Nat.mul_sub,← hk]
    change T+d+p=T+d+a-w*j
    unfold p
    omega
  refine ⟨j,hj,?_⟩
  rw [Thin.remaining hd hp hp' he,show 2*j*d = w*j by unfold w;ring]
  unfold p
  omega

theorem short {d T m a n k : ℕ} {xs : List ℕ} {f : ℕ → ℕ → ℕ}
    (hv : Symmetric n xs f) (hd : 0 < d) (hm : m < a)
    (hb : a ≤ m+n*(d+d)) (hk : T+d+a=(d+d)*k) :
    a ∣ f d (Thin.remainder d T m) := by
  obtain ⟨j,hj,he⟩ := partition hd hm hb hk
  rw [he,hv.2]
  have hu : Parcel.dist2 (2*j) (n-1) ∈ xs := hv.1 ⟨j,hj⟩
  exact (symmetric_pair d _ (n-1) (2*j)).trans (Parcel.listDiv (List.mem_map_of_mem hu))

theorem large {a b q y z w m u span c : ℕ} {xs : List ℕ}
    {g : ℕ → ℕ → ℕ → ℕ → ℕ} (hv : Parcel.Valid span c xs g)
    (h : Frame a b q y z w) (hm : m < alpha a b q y z)
    (hb : alpha a b q y z ≤ m+u*(gap (A5 a b q) (C5 a b q) y + gap (A5 a b q) (C5 a b q) y))
    (hu : 30+2*u ≤ span) :
    let d := gap (A5 a b q) (C5 a b q) y
    let T := C5 a b q*(y-1)
    alpha a b q y z ∣ g d T (d*d) (30*((T+m)/(30*d))) := by
  let d := gap (A5 a b q) (C5 a b q) y
  let T := C5 a b q*(y-1)
  let j := (T+m)/(30*d)
  have hd : 0 < d := h.lastPair.pd
  have h₁ : 30*d*j ≤ T+m := Nat.mul_div_le _ _
  have h₂ : T+m < 30*d*(j+1) := Nat.lt_mul_div_succ _ (Nat.mul_pos (by decide) hd)
  have h₃ : T < d*z := h.lastPair.gt
  change m < d*z-T at hm
  change d*z-T ≤ m+u*(d+d) at hb
  have hz : 30*j ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [show d*(30*j)=30*d*j by ring]
    omega
  have hh : z < 30*j+span := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    calc
      d*z < 30*d*(j+1)+u*(d+d) := by omega
      _ = d*(30*j+(30+2*u)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _)
  exact Parcel.factor hv h (Nat.mul_mod_right _ _) hz hh d T

def band2 (d p : ℕ) :=
  (Nat.sub (Nat.mul (Nat.add p (Nat.mul 1 d)) (Nat.add p (Nat.mul 1 d))) (Nat.mul 1 (Nat.mul d d)))

theorem band2_spec : Symmetric 2 [1] band2 := by
  refine ⟨by decide +kernel,?_⟩
  intro d p
  have hm (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [band2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Parcel.elem,hm,Nat.mul_one]
  rfl

def band4 (d p : ℕ) :=
  (Nat.mul (Nat.sub (Nat.mul (Nat.add p (Nat.mul 3 d)) (Nat.add p (Nat.mul 3 d))) (Nat.mul 1 (Nat.mul d d)))
    (Nat.sub (Nat.mul (Nat.add p (Nat.mul 3 d)) (Nat.add p (Nat.mul 3 d))) (Nat.mul 9 (Nat.mul d d))))

theorem band4_spec : Symmetric 4 [1,9] band4 := by
  refine ⟨by decide +kernel,?_⟩
  intro d p
  have hm (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [band4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Parcel.elem,hm,Nat.mul_one]
  rfl

def band6 (d p : ℕ) :=
  (Nat.mul (Nat.sub (Nat.mul (Nat.add p (Nat.mul 5 d)) (Nat.add p (Nat.mul 5 d))) (Nat.mul 1 (Nat.mul d d)))
    (Nat.mul (Nat.sub (Nat.mul (Nat.add p (Nat.mul 5 d)) (Nat.add p (Nat.mul 5 d))) (Nat.mul 9 (Nat.mul d d)))
    (Nat.sub (Nat.mul (Nat.add p (Nat.mul 5 d)) (Nat.add p (Nat.mul 5 d))) (Nat.mul 25 (Nat.mul d d)))))

theorem band6_spec : Symmetric 6 [1,9,25] band6 := by
  refine ⟨by decide +kernel,?_⟩
  intro d p
  have hm (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [band6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Parcel.elem,hm,Nat.mul_one]
  rfl

def band8 (d p : ℕ) :=
  (Nat.mul (Nat.mul (Nat.sub (Nat.mul (Nat.add p (Nat.mul 7 d)) (Nat.add p (Nat.mul 7 d))) (Nat.mul 1 (Nat.mul d d)))
    (Nat.sub (Nat.mul (Nat.add p (Nat.mul 7 d)) (Nat.add p (Nat.mul 7 d))) (Nat.mul 9 (Nat.mul d d))))
    (Nat.mul (Nat.sub (Nat.mul (Nat.add p (Nat.mul 7 d)) (Nat.add p (Nat.mul 7 d))) (Nat.mul 25 (Nat.mul d d)))
    (Nat.sub (Nat.mul (Nat.add p (Nat.mul 7 d)) (Nat.add p (Nat.mul 7 d))) (Nat.mul 49 (Nat.mul d d)))))

theorem band8_spec : Symmetric 8 [1,9,25,49] band8 := by
  refine ⟨by decide +kernel,?_⟩
  intro d p
  have hm (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [band8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Parcel.elem,hm,Nat.mul_one,Nat.mul_assoc]
  rfl

def band12 (d p : ℕ) :=
  (Nat.mul (Nat.mul (Nat.sub (Nat.mul (Nat.add p (Nat.mul 11 d)) (Nat.add p (Nat.mul 11 d))) (Nat.mul 1 (Nat.mul d d)))
    (Nat.mul (Nat.sub (Nat.mul (Nat.add p (Nat.mul 11 d)) (Nat.add p (Nat.mul 11 d))) (Nat.mul 9 (Nat.mul d d)))
    (Nat.sub (Nat.mul (Nat.add p (Nat.mul 11 d)) (Nat.add p (Nat.mul 11 d))) (Nat.mul 25 (Nat.mul d d)))))
    (Nat.mul (Nat.sub (Nat.mul (Nat.add p (Nat.mul 11 d)) (Nat.add p (Nat.mul 11 d))) (Nat.mul 49 (Nat.mul d d)))
    (Nat.mul (Nat.sub (Nat.mul (Nat.add p (Nat.mul 11 d)) (Nat.add p (Nat.mul 11 d))) (Nat.mul 81 (Nat.mul d d)))
    (Nat.sub (Nat.mul (Nat.add p (Nat.mul 11 d)) (Nat.add p (Nat.mul 11 d))) (Nat.mul 121 (Nat.mul d d))))))

theorem band12_spec : Symmetric 12 [1,9,25,49,81,121] band12 := by
  refine ⟨by decide +kernel,?_⟩
  intro d p
  have hm (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [band12,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Parcel.elem,hm,Nat.mul_one,Nat.mul_assoc]
  rfl

def pack60 (d T t b : ℕ) :=
  (Nat.mul (Nat.mul (Nat.sub (Parcel.middle d T b 33) (Nat.mul 16 t))
    (Nat.mul (Nat.sub (Parcel.middle d T b 33) (Nat.mul 100 t))
    (Nat.sub (Parcel.middle d T b 33) (Nat.mul 196 t))))
    (Nat.mul (Nat.sub (Parcel.middle d T b 33) (Nat.mul 256 t))
    (Nat.mul (Nat.sub (Parcel.middle d T b 33) (Nat.mul 400 t))
    (Nat.sub (Parcel.middle d T b 33) (Nat.mul 676 t)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pack60_spec : Parcel.Valid 60 33 [16,100,196,256,400,676] pack60 := by
  refine ⟨by decide +kernel,?_⟩
  intro d T t b
  have hm (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [pack60,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Parcel.elem,hm,Nat.mul_one,Nat.mul_assoc]

def pack180 (d T t b : ℕ) :=
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.sub (Parcel.middle d T b 93) (Nat.mul 16 t))
    (Nat.sub (Parcel.middle d T b 93) (Nat.mul 100 t)))
    (Nat.mul (Nat.sub (Parcel.middle d T b 93) (Nat.mul 196 t))
    (Nat.sub (Parcel.middle d T b 93) (Nat.mul 256 t))))
    (Nat.mul (Nat.mul (Nat.sub (Parcel.middle d T b 93) (Nat.mul 400 t))
    (Nat.sub (Parcel.middle d T b 93) (Nat.mul 676 t)))
    (Nat.mul (Nat.sub (Parcel.middle d T b 93) (Nat.mul 1156 t))
    (Nat.mul (Nat.sub (Parcel.middle d T b 93) (Nat.mul 1600 t))
    (Nat.sub (Parcel.middle d T b 93) (Nat.mul 1936 t))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.sub (Parcel.middle d T b 93) (Nat.mul 2116 t))
    (Nat.sub (Parcel.middle d T b 93) (Nat.mul 2500 t)))
    (Nat.mul (Nat.sub (Parcel.middle d T b 93) (Nat.mul 3136 t))
    (Nat.sub (Parcel.middle d T b 93) (Nat.mul 4096 t))))
    (Nat.mul (Nat.mul (Nat.sub (Parcel.middle d T b 93) (Nat.mul 4900 t))
    (Nat.sub (Parcel.middle d T b 93) (Nat.mul 5476 t)))
    (Nat.mul (Nat.sub (Parcel.middle d T b 93) (Nat.mul 5776 t))
    (Nat.mul (Nat.sub (Parcel.middle d T b 93) (Nat.mul 6400 t))
    (Nat.sub (Parcel.middle d T b 93) (Nat.mul 7396 t)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pack180_spec : Parcel.Valid 180 93 [16,100,196,256,400,676,1156,1600,1936,2116,2500,3136,4096,4900,5476,5776,6400,7396] pack180 := by
  refine ⟨by decide +kernel,?_⟩
  intro d T t b
  have hm (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [pack180,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Parcel.elem,hm,Nat.mul_one,Nat.mul_assoc]

def supply (d T m u : ℕ) :=
  (cond (Nat.ble u 8)
  (cond (Nat.ble u 4)
  (cond (Nat.ble u 2)
  (band2 d (Thin.remainder d T m))
  (band4 d (Thin.remainder d T m)))
  (cond (Nat.ble u 6)
  (band6 d (Thin.remainder d T m))
  (band8 d (Thin.remainder d T m))))
  (cond (Nat.ble u 15)
  (cond (Nat.ble u 12)
  (band12 d (Thin.remainder d T m))
  (pack60 d T (Nat.mul d d) (Nat.mul 30 (Nat.div (Nat.add T m) (Nat.mul 30 d)))))
  (cond (Nat.ble u 45)
  (Parcel.b4 d T (Nat.mul d d) (Nat.mul 30 (Nat.div (Nat.add T m) (Nat.mul 30 d))))
  (cond (Nat.ble u 75)
  (pack180 d T (Nat.mul d d) (Nat.mul 30 (Nat.div (Nat.add T m) (Nat.mul 30 d))))
  (Parcel.b10 d T (Nat.mul d d) (Nat.mul 30 (Nat.div (Nat.add T m) (Nat.mul 30 d))))))))

theorem supply_spec {a b q y z w m u : ℕ}
    (h : Frame a b q y z w) (hm : m < alpha a b q y z)
    (hb : alpha a b q y z ≤ m+u*(gap (A5 a b q) (C5 a b q) y + gap (A5 a b q) (C5 a b q) y))
    (hmax : u ≤ 135) :
    alpha a b q y z ∣ supply (gap (A5 a b q) (C5 a b q) y) (C5 a b q*(y-1)) m u := by
  have hd := h.lastPair.pd
  obtain ⟨k,he⟩ := h.transformed
  simp only [supply,Bool.cond_eq_ite,Nat.ble_eq]
  split
  · rename_i hu
    split
    · rename_i hu
      split
      · rename_i hu
        exact short band2_spec hd hm (hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)) he
      · exact short band4_spec hd hm (hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)) he
    · split
      · rename_i hu
        exact short band6_spec hd hm (hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)) he
      · exact short band8_spec hd hm (hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)) he
  · split
    · rename_i hu
      split
      · rename_i hu
        exact short band12_spec hd hm (hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)) he
      · exact large pack60_spec h hm hb (by omega)
    · split
      · rename_i hu
        exact large Parcel.b4_spec h hm hb (by omega)
      · split
        · rename_i hu
          exact large pack180_spec h hm hb (by omega)
        · exact large Parcel.b10_spec h hm hb (by omega)

def test (A C m u y : ℕ) :=
  let T := Nat.mul C (Nat.sub y 1)
  let P := Nat.mul A y
  let d := Nat.sub T P
  let F := Nat.sub (Nat.mul P T) (Nat.mul 3 d)
  Nat.ble (Nat.gcd F (supply d T m u)) m

theorem impossible {a b q y z w m u : ℕ}
    (h : Frame a b q y z w) (hm : m < alpha a b q y z)
    (hb : alpha a b q y z ≤ m+u*(gap (A5 a b q) (C5 a b q) y + gap (A5 a b q) (C5 a b q) y))
    (hu : u ≤ 135) (ht : test (A5 a b q) (C5 a b q) m u y = true) : False := by
  have he := supply_spec h hm hb hu
  exact hm.not_ge ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ h.lastPair.pos)
    (Nat.dvd_gcd h.lastPair.dvd he)).trans (Nat.ble_eq.mp ht))

def wheel210 (f : ℕ → Bool) (x : ℕ) : Bool :=
  (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 209)) (f (Nat.add x 199))) (f (Nat.add x 197))) (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 193)) (f (Nat.add x 187)))) (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 179)) (f (Nat.add x 173))) (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 169)) (f (Nat.add x 167))))) (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 163)) (f (Nat.add x 157))) (f (Nat.add x 149))) (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 143)) (f (Nat.add x 139)))) (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 137)) (f (Nat.add x 127))) (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 113)) (f (Nat.add x 109)))))) (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 107)) (f (Nat.add x 103))) (f (Nat.add x 97))) (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 89)) (f (Nat.add x 83)))) (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 79)) (f (Nat.add x 73))) (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 67)) (f (Nat.add x 59))))) (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 53)) (f (Nat.add x 47))) (f (Nat.add x 43))) (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 37)) (f (Nat.add x 29)))) (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 23)) (f (Nat.add x 19))) (Bool.rec (motive := fun _ => Bool) false (f (Nat.add x 17)) (f (Nat.add x 13)))))))


-- Discard the six multiples of seven among seven consecutive blocks.
set_option maxHeartbeats 2400000 in
theorem wheel_spec {g : ℕ → Bool} {x : ℕ} (hx : 7 ∣ x)
    (h : wheel210 g x = true) (k : ℕ) (hk : k < 7) :
    Six (fun y => g y = true ∨ 7 ∣ y) (x+30*k) := by
  change ((((((g (x+13)) && (g (x+17))) && ((g (x+19)) && (g (x+23)))) && (((g (x+29)) && (g (x+37))) && ((g (x+43)) && ((g (x+47)) && (g (x+53)))))) && ((((g (x+59)) && (g (x+67))) && ((g (x+73)) && (g (x+79)))) && (((g (x+83)) && (g (x+89))) && ((g (x+97)) && ((g (x+103)) && (g (x+107))))))) && (((((g (x+109)) && (g (x+113))) && ((g (x+127)) && (g (x+137)))) && (((g (x+139)) && (g (x+143))) && ((g (x+149)) && ((g (x+157)) && (g (x+163)))))) && ((((g (x+167)) && (g (x+169))) && ((g (x+173)) && (g (x+179)))) && (((g (x+187)) && (g (x+193))) && ((g (x+197)) && ((g (x+199)) && (g (x+209)))))))) = true at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h13,h17⟩,⟨h19,h23⟩⟩,⟨⟨h29,h37⟩,⟨h43,⟨h47,h53⟩⟩⟩⟩,⟨⟨⟨h59,h67⟩,⟨h73,h79⟩⟩,⟨⟨h83,h89⟩,⟨h97,⟨h103,h107⟩⟩⟩⟩⟩,⟨⟨⟨⟨h109,h113⟩,⟨h127,h137⟩⟩,⟨⟨h139,h143⟩,⟨h149,⟨h157,h163⟩⟩⟩⟩,⟨⟨⟨h167,h169⟩,⟨h173,h179⟩⟩,⟨⟨h187,h193⟩,⟨h197,⟨h199,h209⟩⟩⟩⟩⟩⟩
  interval_cases k <;> simp only [Six, Nat.add_assoc]
  · exact ⟨⟨Or.inr (dvd_add hx (by decide : 7 ∣ 7)), Or.inl h13⟩, ⟨Or.inl h17, Or.inl h19⟩, Or.inl h23, Or.inl h29⟩
  · exact ⟨⟨Or.inl h37, Or.inl h43⟩, ⟨Or.inl h47, Or.inr (dvd_add hx (by decide : 7 ∣ 49))⟩, Or.inl h53, Or.inl h59⟩
  · exact ⟨⟨Or.inl h67, Or.inl h73⟩, ⟨Or.inr (dvd_add hx (by decide : 7 ∣ 77)), Or.inl h79⟩, Or.inl h83, Or.inl h89⟩
  · exact ⟨⟨Or.inl h97, Or.inl h103⟩, ⟨Or.inl h107, Or.inl h109⟩, Or.inl h113, Or.inr (dvd_add hx (by decide : 7 ∣ 119))⟩
  · exact ⟨⟨Or.inl h127, Or.inr (dvd_add hx (by decide : 7 ∣ 133))⟩, ⟨Or.inl h137, Or.inl h139⟩, Or.inl h143, Or.inl h149⟩
  · exact ⟨⟨Or.inl h157, Or.inl h163⟩, ⟨Or.inl h167, Or.inl h169⟩, Or.inl h173, Or.inl h179⟩
  · exact ⟨⟨Or.inl h187, Or.inl h193⟩, ⟨Or.inl h197, Or.inl h199⟩, Or.inr (dvd_add hx (by decide : 7 ∣ 203)), Or.inl h209⟩

theorem wheel_rows {g : ℕ → Bool} {a b q y z w x t : ℕ}
    (hf : Frame a b q y z w) (hx : x ≤ y) (ht : y < t)
    (he : every (fun j => wheel210 g (210*(x/210)+210*j)) ((t-210*(x/210)+209)/210) = true) :
    g y = true := by
  let X := 210*(x/210)
  let n := (t-X+209)/210
  have ha : ∀ j < 7*n, Six (fun v => g v = true ∨ 7 ∣ v) (X+30*j) := by
    intro j hj
    have hn : j/7 < n := by omega
    have hv := every_spec he hn
    change wheel210 g (X+210*(j/7)) = true at hv
    have hr : 7 ∣ X+210*(j/7) := by unfold X; omega
    rw [show X+30*j = X+210*(j/7) + 30*(j % 7) by omega]
    exact wheel_spec hr hv _ (Nat.mod_lt _ (by decide))
  have hv : X ≤ y := (Nat.mul_div_le _ _).trans hx
  have hw : y < X + 30*(7*n) := by unfold n; omega
  have hm : X % 30 = 0 := by unfold X; omega
  rcases Skim.apply_any ha hm hv hw hf.sixth.prime hf.before.1 hf.before.2.1 with h|h
  · exact h
  have ha := hf.fst.grow
  have hb := hf.snd.grow
  have hq := hf.fifth.grow
  have hy := hf.sixth.grow
  rcases (Nat.dvd_prime hf.sixth.prime).mp h with h|h <;> omega

def solo (A C b y : ℕ) : Bool :=
  Bool.or (Bool.not (Nat.beq (Nat.mod (Nat.sub (Nat.mul (Nat.mul A y) (Nat.mul C (Nat.sub y 1))) (Nat.mul 3 (Nat.sub (Nat.mul C (Nat.sub y 1)) (Nat.mul A y)))) (Thin.remainder (Nat.sub (Nat.mul C (Nat.sub y 1)) (Nat.mul A y)) (Nat.mul C (Nat.sub y 1)) b)) 0))
    (Bool.or (composite y) (pass (Nat.sub (Nat.mul C (Nat.sub y 1)) (Nat.mul A y)) (Nat.mul C (Nat.sub y 1)) (Nat.sub (Nat.mul (Nat.mul A y) (Nat.mul C (Nat.sub y 1))) (Nat.mul 3 (Nat.sub (Nat.mul C (Nat.sub y 1)) (Nat.mul A y)))) y (Thin.remainder (Nat.sub (Nat.mul C (Nat.sub y 1)) (Nat.mul A y)) (Nat.mul C (Nat.sub y 1)) b)))

def primary (a b q x t m : ℕ) :=
  let f := solo (A5 a b q) (C5 a b q) m
  let P := modest x
  let X := Nat.mul 210 (Nat.div x 210)
  every (fun j => wheel210 (fun y =>
    Bool.or (Nat.ble 2 (Nat.gcd y P))
      (Bool.or (f y)
        (Bool.or (Nat.ble (Nat.add y 1) x) (Bool.or (Nat.ble t y) (Bank.discard a b q y)))))
    (Nat.add X (Nat.mul 210 j))) (Nat.div (Nat.add (Nat.sub t X) 209) 210)

theorem primary_spec {a b q x t m y z w : ℕ} (hf : Frame a b q y z w) (hx : x ≤ y)
    (ht : y < t) (hl : m < alpha a b q y z)
    (hh : alpha a b q y z ≤ m+(gap (A5 a b q) (C5 a b q) y + gap (A5 a b q) (C5 a b q) y))
    (he : primary a b q x t m = true) : False := by
  let g := fun y => Bool.or (Nat.ble 2 (Nat.gcd y (modest x)))
    (Bool.or (Thin.test (A5 a b q) (C5 a b q) m y)
      (Bool.or (Nat.ble (Nat.add y 1) x) (Bool.or (Nat.ble t y) (Bank.discard a b q y))))
  have hc := wheel_rows (g := g) hf hx ht he
  simp only [g,modest_spec hf.sixth.prime hx,hf.thin_fail hl hh,Bank.keep_frame hf,
    Bool.or_eq_true,Nat.ble_eq,Bool.false_eq_true] at hc
  change 2 ≤ 1 ∨ False ∨ y+1 ≤ x ∨ t ≤ y ∨ False at hc
  rcases hc with h|h|h|h|h <;> omega

def handle (a b q data n depth i x t l r : ℕ) :=
  let A := A5 a b q
  let C := C5 a b q
  let g := Nat.sub C A
  let u := Thin.delta C g x
  let v := Thin.delta C g t
  let lower := Thin.left A C r u v
  let m := Nat.sub lower 1
  cond (Nat.beq r 0) (primary a b q x t 0)
    (cond (Bool.and (Nat.ble 1 l) (Bool.and (Nat.ble 1 u)
        (Bool.and (Nat.ble 1 lower)
          (Nat.ble (Thin.right A C l u v) (Nat.add m (Nat.add u u))))))
      (primary a b q x t m) (normal a b q data n depth i x t l r))

theorem handle_spec {a b data n depth i x t l r : ℕ} {f : ℕ → ℕ}
    (hb : Bank.Certified a b f data 0 n)
    (he : handle a b (f i) data n depth i x t l r = true) : Zone a b (f i) x t l r := by
  simp only [handle,Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at he
  split at he
  · rename_i hr
    intro y z w hf hx ht hp _
    exact primary_spec hf hx ht (Nat.sub_pos_of_lt hf.lastPair.gt)
      (by rw [Nat.zero_add,← Nat.two_mul]; exact hp hr) he
  · rename_i hr
    split at he
    · rename_i h
      intro y z w hf hx ht _ hc
      obtain ⟨hl,hu,hw,h⟩ := h
      let A := A5 a b (f i)
      let C := C5 a b (f i)
      let u := Thin.delta C (C-A) x
      let v := Thin.delta C (C-A) t
      let d := gap A C y
      have hh : d+C=(C-A)*y := hf.gap_formula
      have h₁ : u ≤ d := by
        have hh' := Nat.mul_le_mul_left (C-A) hx
        change (C-A)*x-C ≤ d
        omega
      have h₂ : d ≤ v := by
        have hh' := Nat.mul_le_mul_left (C-A) ht.le
        change d ≤ (C-A)*t-C
        omega
      obtain ⟨h₃,h₄⟩ := hc (Nat.pos_of_ne_zero hr)
      obtain ⟨h₅,h₆⟩ := hf.thin_bds hu hl h₁ h₂ h₃ h₄
      exact primary_spec hf hx ht ((Nat.sub_lt hw (by decide : 0 < 1)).trans_le h₅)
        (h₆.trans (h.trans (Nat.add_le_add_left (Nat.add_le_add h₁ h₁) _))) he
    · exact normal_spec hb he


def dispatch (m u : ℕ) (run : (ℕ → ℕ → ℕ) → Bool) :=
  (cond (Nat.ble u 8)
  (cond (Nat.ble u 4)
  (cond (Nat.ble u 2)
  (run (fun d T => (band2 d (Thin.remainder d T m))))
  (run (fun d T => (band4 d (Thin.remainder d T m)))))
  (cond (Nat.ble u 6)
  (run (fun d T => (band6 d (Thin.remainder d T m))))
  (run (fun d T => (band8 d (Thin.remainder d T m))))))
  (cond (Nat.ble u 15)
  (cond (Nat.ble u 12)
  (run (fun d T => (band12 d (Thin.remainder d T m))))
  (run (fun d T => (pack60 d T (Nat.mul d d) (Nat.mul 30 (Nat.div (Nat.add T m) (Nat.mul 30 d)))))))
  (cond (Nat.ble u 45)
  (run (fun d T => (Parcel.b4 d T (Nat.mul d d) (Nat.mul 30 (Nat.div (Nat.add T m) (Nat.mul 30 d))))))
  (cond (Nat.ble u 75)
  (run (fun d T => (pack180 d T (Nat.mul d d) (Nat.mul 30 (Nat.div (Nat.add T m) (Nat.mul 30 d))))))
  (run (fun d T => (Parcel.b10 d T (Nat.mul d d) (Nat.mul 30 (Nat.div (Nat.add T m) (Nat.mul 30 d))))))))))


theorem dispatch_eq (m u : ℕ) (run : (ℕ → ℕ → ℕ) → Bool) :
    dispatch m u run = run (fun d T => supply d T m u) := by
  simp only [dispatch, supply, Bool.cond_eq_ite]
  split_ifs <;> rfl

def special (cb : ℕ → ℕ → ℕ) (A C m y : ℕ) :=
  Nat.ble (Nat.gcd (Nat.sub (Nat.mul (Nat.mul A y) (Nat.mul C (Nat.sub y 1))) (Nat.mul 3 (Nat.sub (Nat.mul C (Nat.sub y 1)) (Nat.mul A y)))) (cb (Nat.sub (Nat.mul C (Nat.sub y 1)) (Nat.mul A y)) (Nat.mul C (Nat.sub y 1)))) m

def multi (cb : ℕ → ℕ → ℕ) (a b q data n depth i x t l r m : ℕ) :=
  let f := special cb (A5 a b q) (C5 a b q) m
  let P := modest x
  let X := Nat.mul 210 (Nat.div x 210)
  every (fun k => wheel210 (fun y =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (Gate.row a b q data n depth i x t l r y) true (f y)) true (Nat.ble 2 (Nat.gcd y P)))
    (Nat.add X (Nat.mul 210 k))) (Nat.div (Nat.add (Nat.sub t X) 209) 210)

def many (a b q data n depth i x t l r m j : ℕ) :=
  dispatch m j (fun cb => multi cb a b q data n depth i x t l r m)

theorem many_spec {a b data n depth i x t l r y z w m j : ℕ} {f : ℕ → ℕ}
    (hb : Bank.Certified a b f data 0 n)
    (hf : Frame a b (f i) y z w) (hx : x ≤ y) (ht : y < t)
    (hp : r = 0 → alpha a b (f i) y z ≤ 2*gap (A5 a b (f i)) (C5 a b (f i)) y)
    (hc : 0 < r → l ≤ rad8 a b (f i) y z w ∧ rad8 a b (f i) y z w ≤ r)
    (hl : 0 < l) (hm : m < alpha a b (f i) y z)
    (hh : alpha a b (f i) y z ≤
      m+j*(gap (A5 a b (f i)) (C5 a b (f i)) y+gap (A5 a b (f i)) (C5 a b (f i)) y))
    (hj : j ≤ 135)
    (he : many a b (f i) data n depth i x t l r m j = true) : False := by
  rw [many, dispatch_eq] at he
  let g := fun y => Bool.or (Nat.ble 2 (Nat.gcd y (modest x)))
    (Bool.or (test (A5 a b (f i)) (C5 a b (f i)) m j y)
      (Gate.row a b (f i) data n depth i x t l r y))
  have hs := wheel_rows (g := g) hf hx ht he
  simp only [g,modest_spec hf.sixth.prime hx,show Nat.ble 2 1 = false by rfl,
    Bool.false_or,Bool.or_eq_true] at hs
  rcases hs with h|h
  · exact impossible hf hm hh hj h
  · exact Gate.row_spec hb hf hx ht hp hc (Or.inr hl) h

def extent (m b u : ℕ) :=
  let z := Nat.add u u
  Nat.div (Nat.add (Nat.sub b m) (Nat.sub z 1)) z

theorem covers {u m t b : ℕ} (hu : 0 < u) (ht : u ≤ t) :
    b ≤ m + extent m b u*(t+t) := by
  have hp : 0 < u+u := by omega
  have h : b-m+(u+u-1) < (u+u)*(extent m b u+1) := Nat.lt_mul_div_succ _ hp
  rw [Nat.mul_succ,Nat.mul_comm (u+u)] at h
  have := Nat.mul_le_mul_left (extent m b u) (Nat.add_le_add ht ht)
  omega

def passage (a b q data n depth i x t l r : ℕ) :=
  let A := A5 a b q
  let C := C5 a b q
  let g := Nat.sub C A
  let u := Thin.delta C g x
  let v := Thin.delta C g t
  let m := Nat.sub (Thin.left A C r u v) 1
  let j := extent m (Thin.right A C l u v) u
  cond (Bool.and (Nat.ble 1 r) (Bool.and (Nat.ble 1 l) (Bool.and (Nat.ble 1 u)
      (Bool.and (Nat.ble 1 m) (Bool.and (Nat.ble 2 j) (Nat.ble j 135))))))
    (many a b q data n depth i x t l r m j)
    (handle a b q data n depth i x t l r)

theorem passage_spec {a b data n depth i x t l r : ℕ} {f : ℕ → ℕ}
    (hb : Bank.Certified a b f data 0 n)
    (he : passage a b (f i) data n depth i x t l r = true) : Zone a b (f i) x t l r := by
  simp only [passage,Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq] at he
  split at he
  · rename_i h
    intro y z w hf hx ht hp hc
    obtain ⟨hr,hl,hu,hm,_,hj⟩ := h
    let A := A5 a b (f i)
    let C := C5 a b (f i)
    let u := Thin.delta C (C-A) x
    let v := Thin.delta C (C-A) t
    let d := gap A C y
    have hh : d+C=(C-A)*y := hf.gap_formula
    have h₁ : u ≤ d := by
      have hh' := Nat.mul_le_mul_left (C-A) hx
      change (C-A)*x-C ≤ d
      omega
    have h₂ : d ≤ v := by
      have hh' := Nat.mul_le_mul_left (C-A) ht.le
      change d ≤ (C-A)*t-C
      omega
    obtain ⟨h₃,h₄⟩ := hc hr
    obtain ⟨h₅,h₆⟩ := hf.thin_bds hu hl h₁ h₂ h₃ h₄
    have hw : 0 < Thin.left A C r u v := by
      change 1 ≤ Thin.left A C r u v-1 at hm
      omega
    exact many_spec hb hf hx ht hp hc hl ((Nat.sub_lt hw (by decide : 0 < 1)).trans_le h₅)
      (h₆.trans (covers hu h₁)) hj he
  · exact handle_spec hb he

def cell (a b : ℕ) (f : ℕ → ℕ) (data n depth chart s t span width i : ℕ) :=
  let pos := Nat.add s (Nat.div i width)
  let e := entry chart pos
  let k := number e
  let x := left e
  let u := Nat.add x (Nat.mul span (Nat.mod i width))
  Bool.or (Nat.ble t pos)
    (Bool.and (Nat.ble (right e) (Nat.add x (Nat.mul span width)))
      (Bool.or (Nat.ble (right e) u)
        (passage a b (f k) data n depth k u (Cost.lower (right e) (Nat.add u span))
          (lower e) (upper e))))

theorem stamp {a b : ℕ} {f : ℕ → ℕ} {data n : ℕ} (hb : Bank.Certified a b f data 0 n)
    (depth chart s t span width len d : ℕ)
    (ha : 0 < width ∧ 0 < span ∧ (t-s)*width ≤ len*2^d)
    (hc : Slice.Group (unitTest (cell a b f data n depth chart s t span width) len) 1 d 0) :
    Grants a b f chart s t := by
  obtain ⟨hw,hspan,hu⟩ := ha
  intro i hs ht
  let e := entry chart i
  have all (j : ℕ) (hj : j < width) :
      right e ≤ left e + span*width ∧ (right e ≤ left e + span*j ∨
       passage a b (f (number e)) data n depth (number e) (left e + span*j)
        (Cost.lower (right e) (left e + span*j+span)) (lower e) (upper e) = true) := by
    have hb₀ : width*(i-s)+j < len*2^d := by
      have hm := Nat.mul_le_mul_right width (show i-s+1 ≤ t-s by omega)
      rw [Nat.succ_mul,Nat.mul_comm (i-s)] at hm
      omega
    have he := units hc _ hb₀
    have hadd (x y : ℕ) : Nat.add x y = x+y := rfl
    have hmul (x y : ℕ) : Nat.mul x y = x*y := rfl
    have hdiv (x y : ℕ) : Nat.div x y = x/y := rfl
    have hmod (x y : ℕ) : Nat.mod x y = x % y := rfl
    simp only [cell,hadd,hmul,hdiv,hmod,Nat.mul_add_div hw,Nat.div_eq_of_lt hj,
      Nat.add_zero,Nat.add_sub_of_le hs,Nat.mul_add_mod,Nat.mod_eq_of_lt hj,
      Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at he
    exact he.resolve_left ht.not_ge
  change Zone a b (f (number e)) (left e) (right e) (lower e) (upper e)
  intro y z w hf hx hv hp hr
  change left e ≤ y at hx
  change y < right e at hv
  let j := (y-left e)/span
  have hj : j < width := by
    have he := (all 0 hw).1
    rw [Nat.mul_comm] at he
    exact (Nat.div_lt_iff_lt_mul hspan).mpr (by omega)
  have hu₁ : span*j ≤ y-left e := Nat.mul_div_le _ _
  have hu₂ : y-left e < span*(j+1) := Nat.lt_mul_div_succ _ hspan
  rw [Nat.mul_succ] at hu₂
  have hu₃ : left e+span*j ≤ y := by omega
  have he := (all j hj).2.resolve_left (hu₃.trans_lt hv).not_ge
  apply passage_spec hb he y z w hf hu₃ _ hp hr
  rw [Cost.lower_eq]
  exact lt_min hv (by omega)

end
end Zed12.Bands

namespace Zed12.Pack
noncomputable section
open Bank

/- Reuse the certificate language in Compact for the two smaller
   exceptional cases and the separate table of exclusion intervals. -/
def one (a b q A C x t y : ℕ) : StreamTest :=
  cond (Bool.or (Nat.ble (Nat.add y 1) x)
    (Bool.or (Nat.ble t y) (discard a b q y))) done
      (let T := Nat.mul C (Nat.sub y 1)
       let P := Nat.mul A y
       let d := Nat.sub T P
       Compact.noPair d T (Nat.sub (Nat.mul P T) (Nat.mul 3 d)) y)

theorem one_spec (a b q x t y : ℕ) :
    TestSpec (one a b q (A5 a b q) (C5 a b q) x t y)
      (x ≤ y → y < t → No a b q y) := by
  unfold one
  simp only [Bool.cond_eq_ite]
  split
  · rename_i hc
    apply done_spec
    intro hl hr z w h
    simp only [Bool.or_eq_true,Nat.ble_eq,keep_frame h,Bool.false_eq_true] at hc
    exact hc.elim hl.not_gt (fun e => e.elim hr.not_ge id)
  · intro k c h
    obtain ⟨hm,hc⟩ := Compact.noPair_spec h
    exact ⟨fun _ _ z w hf => hm z w hf.yz hf.lastPair,hc⟩

def range (a b q x t : ℕ) : StreamTest :=
  let X := Nat.mul 30 (Nat.div x 30)
  sequence (fun i => six (one a b q (A5 a b q) (C5 a b q) x t)
    (Nat.add X (Nat.mul 30 i)))
    (Nat.div (Nat.add (Nat.sub t X) 29) 30)

theorem range_spec (a b q x t : ℕ) : TestSpec (range a b q x t) (Clear a b q x t) := by
  let X := 30*(x/30)
  let n := (t-X+29)/30
  intro k c h
  obtain ⟨hu,he⟩ := sequence_spec (fun i => six_spec (one_spec a b q x t) (X+30*i)) n k c h
  refine ⟨?_,he⟩
  intro y hl hr z w hf
  have h₀ : X % 30 = 0 := Nat.mul_mod_right _ _
  have hy : X ≤ y := (Nat.mul_div_le _ _).trans hl
  have ht : y < X+30*n := by unfold n; omega
  exact Skim.apply_any hu h₀ hy ht hf.sixth.prime hf.before.1 hf.before.2.1 hl hr z w hf
def check (a b : ℕ) (f : ℕ → ℕ) (data start len : ℕ) : StreamTest :=
  sequence (fun i =>
    let e := record data (Nat.add start i)
    range a b (f (ix e)) (beginAt e) (endAt e)) len

theorem certify {a b : ℕ} {f : ℕ → ℕ} {data s t c : ℕ}
    (hc : withCode (check a b f data s (t-s)) c = true) : Certified a b f data s t := by
  have h := testResult (sequence_spec
    (fun i => range_spec a b (f (ix (record data (s+i))))
      (beginAt (record data (s+i))) (endAt (record data (s+i)))) (t-s)) hc
  intro i hl hr
  have hh := h (i-s) (by omega)
  rw [Nat.add_sub_of_le hl] at hh
  exact hh


def wide (a b q A C m x c : ℕ) : ℕ → Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun i prev =>
    prev ∧ Compact.deep a b q A C m (Nat.add x (Nat.mul (Nat.shiftLeft 30 m) i))
      (Compact.segment c i) = true)

theorem wide_spec {a b q A C m x c : ℕ} (hx : x % 30 = 0) {n : ℕ}
    (h : wide a b q A C m x c n) :
    ClearBlock a b q A C x (x+30*2^m*n) := by
  induction n with
  | zero =>
    intro y h₁ h₂
    omega
  | succ n ih =>
    change wide a b q A C m x c n ∧
      Compact.deep a b q A C m (x+(30 <<< m)*n) (Compact.segment c n) = true at h
    rw [Nat.shiftLeft_eq] at h
    have hd : (x+30*2^m*n) % 30 = 0 := by rw [Nat.mul_assoc]; omega
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact clear_join (ih h.1)
      (Compact.deep_spec (a := a) (b := b) (q := q) (A := A) (C := C) (depth := m) hd h.2)


end
end Zed12.Pack

namespace Zed12.Hint
open Grid Axes
noncomputable section
abbrev Walk := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def branch (g : ℕ → ℕ) (fst snd : Walk) : Walk := fun l r i j u v code =>
  let a := g i
  let b := g j
  cond (Bool.and (Nat.ble (Nat.add i 1) j)
    (Bool.and (Nat.ble (Nat.mul v a) (Nat.mul b u))
      (Nat.ble (Nat.mul r a) (Nat.mul b l))))
    (let t := middle i j
     snd l r (Nat.add t 1) j u v (fst l r i t u v code))
    (cond (Bool.and (Nat.ble (Nat.mul r u) (Nat.mul v l)) (Nat.ble (Nat.add u 1) v))
      (let t := midgap u v
       snd l r i j (Nat.add t 1) v (fst l r i j u t code))
      (let t := middle l r
       snd (Nat.add t 1) r i j u v (fst l t i j u v code)))

def leaf (test : Test) : Walk := fun l r i j u v code =>
  cond (test l r i j u v) (Nat.shiftRight code 1) 0

def paths (g : ℕ → ℕ) (test : Test) (s t : ℕ) : ℕ → ℕ → Walk :=
  Nat.rec (motive := fun _ => ℕ → Walk)
    (fun x l r i j u v code =>
      cond (disjoint x 1 s t) code (leaf test l r i j u v code))
    (fun k more x l r i j u v code =>
      let m := Nat.shiftLeft 1 k
      cond (disjoint x (Nat.add m m) s t) code
        (cond (Nat.beq (Nat.land code 1) 0)
          (leaf test l r i j u v code)
          (branch g (more x) (more (Nat.add x m)) l r i j u v (Nat.shiftRight code 1))))

def steps (a b n v r d : ℕ) (g : ℕ → ℕ) (test : Test) (s t : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun _ l code => cond (Nat.ble (Nat.add r 1) l) code 0)
    (fun _ rest x l code => cond (Nat.ble (Nat.add r 1) l) code
      (let u := Cost.lower r (threshold a b l)
       rest (Nat.add x (Nat.shiftLeft 1 d)) (Nat.add u 1)
         (paths g test s t d x l u 0 n 1 v code)))

def task (a b : ℕ) (f : ℕ → ℕ) (n m d : ℕ) (test : Test) (s t : ℕ) (code : ℕ) :=
  steps a b n (Nat.mul 2 (C5 a b (f n))) (atmost a b (f 0) (f n)) d
    (fun i => lead a b (f i)) test s t m 0 (atleast a b (f 0) (f n)) code


def Sound (g : Walk) (h : Test) : Prop :=
  ∀ l r i j u v c, g l r i j u v c ≠ 0 → c ≠ 0 ∧ h l r i j u v = true

theorem branch_spec (g : ℕ → ℕ) {a b : Walk} {f h : Test}
    (ha : Sound a f) (hb : Sound b h) : Sound (branch g a b) (Grid.branch g f h) := by
  intro l r i j u v code
  simp only [branch,Grid.branch,Bool.cond_eq_ite]
  split_ifs <;> intro hc <;> rw [Bool.and_eq_true]
  all_goals
    obtain ⟨hm, ht⟩ := hb _ _ _ _ _ _ _ hc
    obtain ⟨hz, hs⟩ := ha _ _ _ _ _ _ _ hm
    exact ⟨hz,hs,ht⟩

theorem leaf_spec (test : Test) : Sound (leaf test) test := by
  intro l r i j u v c h
  rw [leaf,Bool.cond_eq_ite] at h
  split at h
  · rename_i ht
    exact ⟨by rintro rfl; exact h (by decide),ht⟩
  · exact False.elim (h rfl)

theorem paths_spec (g : ℕ → ℕ) (test : Test) (s t d x : ℕ) :
    Sound (paths g test s t d x) (Grid.paths g test s t d x) := by
  induction d generalizing x with
  | zero =>
    intro l r i j u v c h
    change cond (disjoint x 1 s t) c (leaf test l r i j u v c) ≠ 0 at h
    change c ≠ 0 ∧ (disjoint x 1 s t || test l r i j u v) = true
    rw [Bool.cond_eq_ite] at h
    rw [Bool.or_eq_true]
    split at h
    · exact ⟨h,Or.inl (by assumption)⟩
    obtain ⟨hc,ht⟩ := leaf_spec _ _ _ _ _ _ _ _ h
    exact ⟨hc,Or.inr ht⟩
  | succ d ih =>
    intro l r i j u v c h
    let m := Nat.shiftLeft 1 d
    let A := paths g test s t d
    let B := Grid.paths g test s t d
    change cond (disjoint x (Nat.add m m) s t) c
      (cond (Nat.beq (Nat.land c 1) 0) (leaf test l r i j u v c)
        (branch g (A x) (A (Nat.add x m)) l r i j u v (Nat.shiftRight c 1))) ≠ 0 at h
    change c ≠ 0 ∧ (disjoint x (Nat.add m m) s t || (test l r i j u v ||
      Grid.branch g (B x) (B (Nat.add x m)) l r i j u v)) = true
    simp only [Bool.cond_eq_ite] at h
    simp only [Bool.or_eq_true]
    split at h
    · exact ⟨h,Or.inl (by assumption)⟩
    split at h
    · obtain ⟨hc,ht⟩ := leaf_spec _ _ _ _ _ _ _ _ h
      exact ⟨hc,Or.inr (Or.inl ht)⟩
    obtain ⟨hc,ht⟩ := branch_spec g (ih x) (ih (Nat.add x m)) _ _ _ _ _ _ _ h
    exact ⟨by rintro rfl; exact hc (by decide), Or.inr (Or.inr ht)⟩

theorem steps_spec (a b n v r d : ℕ) (g : ℕ → ℕ) (test : Test) (s t m x l c : ℕ)
    (h : steps a b n v r d g test s t m x l c ≠ 0) :
    c ≠ 0 ∧ Grid.steps a b n v r d g test s t m x l = true := by
  induction m generalizing x l c with
  | zero =>
    change cond (Nat.ble (Nat.add r 1) l) c 0 ≠ 0 at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · exact ⟨h,by assumption⟩
    · contradiction
  | succ m ih =>
    let u := Cost.lower r (threshold a b l)
    change cond (Nat.ble (Nat.add r 1) l) c
      (steps a b n v r d g test s t m (Nat.add x (Nat.shiftLeft 1 d))
        (Nat.add u 1) (paths g test s t d x l u 0 n 1 v c)) ≠ 0 at h
    change c ≠ 0 ∧ (Nat.ble (Nat.add r 1) l || (Grid.paths g test s t d x l u 0 n 1 v &&
      Grid.steps a b n v r d g test s t m (Nat.add x (Nat.shiftLeft 1 d))
        (Nat.add u 1))) = true
    rw [Bool.cond_eq_ite] at h
    rw [Bool.or_eq_true,Bool.and_eq_true]
    split at h
    · exact ⟨h,Or.inl (by assumption)⟩
    obtain ⟨hc,ht⟩ := ih _ _ _ h
    obtain ⟨he,hp⟩ := paths_spec _ _ _ _ _ _ _ _ _ _ _ _ _ hc
    exact ⟨he,Or.inr ⟨hp,ht⟩⟩

/-- The table pairs interval endpoints with bit offsets. Each bit selects a leaf
   check or a split. Endpoints need only agree at each shared boundary. -/
def mark (data i : ℕ) := Nat.shiftRight data (Nat.mul i 60)
def cut (data i : ℕ) := Nat.land 8796093022207 (mark data i)
def addr (data i : ℕ) := Nat.land 131071 (Nat.shiftRight (mark data i) 43)
def bits (data i : ℕ) :=
  let l := addr data i
  let r := addr data (Nat.add i 1)
  Nat.land (Nat.shiftRight data l) (Nat.sub (Nat.shiftLeft 1 (Nat.sub r l)) 1)

def list (a b : ℕ) (f : ℕ → ℕ) (n m d : ℕ) (test : Test) (data : ℕ) : ℕ → Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun i prev =>
    prev ∧ task a b f n m d test (cut data i) (cut data (Nat.add i 1)) (bits data i) = 1)

theorem listed {a b : ℕ} {f : ℕ → ℕ} {n m d : ℕ} {test : Test} {x t : ℕ}
    (data k : ℕ) (hx : cut data 0 = x) (ht : cut data k = t)
    (h : list a b f n m d test data k) :
    Listed (Grid.task a b f n m d test) x t := by
  rw [← hx,← ht]
  clear hx ht
  induction k with
  | zero =>
    intro i hi hj
    omega
  | succ k ih =>
    change list a b f n m d test data k ∧ task a b f n m d test
      (cut data k) (cut data (k+1)) (bits data k) = 1 at h
    apply (ih h.1).join
    intro i hi hj
    refine ⟨_,_,hi,hj,?_⟩
    have hn := ne_of_eq_of_ne h.2 Nat.one_ne_zero
    unfold task at hn
    exact (steps_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn).2

theorem blocks {a b : ℕ} {f : ℕ → ℕ} {n : ℕ} {test : Test} (m d data k : ℕ)
    (hc : cut data 0 = 0 ∧ cut data k = 1 + 2^d*m)
    (h : list a b f n m d test data k) :
    run a b f n m d test = true :=
  useList (listed data k hc.1 hc.2 h)

end
end Zed12.Hint
