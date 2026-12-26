import Conjectures.GaussianBeal.ResidualSeventeen.Base
namespace G34
def pitch := 27127
def wide := 16

def bands (g : Gate) : Nat → Nat
 | 0 => 0
 | k+1 =>
   let a := tile g.m g.p (g.k+1) >>> ((g.e*k) % g.p)
   bands g k ||| ((a &&& ((1 <<< pitch)-1)) <<< (pitch*k))

def stripes : Nat → Nat
 | 0 => 0
 | k+1 => stripes k ||| (((1 <<< 26615)-1) <<< (pitch*k))

def plate (v : Nat) : List Gate → Nat
 | [] => stripes (min wide (26615-v))
 | g::gs => (bands g wide >>> ((g.e*v+shiftBy g.p g.e) % g.p)) &&& plate v gs

def remaining (v : Nat) : List (Nat × Nat) → Nat
 | [] => 0
 | t::l => (if t.1 < pitch ∧ v ≤ t.2 ∧ t.2 < v+wide then
               1 <<< (pitch*(t.2-v)+t.1) else 0) ||| remaining v l

def checked (gs : List Gate) (l : List (Nat × Nat)) (j : Nat) :=
  plate (wide*j) gs == remaining (wide*j) l

end G34

namespace G34

theorem readBands {g : Gate} {i n j : Nat}
    (hi : i < pitch) (hj : j < n)
    (h : (tile g.m g.p (g.k+1)).testBit ((g.e*j) % g.p + i) = true) :
    (bands g n).testBit (pitch*j+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bands,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.add_sub_cancel_left,Nat.testBit_and,
        Bool.and_eq_true,Nat.testBit_shiftRight,Nat.shiftLeft_eq,Nat.one_mul,
        Nat.testBit_two_pow_sub_one]
      exact ⟨decide_eq_true (Nat.le_add_right _ _),h,decide_eq_true hi⟩
    · exact Or.inl (ih hl)

theorem readStripes {i n j : Nat}
    (hi : i < 26615) (hj : j < n) :
    (stripes n).testBit (pitch*j+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stripes,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.add_sub_cancel_left,Nat.shiftLeft_eq,
        Nat.one_mul,Nat.testBit_two_pow_sub_one]
      exact ⟨decide_eq_true (Nat.le_add_right _ _),decide_eq_true hi⟩
    · exact Or.inl (ih hl)

def approved (x y d : Nat) (g : Gate) := allowed x y d g && decide (g.p ≤ 512)

theorem readOne {x y d i v j : Nat} {g : Gate}
    (ha : approved x y d g = true) (hi : i < 26615) (hj : j < wide)
    (h : Survive x y d i (v+j)) :
    (bands g wide >>> ((g.e*v+shiftBy g.p g.e) % g.p)).testBit (pitch*j+i) = true := by
  simp only [approved,allowed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨hp,he⟩,hlen⟩,cert⟩,size⟩ := ha
  obtain ⟨a,ha,eq⟩ := h g.p g.e hp he
  have hh := readSpan cert (Nat.zero_le _)
    (show (i+g.e*(v+j)+shiftBy g.p g.e) % g.p < 0+g.p by
      rw [Nat.zero_add]; exact Nat.mod_lt _ hp)
  rw [res_sub hp eq,cubeBit ha,Bool.not_true,Bool.or_false] at hh
  let a0 := (g.e*v+shiftBy g.p g.e) % g.p
  have small : a0 < g.p := Nat.mod_lt _ hp
  rw [Nat.testBit_shiftRight,Nat.add_left_comm]
  apply readBands (by unfold pitch; omega) hj
  apply readTile
  · rw [Nat.mod_add_mod,← Nat.add_assoc] 
    rw [show g.e*j+(g.e*v+shiftBy g.p g.e) % g.p+i =
      g.e*j+i+(g.e*v+shiftBy g.p g.e) % g.p by omega,Nat.add_mod_mod]
    rw [Nat.mul_add] at hh
    rw [show g.e*j+i+(g.e*v+shiftBy g.p g.e) = i+(g.e*v+g.e*j)+shiftBy g.p g.e by omega]
    exact hh
  · rw [Nat.pow_succ,← Nat.mul_assoc]
    have := Nat.mod_lt (g.e*j) hp
    unfold a0 at small
    omega

theorem readPlate {x y d i v j : Nat} {gs : List Gate}
    (ha : gs.all (approved x y d) = true) (hi : i < 26615) (hj : j < wide)
    (hj' : v+j < 26615) (h : Survive x y d i (v+j)) :
    (plate v gs).testBit (pitch*j+i) = true := by
  induction gs with
  | nil =>
    rw [plate]
    exact readStripes hi (Nat.lt_min.mpr ⟨hj,by omega⟩)
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ha
    rw [plate,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨readOne ha.1 hi hj h,ih ha.2⟩

theorem readRemain {i v j : Nat} {l : List (Nat × Nat)}
    (hi : i < 26615) (h : (remaining v l).testBit (pitch*j+i) = true) :
    (i,v+j) ∈ l := by
  induction l with
  | nil => simp [remaining] at h
  | cons t l ih =>
    rw [remaining,Nat.testBit_or,Bool.or_eq_true] at h
    rw [List.mem_cons]
    rcases h with h|h
    · left
      split at h
      · rename_i ht
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        unfold pitch at ht h
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      · simp at h
    · exact Or.inr (ih h)

theorem packCert {x y d : Nat} {l : List (Nat × Nat)} (gs : List Gate)
    (ha : gs.all (approved x y d) = true)
    (hc : ∀ j : Nat, j < (26615+wide-1)/wide → checked gs l j = true) : Classified x y d l := by
  intro i j hi hj h
  have hv : wide*(j/wide)+j % wide = j := Nat.div_add_mod j wide
  have hh := hc (j/wide) (by unfold wide; omega)
  have hs := readPlate (j := j % wide) (v := wide*(j/wide)) ha hi (by unfold wide; omega)
    (hv.symm ▸ hj) (by rw [hv];exact h)
  rw [beq_iff_eq.mp hh] at hs
  exact hv ▸ readRemain hi hs

end G34

