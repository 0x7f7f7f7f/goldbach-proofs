import Conjectures.GaussianBeal.QuinticSevenGap.Grid

namespace QSG

-- A table indexed by the seventh-power base and the scaled fifth-power base.
def tabOK (p tab : Nat) : Bool :=
  G33.spanB (fun C => G33.spanB (fun v =>
    !(G33.cubeList p p).testBit ((C ^ 7 % p + p - ((117 * v) % p)^5 % p) % p) ||
    ((tab >>> (C * p)) % 2 ^ p).testBit v) 0 p) 0 p

def raw (p e tab x y : Nat) := (tab >>> ((x + e * y) % p * p)) % 2 ^ p

def phase (r s o p a b : Nat) :=
  Nat.mod (Nat.add (Nat.mul r a) (Nat.add (Nat.mul s b) o)) p

def params (p e t r s o : Nat) : Prop :=
  0 < p ∧ p ≤ 193 ∧ 613 ≤ p * t ∧ p * t ≤ 900 ∧ (e*e + 1) % p = 0 ∧
    117 * r % p = 1 ∧ 117 * s % p = e ∧ 117 * o % p = G33.shiftBy p e % p

theorem phase_eq {p e t r s o : Nat} (par : params p e t r s o) (a b i j : Nat) :
    117 * ((i + phase r s o p a b + e*j) % p) % p =
      (a + 117*i + e*(b + 117*j) + G33.shiftBy p e) % p := by
  obtain ⟨hp,hp',ht,ht',he,hr,hs,ho⟩ := par
  have h : (117 * phase r s o p a b) % p = (a + (e*b + G33.shiftBy p e)) % p := by
    change 117 * ((r*a + (s*b + o)) % p) % p = _
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc 117 s]
    have h1 : 117*r*a % p = a % p := by rw [← Nat.mod_mul_mod,hr,Nat.one_mul]
    have h2 : 117*s*b % p = e*b % p := by rw [← Nat.mod_mul_mod,hs]
    rw [Nat.add_mod, h1, Nat.add_mod (117*s*b), h2, ho, ← Nat.add_mod (e*b) (G33.shiftBy p e), ← Nat.add_mod]
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 117 e j,
    ← Nat.mod_add_mod, Nat.add_mod (117 * i) (117 * phase r s o p a b), h, ← Nat.add_mod, Nat.mod_add_mod, Nat.mul_add e b]
  exact congrArg (· % p) (by omega)

theorem gate_bit {p e t r s o tab x y a b i j : Nat}
    (par : params p e t r s o) (htab : tabOK p tab = true)
    (hi : i < 228) (hj : j < 228)
    (surv : G33.Survive x y 7 (a + 117*i) (b + 117*j)) :
    (Nat.shiftRight
      (grid (unitGrid p e t 0) (unitGrid p e t 1) (unitGrid p e t 2) (raw p e tab x y))
      (phase r s o p a b)).testBit (420*j+i) = true := by
  have eq := phase_eq par a b i j
  obtain ⟨hp,hp',ht,ht',he,hr,hs,ho⟩ := par
  apply grid_bit hp hp' ht ht' (Nat.mod_lt _ (Nat.two_pow_pos _)) hi hj (Nat.mod_lt _ hp)
  obtain ⟨z,hz,heq⟩ := surv p e hp he
  let C := (x + e*y) % p
  let Z := (i + phase r s o p a b + e*j) % p
  have hC : C < 0+p := by rw [Nat.zero_add]; exact Nat.mod_lt _ hp
  have hZ : Z < 0+p := by rw [Nat.zero_add]; exact Nat.mod_lt _ hp
  unfold tabOK at htab
  have row := G33.readSpan htab (Nat.zero_le C) hC
  have bit := G33.readSpan row (Nat.zero_le Z) hZ
  change (!(G33.cubeList p p).testBit ((C ^ 7 % p + p - ((117 * Z) % p)^5 % p) % p) ||
    ((tab >>> (C * p)) % 2 ^ p).testBit Z) = true at bit
  unfold Z C at bit
  rw [eq,G33.res_sub hp heq,G33.cubeBit hz,Bool.not_true,Bool.false_or] at bit
  exact bit

end QSG
