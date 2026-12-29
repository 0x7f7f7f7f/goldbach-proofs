import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeEdgePower

open Finset
noncomputable section
namespace EG02

def edges (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (open scoped Classical in
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
E)

theorem edge_pass {Y Z d P : ℕ} (s : Scale Y Z d P) (n a b p q : ℕ)
    (h : a*p+b*q=n) (hna : Y^2000 ≤ a*p) (hnb : Y^2000 ≤ b*q)
    (hn : n ≤ 75*Z*Y^2000) (hpp : p.Prime) (hqp : q.Prime)
    (hplo : Y^1456 < p) (hphi : p ≤ Y^1460) (hqlo : Y^1376 < q) (hqhi : q ≤ Y^1380) :
    ((a,b),(p,q)) ∈ edges n := by
  have hap : a*p ≤ n := (Nat.le_add_right (a*p) (b*q)).trans h.le
  have hbq : b*q ≤ n := (Nat.le_add_left (b*q) (a*p)).trans h.le
  have hlo := hna.trans hap
  have htop := Cube.edge_top s hn
  have hal : Y^540 ≤ a := Cube.factor_low s hna hphi rfl
  have hau : a ≤ Y^545 := Cube.factor_high s (hap.trans htop) hplo rfl
  have hbl : Y^620 ≤ b := Cube.factor_low s hnb hqhi rfl
  have hbu : b ≤ Y^625 := Cube.factor_high s (hbq.trans htop) hqlo rfl
  have ha := Cube.factor_pos s hal
  have hb := Cube.factor_pos s hbl
  have hj1 : (a,b) ∈ Icc 1 n ×ˢ Icc 1 n :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right a hpp.pos).trans hap⟩,
      mem_Icc.mpr ⟨hb,(Nat.le_mul_of_pos_right b hqp.pos).trans hbq⟩⟩
  have hj2 : (p,q) ∈ Icc 1 n ×ˢ Icc 1 n :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨hpp.pos,(Nat.le_mul_of_pos_left p ha).trans hap⟩,
      mem_Icc.mpr ⟨hqp.pos,(Nat.le_mul_of_pos_left q hb).trans hbq⟩⟩
  have hpq : q < p := (powUp hqhi s.hy (by decide : 1380 ≤ 1456)).trans_lt hplo
  have hp2 : n < p^2 := Cube.large_power s htop hplo.le (by decide)
  have hq2 : n < q^2 := Cube.large_power s htop hqlo.le (by decide)
  have ha4 : n < a^4 := Cube.large_power s htop hal (by decide)
  have hb3 : b^3 ≤ n := Cube.small_power s hlo hbu (by decide)
  have hm := Cube.edge_floor s hlo hn
  have hleft := hm.trans_le hna
  have hright := lt_of_lt_of_eq (Nat.add_lt_add_left (hm.trans_le hnb) (a*p)) h
  unfold edges
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hj1,hj2⟩, h, hpq.ne', hpp, hqp, hp2, hq2,
    hleft, hright, ha4, hb3, Cube.factor_gap s hlo hn hau hbl (by decide)⟩

end EG02
