import Conjectures.GaussianBeal.FiveFivePrime.TwinGrid0
import Conjectures.GaussianBeal.FiveFivePrime.TwinGrid1
import Conjectures.GaussianBeal.FiveFivePrime.TwinGrid2
import Conjectures.GaussianBeal.FiveFivePrime.TwinGrid3
import Conjectures.GaussianBeal.FiveFivePrime.TwinGrid4

namespace Twin
open GaussianBealOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def rows : List Row := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,row80,row81]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem allRows : ∀ t ∈ rows, Complete t := by
  simp only [rows,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true]
  exact ⟨proof0,proof1,proof2,proof3,proof4,proof5,proof6,proof7,proof8,proof9,proof10,proof11,proof12,proof13,proof14,proof15,proof16,proof17,proof18,proof19,proof20,proof21,proof22,proof23,proof24,proof25,proof26,proof27,proof28,proof29,proof30,proof31,proof32,proof33,proof34,proof35,proof36,proof37,proof38,proof39,proof40,proof41,proof42,proof43,proof44,proof45,proof46,proof47,proof48,proof49,proof50,proof51,proof52,proof53,proof54,proof55,proof56,proof57,proof58,proof59,proof60,proof61,proof62,proof63,proof64,proof65,proof66,proof67,proof68,proof69,proof70,proof71,proof72,proof73,proof74,proof75,proof76,proof77,proof78,proof79,proof80,proof81⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def checkCell (r j u v : ℕ) : Bool :=
  decide (2^33 ≤ (N (div5 j))^(r-1)*(u^2+v^2)^r) ||
  rows.any (fun t => t.r==r && t.j==j && t.u==u && t.v==v &&
    decide (2^129 ≤ N (div5 t.j)*(t.k^2)^t.r))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def checkExponent (r : ℕ) : Bool :=
  !decide (Nat.Prime r) ||
    spanB (fun j => spanB (fun u => spanB (checkCell r j u) 0 6) 1 5) 0 4

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cover_ok : spanB checkExponent 7 145 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem covered {r j u v : ℕ} (hp : Nat.Prime r) (hr : 7 ≤ r) (hr' : r < 152)
    (hj : j < 4) (hl : 1 ≤ u) (hu : u ≤ 5) (hv : v ≤ 5)
    (hn : N (div5 j) ^ (r-1)*(u^2+v^2)^r < 2^33) :
    ∃ k : ℕ, Complete ⟨r,j,u,v,k⟩ ∧ 2^129 ≤ N (div5 j)*(k^2)^r := by
  have h := readSpan cover_ok hr (by omega)
  simp only [checkExponent,hp,decide_true,Bool.not_true,Bool.false_or] at h
  have cj := readSpan h (Nat.zero_le j) (by omega)
  have cu := readSpan cj hl (by omega)
  have cv := readSpan cu (Nat.zero_le v) (by omega)
  simp only [checkCell,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at cv
  rcases cv with nope|⟨⟨r',j',u',v',k⟩,hm,⟨⟨⟨⟨er,ej⟩,eu⟩,ev⟩,hk⟩⟩
  · omega
  simp only at er ej eu ev hk
  subst r' j' u' v'
  exact ⟨k,allRows _ hm,hk⟩

end Twin
