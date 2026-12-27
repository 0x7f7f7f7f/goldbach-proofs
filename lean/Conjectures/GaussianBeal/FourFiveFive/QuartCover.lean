import Conjectures.GaussianBeal.FourFiveFive.QuartGrid0
import Conjectures.GaussianBeal.FourFiveFive.QuartGrid1
import Conjectures.GaussianBeal.FourFiveFive.QuartGrid2
import Conjectures.GaussianBeal.FourFiveFive.QuartGrid3
import Conjectures.GaussianBeal.FourFiveFive.QuartGrid4
import Conjectures.GaussianBeal.FourFiveFive.QuartGrid5
import Conjectures.GaussianBeal.FourFiveFive.QuartGrid6
import Conjectures.GaussianBeal.FourFiveFive.QuartGrid7
import Conjectures.GaussianBeal.FourFiveFive.QuartGrid8
import Conjectures.GaussianBeal.FourFiveFive.QuartGrid9

namespace QuartPair
open GaussianBealOdd
open Twin (readSpan spanB div5)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def rows : List Row := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,row80,row81,row82,row83,row84,row85,row86,row87,row88,row89,row90,row91,row92,row93,row94,row95,row96,row97,row98,row99,row100,row101,row102,row103,row104,row105,row106,row107,row108,row109,row110,row111,row112,row113,row114,row115,row116,row117,row118,row119,row120,row121,row122,row123,row124,row125,row126,row127,row128,row129,row130,row131,row132,row133,row134,row135,row136,row137,row138,row139,row140,row141,row142,row143,row144,row145,row146,row147,row148,row149,row150,row151,row152,row153,row154,row155,row156,row157,row158,row159,row160,row161,row162,row163,row164,row165,row166,row167,row168,row169,row170,row171,row172,row173,row174,row175,row176,row177,row178,row179,row180,row181,row182,row183,row184,row185,row186,row187,row188,row189,row190,row191,row192,row193,row194,row195,row196,row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208,row209,row210,row211,row212,row213,row214,row215,row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239,row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem allRows : ∀ t ∈ rows, Complete t := by
  simp only [rows,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨proof0,proof1,proof2,proof3,proof4,proof5,proof6,proof7,proof8,proof9,proof10,proof11,proof12,proof13,proof14,proof15,proof16,proof17,proof18,proof19,proof20,proof21,proof22,proof23,proof24,proof25,proof26,proof27,proof28,proof29,proof30,proof31,proof32,proof33,proof34,proof35,proof36,proof37,proof38,proof39,proof40,proof41,proof42,proof43,proof44,proof45,proof46,proof47,proof48,proof49,proof50,proof51,proof52,proof53,proof54,proof55,proof56,proof57,proof58,proof59,proof60,proof61,proof62,proof63,proof64,proof65,proof66,proof67,proof68,proof69,proof70,proof71,proof72,proof73,proof74,proof75,proof76,proof77,proof78,proof79,proof80,proof81,proof82,proof83,proof84,proof85,proof86,proof87,proof88,proof89,proof90,proof91,proof92,proof93,proof94,proof95,proof96,proof97,proof98,proof99,proof100,proof101,proof102,proof103,proof104,proof105,proof106,proof107,proof108,proof109,proof110,proof111,proof112,proof113,proof114,proof115,proof116,proof117,proof118,proof119,proof120,proof121,proof122,proof123,proof124,proof125,proof126,proof127,proof128,proof129,proof130,proof131,proof132,proof133,proof134,proof135,proof136,proof137,proof138,proof139,proof140,proof141,proof142,proof143,proof144,proof145,proof146,proof147,proof148,proof149,proof150,proof151,proof152,proof153,proof154,proof155,proof156,proof157,proof158,proof159,proof160,proof161,proof162,proof163,proof164,proof165,proof166,proof167,proof168,proof169,proof170,proof171,proof172,proof173,proof174,proof175,proof176,proof177,proof178,proof179,proof180,proof181,proof182,proof183,proof184,proof185,proof186,proof187,proof188,proof189,proof190,proof191,proof192,proof193,proof194,proof195,proof196,proof197,proof198,proof199,proof200,proof201,proof202,proof203,proof204,proof205,proof206,proof207,proof208,proof209,proof210,proof211,proof212,proof213,proof214,proof215,proof216,proof217,proof218,proof219,proof220,proof221,proof222,proof223,proof224,proof225,proof226,proof227,proof228,proof229,proof230,proof231,proof232,proof233,proof234,proof235,proof236,proof237,proof238,proof239,proof240,proof241,proof242,proof243,proof244,proof245,proof246,proof247,proof248,proof249,proof250,proof251,proof252,proof253,proof254,proof255,proof256,proof257,proof258,proof259⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def checkCell (j n u v : ℕ) : Bool :=
  decide (4*1261^2 < N (div5 j)^3*(u^2+v^2)^4) ||
  rows.any (fun t => t.j==j && t.n==n && t.u==u && t.v==v)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem allCovered :
    spanB (fun j => spanB (fun n => spanB (fun u =>
      spanB (checkCell j n u) 0 8) 1 7) 0 4) 0 4 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem covered {j n u v : ℕ}
    (hj : j < 4) (hn : n < 4) (hl : 1 ≤ u) (hu : u ≤ 7) (hv : v ≤ 7)
    (h : N (div5 j)^3*(u^2+v^2)^4 ≤ 4*1261^2) : Complete ⟨j,n,u,v⟩ := by
  have cj := readSpan allCovered (Nat.zero_le j) (by omega)
  have cn := readSpan cj (Nat.zero_le n) (by omega)
  have cu := readSpan cn hl (by omega)
  have cv := readSpan cu (Nat.zero_le v) (by omega)
  simp only [checkCell,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at cv
  rcases cv with nope|⟨⟨j',n',u',v'⟩,hm,⟨⟨⟨ej,en⟩,eu⟩,ev⟩⟩
  · omega
  simp only at ej en eu ev
  subst j' n' u' v'
  exact allRows _ hm

end QuartPair
