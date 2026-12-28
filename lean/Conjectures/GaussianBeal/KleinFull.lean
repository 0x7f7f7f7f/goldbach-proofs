import Conjectures.GaussianBeal.KleinFull.GeomThree
import Mathlib
import Conjectures.GaussianBeal.KleinFull.Height
import Conjectures.GaussianBeal.KleinFull.Assemble
import Conjectures.GaussianBeal.KleinFull.Zero
import Conjectures.GaussianBeal.KleinFull.CZero
import Conjectures.GaussianBeal.KleinFull.Geom
import Conjectures.GaussianBeal.KleinFull.GeomRecovery
import Conjectures.GaussianBeal.KleinFull.Pi
import Conjectures.GaussianBeal.KleinFull.Support
import Conjectures.GaussianBeal.KleinFull.Accept0
import Conjectures.GaussianBeal.KleinFull.Accept1
import Conjectures.GaussianBeal.KleinFull.Accept2

namespace GKlein.Cub.Book
theorem accepted : Clean points := (both (both (both (both (both ok0 (both ok1 ok2)) (both ok3 (both ok4 ok5))) (both (both ok6 (both ok7 ok8)) (both ok9 (both ok10 ok11)))) (both (both (both ok12 (both ok13 ok14)) (both ok15 (both ok16 ok17))) (both (both ok18 (both ok19 ok20)) (both ok21 (both ok22 ok23))))) (both (both (both (both ok24 (both ok25 ok26)) (both ok27 (both ok28 ok29))) (both (both ok30 (both ok31 ok32)) (both ok33 (both ok34 ok35)))) (both (both (both ok36 (both ok37 ok38)) (both ok39 (both ok40 ok41))) (both (both ok42 (both ok43 ok44)) (both (both ok45 ok46) (both ok47 ok48))))))
end GKlein.Cub.Book

namespace GKlein.Cub

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 50000 in
private theorem zero_in_book :
    AtZero.pairs.all (fun r => Book.covered r.1 r.2) = true := by decide +kernel

private theorem book {x y z : G} (b : Bound z x) (hr : 0≤z.re) (hi : 0≤z.im)
    (hy : y^2=x^3+z^5) (high : dy ∣ z → dy ∣ x → dy^10 ∣ x)
    (h3 : (3:G) ∣ z → (3:G) ∣ x → (3:G)^4 ∣ z) : Book.covered z x=true := by
  obtain ⟨f,p,q,hf,hit⟩ := classify ((Metric.nz z).mp b.hc) hy
  rcases hf with ⟨ha,hb,hc⟩|⟨hz,_⟩
  · obtain ⟨i,hl,hm⟩ := Candidates.complete z f p q b.hc b.cc hr hi ha hb hc hit
    have hne : f.a ≠ 0 := by
      intro he
      have hp := ha.1
      rw [he,Zsqrtd.re_zero] at hp
      exact lt_irrefl _ hp
    exact Rows.complete i (Nat.zero_le i) hl z x f p q hm ⟨b,hit,hne,high,fun _ hp hz hx => (GKlein.Support.valuation hp hz hx hy).2.1,h3⟩
  · have hz' := AtZero.mem (AtZero.cover b hr hi hit hz)
    exact List.all_eq_true.mp zero_in_book (z,x) hz'

end GKlein.Cub

namespace GKlein.Ed
open GKlein.Cub

private lemma nn (P : Point) : 0 ≤ len P := by
  unfold len;positivity

private lemma short_z (P : Point) (h : len P ≤ 11/10) : ‖Z P‖ ≤ 570 :=
  (angleZ P).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn P) h 6)
    (by norm_num : (0:ℝ)≤321)).trans (by norm_num))

private lemma short_y (P : Point) (h : len P ≤ 11/10) : ‖Y P‖ ≤ 63000 :=
  (angleY P).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn P) h 10)
    (by norm_num : (0:ℝ)≤24000)).trans (by norm_num))

private lemma exceptional (s : State) (he : s.η^2=1 ∨ s.η^2=(dy:ℂ))
    (hz : Z s.P=0) : False := by
  have hy := short_y s.P s.hp
  have hx : ‖X s.P‖ ≤ 63000^2 := by
    have hu := syzygy s.P
    rw [hz,zero_pow (by decide : 5≠0),zero_add] at hu
    have eq : X s.P^2= -(Y s.P^3) := by linear_combination hu
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← norm_pow,eq,norm_neg,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hy 3).trans (by norm_num)
  have hR : ‖Z s.R‖ ≤ 5015625 :=
    (angleZ s.R).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn s.R) s.hr 6)
      (by norm_num : (0:ℝ)≤321)).trans (by norm_num))
  exact CZero.close s.hd s.hi s.hp s.hr hz he s.hm s.hn hy hx hR
    s.ha s.hb s.hc s.hab s.hac s.hbc s.ea s.eb s.ec

private lemma stop (s₀ : State) (he₀ : s₀.η^2=1 ∨ s₀.η^2=(dy:ℂ)) : False := by
  by_cases h : Z s₀.P=0
  · exact exceptional s₀ he₀ h
  obtain ⟨s,x,y,z,hz,hx,hy,hz0,hr,hi,hs,hn,e,he,hl,hu⟩ := normalize s₀ he₀ h
  have eq : y^2=x^3+z^5 := by
    apply GaussianInt.toComplex_injective
    simp only [map_pow,map_add]
    have t := syzygy s.P
    rw [hz,hx,hy] at t
    linear_combination t
  have hc : N z ≤ 570^2 := by
    have hh := short_z s.P s.hp
    rw [hz,norm_neg] at hh
    have hp := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [← Least.castN] at hp
    exact_mod_cast hp
  have hb : N x ≤ 63000^2 := by
    have hh := short_y s.P s.hp
    rw [hx,norm_neg] at hh
    have hp := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [← Least.castN] at hp
    exact_mod_cast hp
  have hπ : dy ∣ z → dy ∣ x → dy^6 ∣ z ∧ dy^10 ∣ x := by
    intro ht hv
    have hp := s.hπ (-z) (-x) (by rw [hz,map_neg]) (by rw [hx,map_neg])
      (dvd_neg.mpr ht) (dvd_neg.mpr hv)
    exact ⟨dvd_neg.mp hp.1,dvd_neg.mp hp.2⟩
  have bd := Support.bound s.hd s.hi hz hx ((Metric.nz z).mpr hz0) hc hb (fun a b => (hπ a b).1)
  exact Book.close Book.accepted s x y z hz hx hy hz0 hr hi hs hn e he hl hu eq
    (GKlein.Cub.book bd hr hi eq (fun a b => (hπ a b).2)
      (fun a b => (threeBound s e he hl hu z x hz hx a b).1))

private lemma scaled (T : Point) (h : len T ≤ 11/10*Real.sqrt 2) :
    ∃ η : ℂ, η^2=(dy:ℂ) ∧ len (dil η⁻¹ T)≤11/10 := by
  obtain ⟨η,he⟩ := IsAlgClosed.exists_pow_nat_eq (dy:ℂ) (n:=2) (by decide)
  have ht : ‖η‖^2=Real.sqrt 2 := by
    rw [← norm_pow,he,← Real.sqrt_sq (norm_nonneg _),←Least.castN]
    norm_num [show N dy=2 by decide]
  have hh : len (dil η⁻¹ T) = (‖η‖^2)⁻¹*len T := by
    simp only [len,dil,norm_mul,norm_inv,mul_pow,inv_pow,mul_add]
  refine ⟨η,he,?_⟩
  rw [hh,ht,inv_mul_le_iff₀ (by positivity),mul_comm]
  exact h

private lemma back (R U : Point) (s t p q e : GaussianInt)
    (hd : s*q-t*p=1) (η : ℂ) (he : η^2=(e:ℂ)) (hne : η≠0) :
    let P := dil η⁻¹ (add (dil s R) (dil t U))
    let Q := dil η (add (dil p R) (dil q U))
    dil η R = add (dil ((q*e:G):ℂ) P) (dil ((-t:G):ℂ) Q) := by
  have h := congrArg GaussianInt.toComplex hd
  simp only [map_sub,map_mul,map_one] at h
  have elim (a : ℂ) : (↑(q*e:G):ℂ)*(η⁻¹*a) = (q:ℂ)*η*a := by
    rw [map_mul,←he,sq]
    field_simp
  apply Point.ext
  · simp only [dil,add,elim,map_neg]
    linear_combination -(η*R.u)*h
  · simp only [dil,add,elim,map_neg]
    linear_combination -(η*R.v)*h

private lemma norm_n (P Q R : Point) (m n : GaussianInt) (η : ℂ)
    (hd : det P Q=1) (hp : len P ≤ 11/10) (hr : len R ≤5)
    (hm : dil η R=add (dil m P) (dil n Q)) (he : η^2=1 ∨ η^2=(dy:ℂ)) :
    N n ≤ 7 := by
  have ht : det P (dil η R)=(n:ℂ) := by
    rw [hm]
    unfold det at hd ⊢
    simp only [add,dil]
    linear_combination (n:ℂ)*hd
  have hw := (recoveryBounds hp hr he).1
  rw [ht,←Least.castN] at hw
  have hn : (N n:ℝ)<((8:ℕ):ℝ) := lt_of_le_of_lt hw (by norm_num)
  exact Nat.le_of_lt_succ (by exact_mod_cast hn : N n<8)

set_option maxHeartbeats 3000000 in
theorem finish (a b c : GaussianInt)
    (ha : 2≤N a) (hb : 2≤N b) (hc : 2≤N c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h : a^3+b^4=c^5) : False := by
  have eq : (-c)^5+a^3+(b^2)^2=0 := by linear_combination h
  have hcn : -c≠0 := neg_ne_zero.mpr ((Metric.nz c).mp (by omega))
  have han := (Metric.nz a).mp (by omega)
  have cop := hac.neg_right
  obtain ⟨R,U,hd,ec,ea,eb,f,u,v,hf,hz,hy⟩ := integral_lift_plus (b^2) a (-c) hcn han cop eq
  rw [map_neg] at ec
  rw [map_pow] at eb
  obtain ⟨hB,hC⟩ := GKlein.height a b c ha hb hc hab hac hbc h
  have hr := origBound eb ec hB hC
  obtain ⟨r,choose⟩ := GKlein.Pi.select R U hd f hf (b^2) a (-c) u v cop eq hz hy
  obtain ⟨s,t,⟨i,j,bez⟩,hs⟩ := shortColumn R U hd 1 (-r)
  let p := -j
  let q := i
  have hdet : s*q-t*p=1 := by unfold p q;linear_combination bez
  let T := add (dil s R) (dil t U)
  obtain ⟨η,hη,hp⟩ : ∃ η : ℂ,
      (η=1 ∨ (η^2=(dy:ℂ) ∧ dy ∣ s-r*t)) ∧ len (dil η⁻¹ T)≤11/10 := by
    rcases hs with ht | ⟨hw,ht⟩
    · exact ⟨1,Or.inl rfl,by simpa only [inv_one,dil_one] using ht⟩
    · obtain ⟨η,hη,hp⟩ := scaled T ht
      change dy ∣ 1*s+(-r)*t at hw
      rw [one_mul,neg_mul,← sub_eq_add_neg] at hw
      exact ⟨η,Or.inr ⟨hη,hw⟩,hp⟩
  have he : η^2=1 ∨ η^2=(dy:ℂ) := hη.imp (fun h₁ => by rw [h₁,one_pow]) And.left
  have hne : η≠0 := by
    intro h₀
    rcases he with h₁ | h₁
    · rw [h₀] at h₁;norm_num at h₁
    · have hn : (dy:ℂ)≠0 := mt GaussianInt.toComplex_eq_zero.mp (by decide : dy≠0)
      exact hn (by rw [←h₁,h₀];norm_num)
  obtain ⟨e,ee⟩ : ∃ e : GaussianInt, η^2=(e:ℂ) := by
    rcases he with h₁ | h₁
    · exact ⟨1,by rw [h₁,map_one]⟩
    · exact ⟨dy,h₁⟩
  let P := dil η⁻¹ T
  let Q := dil η (add (dil p R) (dil q U))
  obtain ⟨h₁,h₂,h₃⟩ := choose s t p q hdet η hη
  have hm := back R U s t p q e hdet η ee hne
  have hn := norm_n P Q R (q*e) (-t) η h₁ hp hr hm he
  exact stop ⟨P,Q,R,η,q*e,-t,a,b,c,h₁,h₂,hp,hr,hm,hn,ha,hb,hc,hab,hac,hbc,ea,eb,ec,h₃⟩ he

end GKlein.Ed

theorem Conjectures.GaussianBeal.KleinFull : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 4 ≠ c ^ 5) := by
  exact GKlein.Ed.finish
