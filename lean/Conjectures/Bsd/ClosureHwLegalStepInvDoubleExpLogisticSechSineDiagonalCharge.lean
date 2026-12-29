import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly
open MeasureTheory

theorem auxUniform139 (ξ ω φ Ξ Ω Φ τ γ gap pval mass N κ : ℝ)
    (hξnn139 : (0 : ℝ) ≤ ξ) (hωnn139 : (0 : ℝ) ≤ ω)
    (hφnn139 : (0 : ℝ) ≤ φ) (hτpos : (0 : ℝ) < τ)
    (hξτge139 : (1 : ℝ) ≤ ξ / τ) (hleXi139 : ξ ≤ Ξ)
    (hleOm139 : ω ≤ Ω) (hlePhi139 : φ ≤ Φ)
    (hmassnn : (0 : ℝ) ≤ mass) (hκnn139 : (0 : ℝ) ≤ κ)
    (hcoeff139 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass +
        (1 + Real.exp (-gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          (κ * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ)) :
    2 * (1 + Real.exp (-gap)) * Real.sqrt pval * ξ *
          ((ω * ξ) / (1 - Real.exp (-τ))) * mass +
        (1 + Real.exp (-gap / 2)) * (24 * (φ * ξ) * ξ *
          (κ * (2 * (ξ / τ) - 1)) *
          ((ω * ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ) := by
  have hXinn139 : (0 : ℝ) ≤ Ξ := le_trans hξnn139 hleXi139
  have hOmnn139 : (0 : ℝ) ≤ Ω := le_trans hωnn139 hleOm139
  have hPhinn139 : (0 : ℝ) ≤ Φ := le_trans hφnn139 hlePhi139
  have hden139 : (0 : ℝ) < 1 - Real.exp (-τ) := by
    have h1 : Real.exp (-τ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hτpos])
    linarith only [h1]
  have hquot139 : (ω * ξ) / (1 - Real.exp (-τ)) ≤
      (Ω * Ξ) / (1 - Real.exp (-τ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hleOm139 hleXi139 hξnn139 hOmnn139)
      (inv_nonneg.mpr hden139.le)
  have hquotnn139 : (0 : ℝ) ≤ (ω * ξ) / (1 - Real.exp (-τ)) :=
    div_nonneg (mul_nonneg hωnn139 hξnn139) hden139.le
  have hξτle139 : ξ / τ ≤ Ξ / τ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hleXi139
      (inv_nonneg.mpr hτpos.le)
  have hquadnn139 : (0 : ℝ) ≤ κ * (2 * (ξ / τ) - 1) :=
    mul_nonneg hκnn139 (by linarith only [hξτge139])
  have hquad139 : κ * (2 * (ξ / τ) - 1) ≤
      κ * (2 * (Ξ / τ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hξτle139]) hκnn139
  have hCnn139 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-gap)) *
      Real.sqrt pval :=
    mul_nonneg (mul_nonneg (by norm_num)
      (by linarith only [Real.exp_pos (-gap)])) (Real.sqrt_nonneg _)
  have hfactornn139 : (0 : ℝ) ≤ 1 + Real.exp (-gap / 2) := by
    linarith only [Real.exp_pos (-gap / 2)]
  have hfirst139 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * ξ *
        ((ω * ξ) / (1 - Real.exp (-τ))) * mass ≤
      2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul_of_nonneg_left hleXi139 hCnn139)
        hquot139 hquotnn139 (mul_nonneg hCnn139 hXinn139))
      hmassnn
  have hpre139 : 24 * (φ * ξ) * ξ ≤ 24 * (Φ * Ξ) * Ξ :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left
        (mul_le_mul hlePhi139 hleXi139 hξnn139 hPhinn139)
        (by norm_num))
      hleXi139 hξnn139
      (mul_nonneg (by norm_num) (mul_nonneg hPhinn139 hXinn139))
  have hprenn139 : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ :=
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hPhinn139 hXinn139)) hXinn139
  have hsecond139 : (1 + Real.exp (-gap / 2)) *
        (24 * (φ * ξ) * ξ * (κ * (2 * (ξ / τ) - 1)) *
          ((ω * ξ) / (1 - Real.exp (-τ)))) ≤
      (1 + Real.exp (-gap / 2)) * (24 * (Φ * Ξ) * Ξ *
        (κ * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul
        (mul_le_mul hpre139 hquad139 hquadnn139 hprenn139)
        hquot139 hquotnn139
        (mul_nonneg hprenn139 (le_trans hquadnn139 hquad139)))
      hfactornn139
  linarith only [hfirst139, hsecond139, hcoeff139]

theorem auxRelative140 (Ξ Ω Φ τ γ gap pval mass N u v y z : ℝ)
    (hΞnn140 : (0 : ℝ) ≤ Ξ) (hΩnn140 : (0 : ℝ) ≤ Ω)
    (hΦnn140 : (0 : ℝ) ≤ Φ) (hτpos : (0 : ℝ) < τ)
    (hγnn140 : (0 : ℝ) ≤ γ) (hΞτge140 : (1 : ℝ) ≤ Ξ / τ)
    (hu140 : u ≤ gap) (hv140 : gap ≤ v)
    (hpvalnn140 : (0 : ℝ) ≤ pval) (hy140 : pval ≤ y)
    (hmassnn : (0 : ℝ) ≤ mass) (hz140 : mass ≤ z)
    (hN140 : (1 : ℝ) ≤ 2 - 2 / N)
    (hcoeff140 : 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τ))) * z +
        (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-v / 2)) * γ) :
    2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass +
        (1 + Real.exp (-gap / 2)) * (24 * (Φ * Ξ) * Ξ *
          ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
        (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ) := by
  have hden140 : (0 : ℝ) < 1 - Real.exp (-τ) := by
    have h1 : Real.exp (-τ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hτpos])
    linarith only [h1]
  have hquotnn140 : (0 : ℝ) ≤ (Ω * Ξ) / (1 - Real.exp (-τ)) :=
    div_nonneg (mul_nonneg hΩnn140 hΞnn140) hden140.le
  have hexp140 : Real.exp (-gap) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by linarith only [hu140])
  have hexphalf140 : Real.exp (-gap / 2) ≤ Real.exp (-u / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hu140])
  have hexpv140 : Real.exp (-v / 2) ≤ Real.exp (-gap / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hv140])
  have hsqrt140 : Real.sqrt pval ≤ Real.sqrt y :=
    Real.sqrt_le_sqrt hy140
  have hAnn140 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) :=
    mul_nonneg (by norm_num)
      (by linarith only [Real.exp_pos (-u)])
  have hstep140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y :=
    mul_le_mul (by linarith only [hexp140]) hsqrt140
      (Real.sqrt_nonneg _) hAnn140
  have hstepXi140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ :=
    mul_le_mul_of_nonneg_right hstep140 hΞnn140
  have hstepQ140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) :=
    mul_le_mul_of_nonneg_right hstepXi140 hquotnn140
  have hprefixnn140 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) *
      Real.sqrt y * Ξ * ((Ω * Ξ) / (1 - Real.exp (-τ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hAnn140 (Real.sqrt_nonneg _))
      hΞnn140) hquotnn140
  have hfirst140 : 2 * (1 + Real.exp (-gap)) * Real.sqrt pval * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) * mass ≤
      2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-τ))) * z :=
    mul_le_mul hstepQ140 hz140 hmassnn hprefixnn140
  have hquadnn140 : (0 : ℝ) ≤ (Ξ / τ) * (2 * (Ξ / τ) - 1) :=
    mul_nonneg (by linarith only [hΞτge140])
      (by linarith only [hΞτge140])
  have hKnn140 : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ *
      ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
      ((Ω * Ξ) / (1 - Real.exp (-τ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hΦnn140 hΞnn140)) hΞnn140) hquadnn140) hquotnn140
  have hsecond140 : (1 + Real.exp (-gap / 2)) *
        (24 * (Φ * Ξ) * Ξ * ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-τ)))) ≤
      (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ *
        ((Ξ / τ) * (2 * (Ξ / τ) - 1)) *
        ((Ω * Ξ) / (1 - Real.exp (-τ)))) :=
    mul_le_mul_of_nonneg_right (by linarith only [hexphalf140]) hKnn140
  have hNfactor140 : (1 : ℝ) ≤ 2 - 2 / N := hN140
  have hγle140 : γ ≤ (2 - 2 / N) * γ := by
    have h1 := mul_le_mul_of_nonneg_right hNfactor140 hγnn140
    simpa only [one_mul] using h1
  have hRHS140 : (1 + Real.exp (-v / 2)) * γ ≤
      (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * γ) :=
    le_trans
      (mul_le_mul_of_nonneg_right (by linarith only [hexpv140]) hγnn140)
      (mul_le_mul_of_nonneg_left hγle140
        (by linarith only [Real.exp_pos (-gap / 2)]))
  linarith only [hfirst140, hsecond140, hcoeff140, hRHS140]

theorem auxGear142 (Ξ Ω Φ δ g u v y z κ : ℝ)
    (hΞnn142 : (0 : ℝ) ≤ Ξ) (hΩnn142 : (0 : ℝ) ≤ Ω)
    (hΦnn142 : (0 : ℝ) ≤ Φ) (hδpos142 : (0 : ℝ) < δ)
    (hΞδge142 : (1 : ℝ) ≤ Ξ / δ) (hznn142 : (0 : ℝ) ≤ z)
    (hκnn142 : (0 : ℝ) ≤ κ)
    (hcoeff142 : 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
          ((Ω * Ξ) / (1 - Real.exp (-δ))) * z +
        (1 + Real.exp (-u / 2)) * (24 * (Φ * Ξ) * Ξ *
          (κ * (2 * (Ξ / δ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-δ)))) ≤
        (1 + Real.exp (-v / 2)) * g) :
    (0 : ℝ) ≤ g := by
  have hden142 : (0 : ℝ) < 1 - Real.exp (-δ) := by
    have h1 : Real.exp (-δ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hδpos142])
    linarith only [h1]
  have hquotnn142 : (0 : ℝ) ≤ (Ω * Ξ) / (1 - Real.exp (-δ)) :=
    div_nonneg (mul_nonneg hΩnn142 hΞnn142) hden142.le
  have hquadnn142 : (0 : ℝ) ≤ κ * (2 * (Ξ / δ) - 1) :=
    mul_nonneg hκnn142 (by linarith only [hΞδge142])
  have hPnn142 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (by linarith only [Real.exp_pos (-u)])) (Real.sqrt_nonneg _)) hΞnn142
  have hfirstnn142 : (0 : ℝ) ≤ 2 * (1 + Real.exp (-u)) * Real.sqrt y * Ξ *
        ((Ω * Ξ) / (1 - Real.exp (-δ))) * z :=
    mul_nonneg (mul_nonneg hPnn142 hquotnn142) hznn142
  have hprefixnn142 : (0 : ℝ) ≤ 24 * (Φ * Ξ) * Ξ :=
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hΦnn142 hΞnn142)) hΞnn142
  have hsecondnn142 : (0 : ℝ) ≤ (1 + Real.exp (-u / 2)) *
        (24 * (Φ * Ξ) * Ξ * (κ * (2 * (Ξ / δ) - 1)) *
          ((Ω * Ξ) / (1 - Real.exp (-δ)))) :=
    mul_nonneg (by linarith only [Real.exp_pos (-u / 2)])
      (mul_nonneg (mul_nonneg hprefixnn142 hquadnn142) hquotnn142)
  have hprodnn142 : (0 : ℝ) ≤ (1 + Real.exp (-v / 2)) * g :=
    le_trans (by linarith only [hfirstnn142, hsecondnn142]) hcoeff142
  by_contra hg142
  push_neg at hg142
  have hneg142 : (1 + Real.exp (-v / 2)) * g < 0 :=
    mul_neg_of_pos_of_neg
      (by linarith only [Real.exp_pos (-v / 2)]) hg142
  linarith only [hprodnn142, hneg142]

theorem Conjectures.Bsd.ClosureHwLegalStepInvDoubleExpLogisticSechSineDiagonalCharge : ∀{I E:Type}[Fintype I][Fintype E][Nonempty I](S:Set Nat.Primes)(θ:Nat.Primes→ℝ)(R:Conjectures.Bsd.SeedTests.Window.Tracks S θ)(L:OAI.NumberTheory.RankCircuits.Assembly.Layout I E)(χ:Conjectures.Bsd.SeedTests.Window.Color){r:ℝ}(G:OAI.NumberTheory.RankCircuits.Assembly.Gear r),L.Legal S→(min (max (∑i,(L.slot (i,false)).m*(L.slot (i,false)).m*(L.slot (i,false)).b*(L.slot (i,false)).b*(1-Real.exp (-(L.slot (i,false)).ℓ))*((Real.sin (L.slot (i,false)).ℓ)^2/(2+(L.slot (i,false)).ℓ^2)^3/(1+Real.log (1+(L.slot (i,false)).ℓ))*Real.exp (-Real.sqrt (L.slot (i,false)).ℓ)/Real.cosh (L.slot (i,false)).ℓ/(1+Real.exp (-(L.slot (i,false)).ℓ))*Real.exp (-Real.exp (1/(L.slot (i,false)).ℓ)))) |L.reward R χ|) L.mass)/(1+Real.exp (-L.ret.gap/2))≤(1+Real.exp (-L.ret.gap/2))*((2-2/L.d.N)*G.g)*L.mass→(∑i,|(L.slot (i,false)).b*(L.slot (i,false)).ℓ|/(1-Real.exp (-(L.slot (i,false)).ℓ)))≤(∑i,|(L.slot (i,false)).b*(L.slot (i,false)).ℓ|)/(1-Real.exp (-(Finset.inf' Finset.univ Finset.univ_nonempty (fun i=>min (L.slot (i,false)).ℓ |(L.slot (i,false)).b|))))∧(∑i,|(L.slot (i,false)).m|)≤Finset.sup' Finset.univ Finset.univ_nonempty (fun i=>|(L.slot (i,false)).m|/|(L.slot (i,false)).b|)*(∑i,|(L.slot (i,false)).b|)∧↑(Fintype.card I)≤(∑i,|(L.slot (i,false)).b|)/Finset.inf' Finset.univ Finset.univ_nonempty (fun i=>min (L.slot (i,false)).ℓ |(L.slot (i,false)).b|)∧(((Finset.univ.filter (fun a=>(L.step a).low.2=false)).image (fun a=>(L.step a).q.1)).card:ℝ)≤((Finset.univ.image (fun a=>(L.step a).q.1)).card:ℝ)∧(∑a,24*(L.slot (L.step a).low).m*(L.slot (L.step a).high).m*(L.slot (L.step a).low).b*(L.slot (L.step a).high).b*(L.slot (L.step a).low).ℓ≤24*(∑i,|(L.slot (i,false)).m|)*(∑i,|(L.slot (i,false)).b|)*(((Finset.univ.image (fun a=>(L.step a).q.1)).card:ℝ)*(2*↑(Fintype.card I)-1))*(∑i,|(L.slot (i,false)).b*(L.slot (i,false)).ℓ|/(1-Real.exp (-(L.slot (i,false)).ℓ)))*L.mass)∧(∑a,(L.slot (L.step a).low).m*(L.slot (L.step a).low).b*(L.slot (L.step a).low).ℓ)≤((Finset.univ.image (fun a=>(L.step a).q.1)).card:ℝ)*(2*↑(Fintype.card I)-1)*((∑i,|(L.slot (i,false)).b*(L.slot (i,false)).ℓ|/(1-Real.exp (-(L.slot (i,false)).ℓ)))*L.mass)∧(1+Real.exp (-L.ret.gap/2))*(∑i,(L.slot (i,false)).m*(L.slot (i,false)).b*(L.slot (i,false)).ℓ)≤(∑i,|(L.slot (i,false)).b*(L.slot (i,false)).ℓ|/(1-Real.exp (-(L.slot (i,false)).ℓ)))*L.mass∧(∑a,(L.slot (L.step a).low).m*(L.slot (L.step a).high).m*(L.slot (L.step a).low).b*(L.slot (L.step a).high).b*(L.slot (L.step a).low).ℓ)≤(∑i,|(L.slot (i,false)).m|)*(∑i,|(L.slot (i,false)).b|)*(∑a,(L.slot (L.step a).low).m*(L.slot (L.step a).low).b*(L.slot (L.step a).low).ℓ)∧(min (max (∑i,(L.slot (i,false)).m*(L.slot (i,false)).m*(L.slot (i,false)).b*(L.slot (i,false)).b*(1-Real.exp (-(L.slot (i,false)).ℓ))*((Real.sin (L.slot (i,false)).ℓ)^2/(2+(L.slot (i,false)).ℓ^2)^3/(1+Real.log (1+(L.slot (i,false)).ℓ))*Real.exp (-Real.sqrt (L.slot (i,false)).ℓ)/Real.cosh (L.slot (i,false)).ℓ/(1+Real.exp (-(L.slot (i,false)).ℓ))*Real.exp (-Real.exp (1/(L.slot (i,false)).ℓ)))) |L.reward R χ|) L.mass)/(1+Real.exp (-L.ret.gap/2))^2≤(2-2/L.d.N)*G.g*L.mass∧L.reward R χ-L.cover≤(2-2/L.d.N)*G.g*L.mass+|L.reward R χ|∧0≤L.cover∧(∑i,|(L.slot (i,false)).b*(L.slot (i,false)).ℓ|)≤Finset.sup' Finset.univ Finset.univ_nonempty (fun i=>(L.slot (i,false)).ℓ)*(∑i,|(L.slot (i,false)).b|)∧(∀i,(Finset.inf' Finset.univ Finset.univ_nonempty (fun i=>min (L.slot (i,false)).ℓ |(L.slot (i,false)).b|))≤(L.slot (i,false)).ℓ)∧(∀i,(Finset.inf' Finset.univ Finset.univ_nonempty (fun i=>min (L.slot (i,false)).ℓ |(L.slot (i,false)).b|))≤|(L.slot (i,false)).b|)∧(∀i,|(L.slot (i,false)).m|≤Finset.sup' Finset.univ Finset.univ_nonempty (fun i=>|(L.slot (i,false)).m|/|(L.slot (i,false)).b|)*|(L.slot (i,false)).b|)∧(∃Ψ:ℝ,Ψ=(∑a,(L.slot (L.step a).low).m*(L.slot (L.step a).high).m*(L.slot (L.step a).low).b*(L.slot (L.step a).high).b*(L.slot (L.step a).low).ℓ)∧0≤Ψ∧Ψ≤(∑i,|(L.slot (i,false)).m|)*(∑i,|(L.slot (i,false)).b|)*(∑a,(L.slot (L.step a).low).m*(L.slot (L.step a).low).b*(L.slot (L.step a).low).ℓ))∧(∃μ ρ β:ℝ,0<μ∧(∀i,μ≤(L.slot (i,false)).ℓ)∧0≤ρ∧(∀i,|(L.slot (i,false)).m|≤ρ*|(L.slot (i,false)).b|)∧0<β∧(∀i,β≤|(L.slot (i,false)).b|)∧ρ≤Finset.sup' Finset.univ Finset.univ_nonempty (fun i=>|(L.slot (i,false)).m|/|(L.slot (i,false)).b|)∧Finset.inf' Finset.univ Finset.univ_nonempty (fun i=>min (L.slot (i,false)).ℓ |(L.slot (i,false)).b|)≤β∧Finset.inf' Finset.univ Finset.univ_nonempty (fun i=>min (L.slot (i,false)).ℓ |(L.slot (i,false)).b|)≤μ)∧(∑i,(L.slot (i,false)).b*((L.slot (i,false)).mass+(L.slot (i,true)).mass))≤(∑i,|(L.slot (i,false)).b|)*L.mass∧(∑i,(L.slot (i,false)).b*((L.slot (i,false)).mass+(L.slot (i,true)).mass))=(1+Real.exp (-L.ret.gap/2))*(∑i,(L.slot (i,false)).m*(L.slot (i,false)).b*(1-Real.exp (-(L.slot (i,false)).ℓ)))∧(∑i,(L.slot (i,false)).m*(L.slot (i,false)).b*(1-Real.exp (-(L.slot (i,false)).ℓ))*Real.exp (-(L.slot (i,false)).x/2))*(∑i,(L.slot (i,false)).m*(L.slot (i,false)).b*(L.slot (i,false)).ℓ*Real.exp ((L.slot (i,false)).x/2))≤Real.sqrt (L.ret.p.val:ℝ)*((∑i,(L.slot (i,false)).m*(L.slot (i,false)).b*(1-Real.exp (-(L.slot (i,false)).ℓ)))*(∑i,(L.slot (i,false)).m*(L.slot (i,false)).b*(L.slot (i,false)).ℓ))∧L.cover=2*(1+Real.exp (-L.ret.gap))*(∑i,(L.slot (i,false)).m*(L.slot (i,false)).b*(1-Real.exp (-(L.slot (i,false)).ℓ))*Real.exp (-(L.slot (i,false)).x/2))*(∑i,(L.slot (i,false)).m*(L.slot (i,false)).b*(L.slot (i,false)).ℓ*Real.exp ((L.slot (i,false)).x/2))∧L.mass=(1+Real.exp (-L.ret.gap/2))*(∑i,(L.slot (i,false)).m*(1-Real.exp (-(L.slot (i,false)).ℓ)))∧(∃κ:ℝ,κ=(2-2/L.d.N)*G.g∧(min (max (∑i,(L.slot (i,false)).m*(L.slot (i,false)).m*(L.slot (i,false)).b*(L.slot (i,false)).b*(1-Real.exp (-(L.slot (i,false)).ℓ))*((Real.sin (L.slot (i,false)).ℓ)^2/(2+(L.slot (i,false)).ℓ^2)^3/(1+Real.log (1+(L.slot (i,false)).ℓ))*Real.exp (-Real.sqrt (L.slot (i,false)).ℓ)/Real.cosh (L.slot (i,false)).ℓ/(1+Real.exp (-(L.slot (i,false)).ℓ))*Real.exp (-Real.exp (1/(L.slot (i,false)).ℓ)))) |L.reward R χ|) L.mass)/(1+Real.exp (-L.ret.gap/2))^2≤κ*L.mass∧0≤κ*L.mass)∧(∃α β γ δ ε ζ:ℝ,α=L.cover/L.mass∧β=|L.reward R χ|/L.mass∧γ=α/(2*(1+Real.exp (-L.ret.gap)))∧δ=(∑i,(L.slot (i,false)).m*(L.slot (i,false)).b*(1-Real.exp (-(L.slot (i,false)).ℓ))*Real.exp (-(L.slot (i,false)).x/2))/L.mass∧ε=(∑i,(L.slot (i,false)).m*(L.slot (i,false)).b*(L.slot (i,false)).ℓ*Real.exp ((L.slot (i,false)).x/2))∧γ=δ*ε∧ζ=(∑i,(L.slot (i,false)).m*(L.slot (i,false)).m*(L.slot (i,false)).b*(L.slot (i,false)).b*(1-Real.exp (-(L.slot (i,false)).ℓ))*((Real.sin (L.slot (i,false)).ℓ)^2/(2+(L.slot (i,false)).ℓ^2)^3/(1+Real.log (1+(L.slot (i,false)).ℓ))*Real.exp (-Real.sqrt (L.slot (i,false)).ℓ)/Real.cosh (L.slot (i,false)).ℓ/(1+Real.exp (-(L.slot (i,false)).ℓ))*Real.exp (-Real.exp (1/(L.slot (i,false)).ℓ))))/L.mass∧ζ≤γ∧0≤α∧0≤β∧0≤γ∧0≤δ∧0≤ε∧0≤ζ∧((min (max ζ β) 1)/(1+Real.exp (-L.ret.gap/2))^2≤(2-2/L.d.N)*G.g∨L.mass=0))∧(∃T:Finset Nat.Primes,(∀a,(L.step a).q.1∈T)∧(∀p∈T,∃a,(L.step a).q.1=p)∧↑T.card≤((Finset.univ.image (fun a=>(L.step a).q.1)).card:ℝ))∧(∃δ:ℝ,0<δ∧(∀i,δ≤(L.slot (i,false)).ℓ)∧(∀i,δ≤|(L.slot (i,false)).b|)∧(min (max (∑i,(L.slot (i,false)).m*(L.slot (i,false)).m*(L.slot (i,false)).b*(L.slot (i,false)).b*(1-Real.exp (-(L.slot (i,false)).ℓ))*((Real.sin (L.slot (i,false)).ℓ)^2/(2+(L.slot (i,false)).ℓ^2)^3/(1+Real.log (1+(L.slot (i,false)).ℓ))*Real.exp (-Real.sqrt (L.slot (i,false)).ℓ)/Real.cosh (L.slot (i,false)).ℓ/(1+Real.exp (-(L.slot (i,false)).ℓ))*Real.exp (-Real.exp (1/(L.slot (i,false)).ℓ)))) |L.reward R χ|) L.mass)/(1+Real.exp (-L.ret.gap/2))≤(1+Real.exp (-L.ret.gap/2))*((2-2/L.d.N)*G.g)*L.mass∧∀τ:ℝ,(∀i,τ≤(L.slot (i,false)).ℓ)→(∀i,τ≤|(L.slot (i,false)).b|)→τ≤δ)∧∀j,0<(L.slot j).b := by
  have hband : ∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (c : ℝ),
      (∫ t in q.band, c * Real.exp (-t)) =
        c * (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ))) := by
    intro q c
    have hderiv : ∀ t ∈ Set.uIcc q.x (q.x + q.ℓ),
        HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-t)) t := by
      intro t _
      simpa only [Pi.neg_def, Function.comp_def, mul_neg, mul_one, neg_neg]
        using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
    have hint : IntervalIntegrable (fun t => Real.exp (-t)) volume q.x (q.x + q.ℓ) :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable _ _
    unfold Strip.band
    rw [← intervalIntegral.integral_of_le (by linarith only [q.pos]),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hmassformula : ∀ q : OAI.NumberTheory.RankCircuits.Assembly.Strip,
      q.mass = q.m * (1 - Real.exp (-q.ℓ)) := by
    intro q
    have hfun : (∫ t in q.band, q.f t) =
        ∫ t in q.band, (q.m * Real.exp q.x) * Real.exp (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      unfold Strip.f
      rw [show q.x - t = q.x + (-t) by ring, Real.exp_add]
      ring
    unfold Strip.mass
    rw [hfun, hband]
    have h1 : Real.exp q.x * Real.exp (-q.x) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp q.x * Real.exp (-(q.x + q.ℓ)) = Real.exp (-q.ℓ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc q.m * Real.exp q.x * (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ)))
        = q.m * (Real.exp q.x * Real.exp (-q.x) -
            Real.exp q.x * Real.exp (-(q.x + q.ℓ))) := by ring
      _ = q.m * (1 - Real.exp (-q.ℓ)) := by rw [h1, h2]
  have hmomentplus : ∀ q : OAI.NumberTheory.RankCircuits.Assembly.Strip,
      q.moment (1 / 2) = q.m * q.b * Real.exp (q.x / 2) * q.ℓ := by
    intro q
    have hfun : (∫ t in q.band, q.f t * q.bankAt t * Real.exp ((1 / 2) * t)) =
        ∫ _t in q.band, q.m * q.b * Real.exp (q.x / 2) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      have hexp : Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
          Real.exp ((1 / 2) * t) = Real.exp (q.x / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      unfold Strip.f Strip.bankAt
      calc q.m * Real.exp (q.x - t) * (q.b * Real.exp ((t - q.x) / 2)) *
            Real.exp ((1 / 2) * t)
          = (q.m * q.b) * (Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
              Real.exp ((1 / 2) * t)) := by ring
        _ = q.m * q.b * Real.exp (q.x / 2) := by rw [hexp]
    unfold Strip.moment
    rw [hfun]
    unfold Strip.band
    rw [← intervalIntegral.integral_of_le (by linarith only [q.pos]),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hmomentminus : ∀ q : OAI.NumberTheory.RankCircuits.Assembly.Strip,
      q.moment (-1 / 2) =
        q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by
    intro q
    have hfun : (∫ t in q.band, q.f t * q.bankAt t * Real.exp ((-1 / 2) * t)) =
        ∫ t in q.band, (q.m * q.b * Real.exp (q.x / 2)) * Real.exp (-t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      have hexp : Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
          Real.exp ((-1 / 2) * t) = Real.exp (q.x / 2) * Real.exp (-t) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      unfold Strip.f Strip.bankAt
      calc q.m * Real.exp (q.x - t) * (q.b * Real.exp ((t - q.x) / 2)) *
            Real.exp ((-1 / 2) * t)
          = (q.m * q.b) * (Real.exp (q.x - t) * Real.exp ((t - q.x) / 2) *
              Real.exp ((-1 / 2) * t)) := by ring
        _ = q.m * q.b * Real.exp (q.x / 2) * Real.exp (-t) := by
            rw [hexp]; ring
    unfold Strip.moment
    rw [hfun, hband]
    have h1 : Real.exp (q.x / 2) * Real.exp (-q.x) = Real.exp (-q.x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (q.x / 2) * Real.exp (-(q.x + q.ℓ)) =
        Real.exp (-q.x / 2) * Real.exp (-q.ℓ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc q.m * q.b * Real.exp (q.x / 2) *
          (Real.exp (-q.x) - Real.exp (-(q.x + q.ℓ)))
        = q.m * q.b * (Real.exp (q.x / 2) * Real.exp (-q.x) -
            Real.exp (q.x / 2) * Real.exp (-(q.x + q.ℓ))) := by ring
      _ = q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by
          rw [h1, h2]; ring
  intro I E _instI _instE _instNE S θ R L χ r G hlegal hcoeff189
  classical
  have hbpos149 : ∀ j, 0 < (L.slot j).b := by
    intro j
    linarith only [(L.slot j).bank, (L.slot j).clip]
  have hbpos148 : ∀ i, 0 < |(L.slot (i, false)).b| :=
    fun i => abs_pos.mpr (ne_of_gt (hbpos149 (i, false)))
  have hN151 : (0 : ℝ) ≤ 2 - 2 / L.d.N := by
    by_cases h0 : L.d.N = 0
    · rw [h0]
      norm_num
    · have h1 : (1 : ℝ) ≤ (L.d.N : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      have h2N : 2 / (L.d.N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by linarith only [h1])]
        linarith only [h1]
      linarith only [h2N]
  have hbound : ∀ i, Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|) ≤
      (L.slot (i, false)).ℓ :=
    fun i => le_trans (Finset.inf'_le _ (Finset.mem_univ i))
      (min_le_left _ _)
  have hfloor : ∀ i, Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|) ≤
      |(L.slot (i, false)).b| :=
    fun i => le_trans (Finset.inf'_le _ (Finset.mem_univ i))
      (min_le_right _ _)
  have hδpos : (0 : ℝ) < Finset.inf' Finset.univ Finset.univ_nonempty
      (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|) := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
      Finset.univ_nonempty
      (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)
    rw [hi]
    exact lt_min (L.slot (i, false)).pos (hbpos148 i)
  have hmax148 : ∀ τ : ℝ, (∀ i, τ ≤ (L.slot (i, false)).ℓ) →
      (∀ i, τ ≤ |(L.slot (i, false)).b|) →
      τ ≤ Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|) :=
    fun τ h1 h2 => Finset.le_inf' Finset.univ_nonempty
      (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)
      (fun i _ => le_min (h1 i) (h2 i))
  set δ := Finset.inf' Finset.univ Finset.univ_nonempty
    (fun i => min (L.slot (i, false)).ℓ |(L.slot (i, false)).b|)
    with hδdef148
  have hceil : ∀ i, (L.slot (i, false)).ℓ ≤
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i => (L.slot (i, false)).ℓ) :=
    fun i => Finset.le_sup' (fun i => (L.slot (i, false)).ℓ)
      (Finset.mem_univ i)
  have hbankcap : (∑ i, |(L.slot (i, false)).b|) ≤
      (∑ i, |(L.slot (i, false)).b|) := le_refl _
  set Ξ := ∑ i, |(L.slot (i, false)).b| with hΞdef147
  set Ω := Finset.sup' Finset.univ Finset.univ_nonempty
    (fun i => (L.slot (i, false)).ℓ) with hΩdef147
  have i0 : I := Classical.arbitrary I
  have hΦnn : (0 : ℝ) ≤ Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|) :=
    le_trans (div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.le_sup' (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)
        (Finset.mem_univ i0))
  have hratio : ∀ i, |(L.slot (i, false)).m| ≤
      (Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)) *
        |(L.slot (i, false)).b| := by
    intro i
    have hb : (0 : ℝ) < |(L.slot (i, false)).b| :=
      lt_of_lt_of_le hδpos (hfloor i)
    calc |(L.slot (i, false)).m|
        = (|(L.slot (i, false)).m| / |(L.slot (i, false)).b|) *
            |(L.slot (i, false)).b| :=
          (div_mul_cancel₀ _ (ne_of_gt hb)).symm
      _ ≤ (Finset.sup' Finset.univ Finset.univ_nonempty
            (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)) *
            |(L.slot (i, false)).b| :=
          mul_le_mul_of_nonneg_right
            (Finset.le_sup'
              (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|)
              (Finset.mem_univ i)) (abs_nonneg _)
  generalize Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i => |(L.slot (i, false)).m| / |(L.slot (i, false)).b|) = Φ
    at hΦnn hratio ⊢
  have hT : ∀ a, (L.step a).q.1 ∈
      Finset.univ.image (fun a => (L.step a).q.1) := by
    intro a
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hTreal : ∀ p ∈ Finset.univ.image (fun a => (L.step a).q.1),
      ∃ a, (L.step a).q.1 = p := by
    intro p hp
    obtain ⟨a, _, hap⟩ := Finset.mem_image.mp hp
    exact ⟨a, hap⟩
  have hT0sub150 : (Finset.univ.filter
        (fun a => (L.step a).low.2 = false)).image
        (fun a => (L.step a).q.1) ⊆
      Finset.univ.image (fun a => (L.step a).q.1) := by
    intro p hp
    obtain ⟨a, _, hap⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hap⟩
  generalize Finset.univ.image (fun a => (L.step a).q.1) = T
    at hT hTreal hT0sub150 ⊢
  have hB : ∀ i, (L.slot (i, false)).b ≤ ∑ i, |(L.slot (i, false)).b| := by
    intro i
    exact (le_abs_self _).trans (Finset.single_le_sum
      (fun j _ => abs_nonneg (L.slot (j, false)).b) (Finset.mem_univ i))
  have hM : ∀ i, (L.slot (i, false)).m ≤ ∑ i, |(L.slot (i, false)).m| := by
    intro i
    exact (le_abs_self _).trans (Finset.single_le_sum
      (fun j _ => abs_nonneg (L.slot (j, false)).m) (Finset.mem_univ i))
  have hK : ∀ i, (L.slot (i, false)).b * (L.slot (i, false)).ℓ ≤
      (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    intro i
    have hden : (0 : ℝ) < 1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [(L.slot (i, false)).pos])
      linarith only [h1]
    have htermnn : ∀ j : I, (0 : ℝ) ≤
        |(L.slot (j, false)).b * (L.slot (j, false)).ℓ| /
          (1 - Real.exp (-(L.slot (j, false)).ℓ)) := by
      intro j
      apply div_nonneg (abs_nonneg _)
      have h1 : Real.exp (-(L.slot (j, false)).ℓ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [(L.slot (j, false)).pos.le])
      linarith only [h1]
    have hle : |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) ≤
        ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
      Finset.single_le_sum (fun j _ => htermnn j) (Finset.mem_univ i)
    calc (L.slot (i, false)).b * (L.slot (i, false)).ℓ
        ≤ |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| := le_abs_self _
      _ = (|(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
          (div_mul_cancel₀ _ (ne_of_gt hden)).symm
      _ ≤ (∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
          mul_le_mul_of_nonneg_right hle hden.le
  have hBnn : (0 : ℝ) ≤ ∑ i, |(L.slot (i, false)).b| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMnn : (0 : ℝ) ≤ ∑ i, |(L.slot (i, false)).m| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hKnn : (0 : ℝ) ≤ ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
      (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    apply Finset.sum_nonneg
    intro i _
    apply div_nonneg (abs_nonneg _)
    have h1 : Real.exp (-(L.slot (i, false)).ℓ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [(L.slot (i, false)).pos.le])
    linarith only [h1]
  set B := ∑ i, |(L.slot (i, false)).b| with hBdef
  set K := ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
    (1 - Real.exp (-(L.slot (i, false)).ℓ)) with hKdef
  set M := ∑ i, |(L.slot (i, false)).m| with hMdef
  set W := ∑ i, |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| with hWdef
  have hKle : K ≤ B + W := by
    have hBW : (∑ i, (|(L.slot (i, false)).b| +
        |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|)) = B + W := by
      rw [hBdef, hWdef, Finset.sum_add_distrib]
    rw [hKdef, ← hBW]
    apply Finset.sum_le_sum
    intro i _
    have hb : (0 : ℝ) < (L.slot (i, false)).b := by
      linarith only [(L.slot (i, false)).bank, (L.slot (i, false)).clip]
    have hℓpos : (0 : ℝ) < (L.slot (i, false)).ℓ := (L.slot (i, false)).pos
    have hden : (0 : ℝ) < 1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hℓpos])
      linarith only [h1]
    have hlog : Real.log (1 + (L.slot (i, false)).ℓ) ≤
        (L.slot (i, false)).ℓ := by
      have h1 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + (L.slot (i, false)).ℓ by linarith only [hℓpos])
      linarith only [h1]
    have hexple : Real.exp (-(L.slot (i, false)).ℓ) ≤
        (1 + (L.slot (i, false)).ℓ)⁻¹ := by
      calc Real.exp (-(L.slot (i, false)).ℓ)
          ≤ Real.exp (-Real.log (1 + (L.slot (i, false)).ℓ)) :=
            Real.exp_le_exp.mpr (by linarith only [hlog])
        _ = (1 + (L.slot (i, false)).ℓ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by linarith only [hℓpos])]
    have hexpmul : (1 + (L.slot (i, false)).ℓ) *
        Real.exp (-(L.slot (i, false)).ℓ) ≤ 1 := by
      calc (1 + (L.slot (i, false)).ℓ) *
            Real.exp (-(L.slot (i, false)).ℓ)
          ≤ (1 + (L.slot (i, false)).ℓ) *
              (1 + (L.slot (i, false)).ℓ)⁻¹ :=
            mul_le_mul_of_nonneg_left hexple (by linarith only [hℓpos.le])
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (by linarith only [hℓpos] :
            (0 : ℝ) < 1 + (L.slot (i, false)).ℓ))
    have hℓle : (L.slot (i, false)).ℓ ≤
        (1 + (L.slot (i, false)).ℓ) *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
      have hexpand : (1 + (L.slot (i, false)).ℓ) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) =
          (1 + (L.slot (i, false)).ℓ) -
            (1 + (L.slot (i, false)).ℓ) *
              Real.exp (-(L.slot (i, false)).ℓ) := by ring
      rw [hexpand]
      linarith only [hexpmul]
    have hnum : |(L.slot (i, false)).b * (L.slot (i, false)).ℓ| ≤
        (|(L.slot (i, false)).b| +
          |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|) *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
      rw [abs_mul, abs_of_pos hb, abs_of_pos hℓpos]
      calc (L.slot (i, false)).b * (L.slot (i, false)).ℓ
          ≤ (L.slot (i, false)).b *
              ((1 + (L.slot (i, false)).ℓ) *
                (1 - Real.exp (-(L.slot (i, false)).ℓ))) :=
            mul_le_mul_of_nonneg_left hℓle hb.le
        _ = ((L.slot (i, false)).b +
              (L.slot (i, false)).b * (L.slot (i, false)).ℓ) *
              (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by ring
    exact (div_le_iff₀ hden).mpr hnum
  have hcardIpos : 1 ≤ Fintype.card I := Fintype.card_pos
  have hDnn : (0 : ℝ) ≤ (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) := by
    apply mul_nonneg (by exact_mod_cast Nat.zero_le T.card)
    have h1 : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hcardIpos
    linarith only [h1]
  have hlowne : ∀ a, (L.step a).low ≠ (L.step a).high :=
    fun a => (hlegal.route a a rfl).1
  have hqeq : ∀ a b, (L.step a).q.1 = (L.step b).q.1 →
      (L.step a).low = (L.step b).low → (L.step a).q = (L.step b).q :=
    fun a b hp hl => (hlegal.route a b hp).2 (Or.inl hl)
  have hstepinj : ∀ x y : OAI.NumberTheory.RankCircuits.Assembly.Step (I × Bool),
      x.q = y.q → x.low = y.low → x.high = y.high → x = y := by
    intro x y h1 h2 h3
    cases x with
    | mk qx lx hx =>
      cases y with
      | mk qy ly hy =>
        obtain rfl : qx = qy := h1
        obtain rfl : lx = ly := h2
        obtain rfl : hx = hy := h3
        rfl
  have herasecard : ∀ j : I × Bool,
      ((Finset.univ.erase j).card : ℝ) = 2 * (Fintype.card I : ℝ) - 1 := by
    intro j
    have herase : (Finset.univ.erase j).card = 2 * Fintype.card I - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_prod, Fintype.card_bool]
      omega
    rw [herase, Nat.cast_sub (by omega : 1 ≤ 2 * Fintype.card I)]
    push_cast
    ring
  have hmult : ∀ j : I × Bool, ∀ s : Finset E,
      (∀ a ∈ s, (L.step a).low = j) →
      (s.card : ℝ) ≤ (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) := by
    intro j s hs
    have hhighne : ∀ a : E, (L.step a).low = j → (L.step a).high ≠ j := by
      intro a ha hhigh
      exact hlowne a (by rw [ha, hhigh])
    have hle : s.card ≤ (T ×ˢ Finset.univ.erase j).card := by
      apply Finset.card_le_card_of_injOn
        (f := fun a => ((L.step a).q.1, (L.step a).high))
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨hT a, hhighne a (hs a ha)⟩
      · intro a ha b hb hab
        have hab' : ((L.step a).q.1, (L.step a).high) =
            ((L.step b).q.1, (L.step b).high) := hab
        have hprime : (L.step a).q.1 = (L.step b).q.1 :=
          congrArg (fun z : Nat.Primes × (I × Bool) => z.1) hab'
        have hhigh : (L.step a).high = (L.step b).high :=
          congrArg (fun z : Nat.Primes × (I × Bool) => z.2) hab'
        have hlow : (L.step a).low = (L.step b).low := by
          rw [hs a ha, hs b hb]
        exact hlegal.injective (hstepinj _ _ (hqeq a b hprime hlow) hlow hhigh)
    have hleR : (s.card : ℝ) ≤ ((T ×ˢ Finset.univ.erase j).card : ℝ) := by
      exact_mod_cast hle
    rwa [Finset.card_product, Nat.cast_mul, herasecard j] at hleR
  have hbpos : ∀ r : Strip, 0 < r.b := by
    intro r
    linarith only [r.bank, r.clip]
  have hone : ∀ r : Strip, (0 : ℝ) ≤ 1 - Real.exp (-r.ℓ) := by
    intro r
    have h1 : Real.exp (-r.ℓ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [r.pos])
    linarith only [h1]
  have hminus : ∀ i : I, (L.slot (i, true)).moment (-1 / 2) +
      (L.slot (i, false)).moment (-1 / 2) =
      2 * ((L.slot (i, false)).m * (L.slot (i, false)).b *
        Real.exp (-(L.slot (i, false)).x / 2) *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
    intro i
    set q := L.slot (i, false) with hqdef
    set q' := L.slot (i, true) with hq'def
    have hpair : L.ret.Pair q q' := hlegal.pairs i
    have he1 : Real.exp (-L.ret.gap / 2) * Real.exp (-(q.x - L.ret.gap) / 2) =
        Real.exp (-q.x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmomentminus, hmomentminus, hpair.x, hpair.ℓ, hpair.m, hpair.b]
    calc q.m * Real.exp (-L.ret.gap / 2) * q.b *
            Real.exp (-(q.x - L.ret.gap) / 2) * (1 - Real.exp (-q.ℓ)) +
          q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ))
        = q.m * q.b * (Real.exp (-L.ret.gap / 2) *
            Real.exp (-(q.x - L.ret.gap) / 2)) * (1 - Real.exp (-q.ℓ)) +
          q.m * q.b * Real.exp (-q.x / 2) * (1 - Real.exp (-q.ℓ)) := by ring
      _ = 2 * (q.m * q.b * Real.exp (-q.x / 2) *
            (1 - Real.exp (-q.ℓ))) := by rw [he1]; ring
  have hplus : ∀ i : I, (L.slot (i, true)).moment (1 / 2) +
      (L.slot (i, false)).moment (1 / 2) =
      (1 + Real.exp (-L.ret.gap)) * ((L.slot (i, false)).m *
        (L.slot (i, false)).b * (L.slot (i, false)).ℓ *
        Real.exp ((L.slot (i, false)).x / 2)) := by
    intro i
    set q := L.slot (i, false) with hqdef
    set q' := L.slot (i, true) with hq'def
    have hpair : L.ret.Pair q q' := hlegal.pairs i
    have he2 : Real.exp (-L.ret.gap / 2) * Real.exp ((q.x - L.ret.gap) / 2) =
        Real.exp (q.x / 2) * Real.exp (-L.ret.gap) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hmomentplus, hmomentplus, hpair.x, hpair.ℓ, hpair.m, hpair.b]
    calc q.m * Real.exp (-L.ret.gap / 2) * q.b *
            Real.exp ((q.x - L.ret.gap) / 2) * q.ℓ +
          q.m * q.b * Real.exp (q.x / 2) * q.ℓ
        = q.m * q.b * (Real.exp (-L.ret.gap / 2) *
            Real.exp ((q.x - L.ret.gap) / 2)) * q.ℓ +
          q.m * q.b * Real.exp (q.x / 2) * q.ℓ := by ring
      _ = (1 + Real.exp (-L.ret.gap)) *
            (q.m * q.b * q.ℓ * Real.exp (q.x / 2)) := by rw [he2]; ring
  have hmasspair : ∀ i : I, (L.slot (i, false)).mass + (L.slot (i, true)).mass =
      (1 + Real.exp (-L.ret.gap / 2)) *
        ((L.slot (i, false)).m * (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
    intro i
    set q := L.slot (i, false) with hqdef
    set q' := L.slot (i, true) with hq'def
    have hpair : L.ret.Pair q q' := hlegal.pairs i
    rw [hmassformula, hmassformula, hpair.ℓ, hpair.m]
    ring
  have hmomemtsum : ∀ a : ℝ, L.moment a =
      ∑ i, ((L.slot (i, true)).moment a + (L.slot (i, false)).moment a) := by
    intro a
    unfold Layout.moment
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
  have hU : L.moment (-1 / 2) = 2 * ∑ i, (L.slot (i, false)).m *
      (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
      Real.exp (-(L.slot (i, false)).x / 2) := by
    rw [hmomemtsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hminus i]
    ring
  have hV : L.moment (1 / 2) = (1 + Real.exp (-L.ret.gap)) *
      ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2) := by
    rw [hmomemtsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hplus i]
  have hcoverexact : L.cover = 2 * (1 + Real.exp (-L.ret.gap)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) := by
    unfold Layout.cover
    rw [hU, hV]
    ring
  have hmassexact : L.mass = (1 + Real.exp (-L.ret.gap / 2)) *
      ∑ i, (L.slot (i, false)).m * (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    have hsum : L.mass =
        ∑ i, ((L.slot (i, true)).mass + (L.slot (i, false)).mass) := by
      unfold Layout.mass
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool]
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpairmass := hmasspair i
    linarith only [hpairmass]
  have hppos : (0 : ℝ) < (L.ret.p.val : ℝ) := by
    exact_mod_cast L.ret.p.property.pos
  have hexpsqrt : Real.exp
      (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2) =
      Real.sqrt (L.ret.p.val : ℝ) := by
    have hlogp : Conjectures.Bsd.SeedTests.Window.logp L.ret.p =
        Real.log (L.ret.p.val : ℝ) := rfl
    rw [hlogp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hppos]
    congr 1
    ring
  have hAnonneg : ∀ i : I, (0 : ℝ) ≤ (L.slot (i, false)).m *
      (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    intro i
    exact mul_nonneg (mul_nonneg (L.slot (i, false)).weight.le
      (hbpos _).le) (hone _)
  have hBnonneg : ∀ i : I, (0 : ℝ) ≤ (L.slot (i, false)).m *
      (L.slot (i, false)).b * (L.slot (i, false)).ℓ := by
    intro i
    exact mul_nonneg (mul_nonneg (L.slot (i, false)).weight.le
      (hbpos _).le) (L.slot (i, false)).pos.le
  have hterm : ∀ i j : I, ((L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      ((L.slot (j, false)).m * (L.slot (j, false)).b *
        (L.slot (j, false)).ℓ * Real.exp ((L.slot (j, false)).x / 2)) ≤
      Real.sqrt (L.ret.p.val : ℝ) *
        (((L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        ((L.slot (j, false)).m * (L.slot (j, false)).b *
          (L.slot (j, false)).ℓ)) := by
    intro i j
    have hspan := hlegal.span j i
    have hℓj := (L.slot (j, false)).pos
    have hexple : Real.exp (((L.slot (j, false)).x -
        (L.slot (i, false)).x) / 2) ≤ Real.sqrt (L.ret.p.val : ℝ) := by
      have h1 : Real.exp (((L.slot (j, false)).x -
          (L.slot (i, false)).x) / 2) ≤
          Real.exp (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2) :=
        Real.exp_le_exp.mpr (by linarith only [hspan, hℓj])
      rwa [hexpsqrt] at h1
    have hexp : Real.exp (-(L.slot (i, false)).x / 2) *
        Real.exp ((L.slot (j, false)).x / 2) =
        Real.exp (((L.slot (j, false)).x - (L.slot (i, false)).x) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hAB : (0 : ℝ) ≤ ((L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        ((L.slot (j, false)).m * (L.slot (j, false)).b *
          (L.slot (j, false)).ℓ) :=
      mul_nonneg (hAnonneg i) (hBnonneg j)
    calc ((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ * Real.exp ((L.slot (j, false)).x / 2))
        = (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) *
          (Real.exp (-(L.slot (i, false)).x / 2) *
            Real.exp ((L.slot (j, false)).x / 2)) := by ring
      _ = (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) *
          Real.exp (((L.slot (j, false)).x -
            (L.slot (i, false)).x) / 2) := by rw [hexp]
      _ ≤ (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) *
          Real.sqrt (L.ret.p.val : ℝ) :=
          mul_le_mul_of_nonneg_left hexple hAB
      _ = Real.sqrt (L.ret.p.val : ℝ) *
          (((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
          ((L.slot (j, false)).m * (L.slot (j, false)).b *
            (L.slot (j, false)).ℓ)) := by ring
  have hcross : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) ≤
      Real.sqrt (L.ret.p.val : ℝ) *
        ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ)) := by
    calc (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2))
        = ∑ i, ∑ j, ((L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
            ((L.slot (j, false)).m * (L.slot (j, false)).b *
              (L.slot (j, false)).ℓ *
              Real.exp ((L.slot (j, false)).x / 2)) :=
          Finset.sum_mul_sum _ _ _ _
      _ ≤ ∑ i, ∑ j, Real.sqrt (L.ret.p.val : ℝ) *
            (((L.slot (i, false)).m * (L.slot (i, false)).b *
              (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            ((L.slot (j, false)).m * (L.slot (j, false)).b *
              (L.slot (j, false)).ℓ)) :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hterm i j
      _ = Real.sqrt (L.ret.p.val : ℝ) *
            ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (L.slot (i, false)).ℓ)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
  have hAle : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) ≤
      ∑ i, (L.slot (i, false)).b *
        ((L.slot (i, false)).mass + (L.slot (i, true)).mass) := by
    apply Finset.sum_le_sum
    intro i _
    have hm1e : (0 : ℝ) ≤ (L.slot (i, false)).m *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
      mul_nonneg (L.slot (i, false)).weight.le (hone _)
    have hfactor : (L.slot (i, false)).m *
          (1 - Real.exp (-(L.slot (i, false)).ℓ)) ≤
        (1 + Real.exp (-L.ret.gap / 2)) *
          ((L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
      have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
        (Real.exp_pos _).le
      nlinarith only [hm1e, hexpnn]
    calc (L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))
        = (L.slot (i, false)).b * ((L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by ring
      _ ≤ (L.slot (i, false)).b * ((1 + Real.exp (-L.ret.gap / 2)) *
            ((L.slot (i, false)).m *
              (1 - Real.exp (-(L.slot (i, false)).ℓ)))) :=
          mul_le_mul_of_nonneg_left hfactor (hbpos _).le
      _ = (L.slot (i, false)).b *
            ((L.slot (i, false)).mass + (L.slot (i, true)).mass) := by
          rw [hmasspair i]
  have hBsum : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
      (L.slot (i, false)).b * (L.slot (i, false)).ℓ :=
    Finset.sum_nonneg fun i _ => hBnonneg i
  have hstep : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) ≤
      Real.sqrt (L.ret.p.val : ℝ) *
        ((∑ i, (L.slot (i, false)).b *
          ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ)) :=
    hcross.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hAle hBsum) (Real.sqrt_nonneg _))
  have hcoeff : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) := by
    have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap) := (Real.exp_pos _).le
    linarith only [hexpnn]
  have hcoverbound : L.cover ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
      Real.sqrt (L.ret.p.val : ℝ) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) := by
    calc L.cover = (2 * (1 + Real.exp (-L.ret.gap))) *
          ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
            Real.exp (-(L.slot (i, false)).x / 2)) *
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ *
            Real.exp ((L.slot (i, false)).x / 2))) := by
          rw [hcoverexact]; ring
      _ ≤ (2 * (1 + Real.exp (-L.ret.gap))) *
          (Real.sqrt (L.ret.p.val : ℝ) *
            ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (L.slot (i, false)).ℓ))) :=
          mul_le_mul_of_nonneg_left hcross hcoeff
      _ = 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
            (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (1 - Real.exp (-(L.slot (i, false)).ℓ))) *
            (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
              (L.slot (i, false)).ℓ) := by ring

  have hpairnonneg : ∀ i : I, (0 : ℝ) ≤ (L.slot (i, false)).mass +
      (L.slot (i, true)).mass := by
    intro i
    rw [hmasspair i]
    apply mul_nonneg _ (mul_nonneg (L.slot (i, false)).weight.le (hone _))
    have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
      (Real.exp_pos _).le
    linarith only [hexpnn]
  have hmasssum : L.mass = ∑ i, ((L.slot (i, false)).mass +
      (L.slot (i, true)).mass) := by
    rw [hmassexact, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hmasspair i]
  have hchargeB : (∑ i, (L.slot (i, false)).b *
        ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) ≤
      B * L.mass := by
    calc (∑ i, (L.slot (i, false)).b *
            ((L.slot (i, false)).mass + (L.slot (i, true)).mass))
        ≤ ∑ i, B * ((L.slot (i, false)).mass +
            (L.slot (i, true)).mass) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hB i) (hpairnonneg i)
      _ = B * L.mass := by rw [← Finset.mul_sum, ← hmasssum]
  have hsumK : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) ≤
      K * ∑ i, (L.slot (i, false)).m *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
    calc (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ)
        ≤ ∑ i, (L.slot (i, false)).m *
            (K * (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
          apply Finset.sum_le_sum
          intro i _
          have hterm := mul_le_mul_of_nonneg_left (hK i)
            (L.slot (i, false)).weight.le
          calc (L.slot (i, false)).m * (L.slot (i, false)).b *
                (L.slot (i, false)).ℓ
              = (L.slot (i, false)).m *
                ((L.slot (i, false)).b * (L.slot (i, false)).ℓ) := by ring
            _ ≤ (L.slot (i, false)).m *
                (K * (1 - Real.exp (-(L.slot (i, false)).ℓ))) := hterm
      _ = K * ∑ i, (L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
  have hchargeK : (1 + Real.exp (-L.ret.gap / 2)) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ) ≤ K * L.mass := by
    have hfactor : (0 : ℝ) ≤ 1 + Real.exp (-L.ret.gap / 2) := by
      have hexpnn : (0 : ℝ) ≤ Real.exp (-L.ret.gap / 2) :=
        (Real.exp_pos _).le
      linarith only [hexpnn]
    calc (1 + Real.exp (-L.ret.gap / 2)) *
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
            (L.slot (i, false)).ℓ)
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
          (K * ∑ i, (L.slot (i, false)).m *
            (1 - Real.exp (-(L.slot (i, false)).ℓ))) :=
          mul_le_mul_of_nonneg_left hsumK hfactor
      _ = K * L.mass := by rw [hmassexact]; ring

  have hlogp : 0 < Conjectures.Bsd.SeedTests.Window.logp L.ret.p :=
    Conjectures.Bsd.SeedTests.Window.logp_pos L.ret.p
  have hgapdef : L.ret.gap = 2 * (L.ret.k : ℝ) *
      Conjectures.Bsd.SeedTests.Window.logp L.ret.p := rfl
  have hk1 : (1 : ℝ) ≤ (L.ret.k : ℝ) := by exact_mod_cast L.ret.hk
  have hgappos : 0 < L.ret.gap := by
    rw [hgapdef]
    positivity
  have hexple1 : Real.exp (-L.ret.gap / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hgappos])
  have hallB : ∀ j : I × Bool, (L.slot j).b ≤ B := by
    intro j
    obtain ⟨i, ε⟩ := j
    cases ε with
    | false => exact hB i
    | true =>
        have hpair := hlegal.pairs i
        rw [hpair.b]
        exact hB i
  have hallM : ∀ j : I × Bool, (L.slot j).m ≤ M := by
    intro j
    obtain ⟨i, ε⟩ := j
    cases ε with
    | false => exact hM i
    | true =>
        have hpair := hlegal.pairs i
        rw [hpair.m]
        exact (mul_le_of_le_one_right (L.slot (i, false)).weight.le
          hexple1).trans (hM i)
  have hfnonneg : ∀ j : I × Bool, (0 : ℝ) ≤ (L.slot j).m *
      (L.slot j).b * (L.slot j).ℓ := by
    intro j
    exact mul_nonneg (mul_nonneg (L.slot j).weight.le (hbpos _).le)
      (L.slot j).pos.le
  have hsumj : (∑ j, (L.slot j).m * (L.slot j).b * (L.slot j).ℓ) =
      (1 + Real.exp (-L.ret.gap / 2)) *
        ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (L.slot (i, false)).ℓ := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpair := hlegal.pairs i
    rw [Fintype.sum_bool, hpair.m, hpair.b, hpair.ℓ]
    ring
  have hsumjle : (∑ j, (L.slot j).m * (L.slot j).b * (L.slot j).ℓ) ≤
      K * L.mass := by
    rw [hsumj]
    exact hchargeK
  have hstepcharge : (∑ a, 24 * (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * M * B * ∑ a, (L.slot (L.step a).low).m *
        (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have hmb : (L.slot (L.step a).high).m *
        (L.slot (L.step a).high).b ≤ M * B :=
      mul_le_mul (hallM _) (hallB _) (hbpos _).le hMnn
    have hflow := hfnonneg (L.step a).low
    calc 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).high).b *
            (L.slot (L.step a).low).ℓ
        = 24 * (((L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b) *
            ((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
              (L.slot (L.step a).low).ℓ)) := by ring
      _ ≤ 24 * ((M * B) * ((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmb hflow) (by norm_num)
      _ = 24 * M * B * ((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ) := by
          ring
  have hcardcharge : (∑ a, (L.slot (L.step a).low).m *
        (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ) ≤
      ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (K * L.mass) := by
    classical
    calc (∑ a, (L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ)
        = ∑ j, ∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j),
            (L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
              (L.slot (L.step a).low).ℓ :=
          (Finset.sum_fiberwise_of_maps_to
            (g := fun a => (L.step a).low)
            (fun a _ => Finset.mem_univ ((L.step a).low))
            (fun a => (L.slot (L.step a).low).m *
              (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ)).symm
      _ ≤ ∑ j, ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) := by
          apply Finset.sum_le_sum
          intro j _
          have hinner : (∑ a ∈ Finset.univ.filter
                (fun a => (L.step a).low = j),
              (L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
                (L.slot (L.step a).low).ℓ) =
              ((Finset.univ.filter (fun a => (L.step a).low = j)).card : ℝ) *
                ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) := by
            calc (∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j),
                  (L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
                    (L.slot (L.step a).low).ℓ)
                = ∑ _a ∈ Finset.univ.filter (fun a => (L.step a).low = j),
                    (L.slot j).m * (L.slot j).b * (L.slot j).ℓ :=
                  Finset.sum_congr rfl fun a ha => by
                    rw [(Finset.mem_filter.mp ha).2]
              _ = (Finset.univ.filter
                    (fun a => (L.step a).low = j)).card •
                    ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) :=
                  Finset.sum_const _
              _ = ((Finset.univ.filter
                    (fun a => (L.step a).low = j)).card : ℝ) *
                    ((L.slot j).m * (L.slot j).b * (L.slot j).ℓ) := by
                  rw [nsmul_eq_mul]
          rw [hinner]
          exact mul_le_mul_of_nonneg_right
            (hmult j _ (fun a ha => (Finset.mem_filter.mp ha).2))
            (hfnonneg j)
      _ = ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * ∑ j, (L.slot j).m * (L.slot j).b * (L.slot j).ℓ := by
          rw [Finset.mul_sum]
      _ ≤ ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (K * L.mass) :=
          mul_le_mul_of_nonneg_left hsumjle hDnn
  have haggcharge : (∑ a, 24 * (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass := by
    have hcoeffnn : (0 : ℝ) ≤ 24 * M * B := by
      have h1 : (0 : ℝ) ≤ M * B := mul_nonneg hMnn hBnn
      linarith only [h1]
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
            (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * M * B * ∑ a, (L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ :=
          hstepcharge
      _ ≤ 24 * M * B * (((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (K * L.mass)) :=
          mul_le_mul_of_nonneg_left hcardcharge hcoeffnn
      _ = 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass := by ring

  have hCnonneg : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
      Real.sqrt (L.ret.p.val : ℝ) :=
    mul_nonneg hcoeff (Real.sqrt_nonneg _)
  have hcoverB : L.cover ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
      Real.sqrt (L.ret.p.val : ℝ) * (B * L.mass) *
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ) :=
    hcoverbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hAle.trans hchargeB) hCnonneg) hBsum)
  have hmassnn : (0 : ℝ) ≤ L.mass := by
    rw [hmasssum]
    exact Finset.sum_nonneg fun i _ => hpairnonneg i
  have hfactorpos : (0 : ℝ) < 1 + Real.exp (-L.ret.gap / 2) := by
    have hexppos : (0 : ℝ) < Real.exp (-L.ret.gap / 2) := Real.exp_pos _
    linarith only [hexppos]
  have hdenμ : (0 : ℝ) < 1 - Real.exp (-δ) := by
    have h1 : Real.exp (-δ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hδpos])
    linarith only [h1]
  have hKle2 : K ≤ W / (1 - Real.exp (-δ)) := by
    rw [hKdef, hWdef, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hℓpos : (0 : ℝ) < (L.slot (i, false)).ℓ := (L.slot (i, false)).pos
    have hden : (0 : ℝ) < 1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith only [hℓpos])
      linarith only [h1]
    have hdenle : 1 - Real.exp (-δ) ≤
        1 - Real.exp (-(L.slot (i, false)).ℓ) := by
      have h1 : Real.exp (-(L.slot (i, false)).ℓ) ≤ Real.exp (-δ) :=
        Real.exp_le_exp.mpr (by linarith only [hbound i])
      linarith only [h1]
    rw [div_le_iff₀ hden]
    calc |(L.slot (i, false)).b * (L.slot (i, false)).ℓ|
        = (|(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-δ))) * (1 - Real.exp (-δ)) :=
          (div_mul_cancel₀ _ (ne_of_gt hdenμ)).symm
      _ ≤ (|(L.slot (i, false)).b * (L.slot (i, false)).ℓ| /
            (1 - Real.exp (-δ))) *
            (1 - Real.exp (-(L.slot (i, false)).ℓ)) :=
          mul_le_mul_of_nonneg_left hdenle
            (div_nonneg (abs_nonneg _) hdenμ.le)
  have haggcharge2M : (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * L.mass :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMnn)
        hBnn) hDnn) hmassnn
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K * L.mass := haggcharge
      _ = (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * L.mass) * K := by ring
      _ ≤ (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * L.mass) * (W / (1 - Real.exp (-δ))) :=
          mul_le_mul_of_nonneg_left hKle2 hfactornn
      _ = 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by ring
  have hWnn : (0 : ℝ) ≤ W := by
    rw [hWdef]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hKboundnn : (0 : ℝ) ≤ W / (1 - Real.exp (-δ)) :=
    div_nonneg hWnn hdenμ.le
  have hMle : M ≤ Φ * B := by
    rw [hMdef, hBdef, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact hratio i
  have hcardle : (Fintype.card I : ℝ) ≤ B / δ := by
    rw [le_div_iff₀ hδpos]
    calc (Fintype.card I : ℝ) * δ = ∑ i : I, δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ B := by
          rw [hBdef]
          exact Finset.sum_le_sum fun i _ => hfloor i
  have hDle : (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) ≤
      (T.card : ℝ) * (2 * (B / δ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hcardle])
      (by exact_mod_cast Nat.zero_le T.card)
  have hTle : (T.card : ℝ) ≤ (T.card : ℝ) := le_refl _
  have hT0le150 : ((((Finset.univ.filter
        (fun a => (L.step a).low.2 = false)).image
        (fun a => (L.step a).q.1)).card : ℝ)) ≤ (T.card : ℝ) := by
    have h1 : ((Finset.univ.filter
          (fun a => (L.step a).low.2 = false)).image
          (fun a => (L.step a).q.1)).card ≤ T.card :=
      Finset.card_le_card hT0sub150
    exact_mod_cast h1
  have hBβnn : (0 : ℝ) ≤ B / δ := div_nonneg hBnn hδpos.le
  have hDle2 : (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1) ≤
      (T.card : ℝ) * (2 * (B / δ) - 1) := hDle
  have haggcharge2D : (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBnn) hDnn) hKboundnn) hmassnn
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := haggcharge2M
      _ = (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass) * M := by ring
      _ ≤ (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass) * (Φ * B) :=
          mul_le_mul_of_nonneg_left hMle hfactornn
      _ = 24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by ring
  have haggcharge2 : (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (B / δ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 24 * (Φ * B) * B * (W / (1 - Real.exp (-δ))) * L.mass :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg hΦnn hBnn)) hBnn) hKboundnn) hmassnn
    calc (∑ a, 24 * (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ)
        ≤ 24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := haggcharge2D
      _ = (24 * (Φ * B) * B * (W / (1 - Real.exp (-δ))) * L.mass) *
          ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) := by ring
      _ ≤ (24 * (Φ * B) * B * (W / (1 - Real.exp (-δ))) * L.mass) *
          ((T.card : ℝ) * (2 * (B / δ) - 1)) :=
          mul_le_mul_of_nonneg_left hDle2 hfactornn
      _ = 24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (B / δ) - 1)) * (W / (1 - Real.exp (-δ))) * L.mass := by ring
  have hterm1 : 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * K * L.mass ≤
      2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) * B *
        (W / (1 - Real.exp (-δ))) * L.mass := by
    have hfactornn : (0 : ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) *
        Real.sqrt (L.ret.p.val : ℝ) * B * L.mass :=
      mul_nonneg (mul_nonneg hCnonneg hBnn) hmassnn
    calc 2 * (1 + Real.exp (-L.ret.gap)) * Real.sqrt (L.ret.p.val : ℝ) *
          B * K * L.mass
        = (2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) * K := by ring
      _ ≤ (2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * L.mass) * (W / (1 - Real.exp (-δ))) :=
          mul_le_mul_of_nonneg_left hKle2 hfactornn
      _ = 2 * (1 + Real.exp (-L.ret.gap)) *
            Real.sqrt (L.ret.p.val : ℝ) * B * (W / (1 - Real.exp (-δ))) * L.mass := by ring
  have hterm2 : (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := by
    have hfactornn : (0 : ℝ) ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1))) :=
      mul_nonneg hfactorpos.le (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) hMnn) hBnn) hDnn)
    calc (1 + Real.exp (-L.ret.gap / 2)) * (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)
        = ((1 + Real.exp (-L.ret.gap / 2)) *
            (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)))) * K := by ring
      _ ≤ ((1 + Real.exp (-L.ret.gap / 2)) *
            (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)))) * (W / (1 - Real.exp (-δ))) :=
          mul_le_mul_of_nonneg_left hKle2 hfactornn
      _ = (1 + Real.exp (-L.ret.gap / 2)) *
            (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := by ring
  have hterm2rho : (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := by
    have hfactornn : (0 : ℝ) ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) :=
      mul_nonneg hfactorpos.le (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) hBnn) hDnn) hKboundnn)
    calc (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := hterm2
      _ = ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))))) * M := by ring
      _ ≤ ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ))))) * (Φ * B) :=
          mul_le_mul_of_nonneg_left hMle hfactornn
      _ = (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := by ring
  have hterm2floor : (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (B / δ) - 1)) * (W / (1 - Real.exp (-δ)))) := by
    have hfactornn : (0 : ℝ) ≤ (1 + Real.exp (-L.ret.gap / 2)) *
        (24 * (Φ * B) * B * (W / (1 - Real.exp (-δ)))) :=
      mul_nonneg hfactorpos.le (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (mul_nonneg hΦnn hBnn)) hBnn) hKboundnn)
    calc (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * M * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * K)
        ≤ (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) * (W / (1 - Real.exp (-δ)))) := hterm2rho
      _ = ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * B) * B * (W / (1 - Real.exp (-δ))))) *
          ((T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) := by ring
      _ ≤ ((1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * B) * B * (W / (1 - Real.exp (-δ))))) *
          ((T.card : ℝ) * (2 * (B / δ) - 1)) :=
          mul_le_mul_of_nonneg_left hDle2 hfactornn
      _ = (1 + Real.exp (-L.ret.gap / 2)) *
          (24 * (Φ * B) * B * ((T.card : ℝ) * (2 * (B / δ) - 1)) * (W / (1 - Real.exp (-δ)))) := by ring
  have hAxnn189 : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
        (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (hAnonneg i) (Real.exp_pos _).le
  have hBxnn189 : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
        (L.slot (i, false)).b * (L.slot (i, false)).ℓ *
        Real.exp ((L.slot (i, false)).x / 2) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (hBnonneg i) (Real.exp_pos _).le
  have hVaggnn189 : (0 : ℝ) ≤ ∑ a, 24 * (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (by norm_num) (L.slot (L.step a).low).weight.le)
        (L.slot (L.step a).high).weight.le) (hbpos149 _).le)
        (hbpos149 _).le) (L.slot (L.step a).low).pos.le
  have hdiagnn189 : (0 : ℝ) ≤ (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (L.slot (i, false)).weight.le (L.slot (i, false)).weight.le)
        (hbpos149 (i, false)).le) (hbpos149 (i, false)).le)
        (hone (L.slot (i, false)))) (mul_nonneg (div_nonneg (div_nonneg (mul_nonneg (div_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (by have hnn189 := sq_nonneg (L.slot (i, false)).ℓ; linarith only [hnn189]) 3)) (by have hlognn189 := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (L.slot (i, false)).ℓ by have hpos189 := (L.slot (i, false)).pos; linarith only [hpos189]); linarith only [hlognn189])) (Real.exp_pos _).le) (Real.cosh_pos _).le) (by have hexpnn189 := (Real.exp_pos (-(L.slot (i, false)).ℓ)).le; linarith only [hexpnn189])) (Real.exp_pos _).le)
  have hgnn189 : (0 : ℝ) ≤ ((2 - 2 / L.d.N) * G.g) * L.mass := by
    have hsecondnn189 : (0 : ℝ) ≤ |L.reward R χ| :=
      abs_nonneg _
    have hminnn189 : (0 : ℝ) ≤
          min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass :=
      le_min (le_max_of_le_left hdiagnn189) hmassnn
    have hLHSnn189 : (0 : ℝ) ≤
          (min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) / (1 + Real.exp (-L.ret.gap / 2)) :=
      div_nonneg hminnn189
        hfactorpos.le
    have hprodnn189 : (0 : ℝ) ≤
        (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) * L.mass :=
      le_trans hLHSnn189 hcoeff189
    apply le_of_mul_le_mul_left _ hfactorpos
    have heq189 : (1 + Real.exp (-L.ret.gap / 2)) *
          (((2 - 2 / L.d.N) * G.g) * L.mass) =
        (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) * L.mass := by
      ring
    rw [heq189]
    simpa using hprodnn189
  have hWceil : W ≤ Ω * B := by
    rw [hWdef, hBdef, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hbpos : (0 : ℝ) < (L.slot (i, false)).b := by
      linarith only [(L.slot (i, false)).bank, (L.slot (i, false)).clip]
    have hℓpos : (0 : ℝ) < (L.slot (i, false)).ℓ := (L.slot (i, false)).pos
    rw [abs_mul, abs_of_pos hbpos, abs_of_pos hℓpos]
    calc (L.slot (i, false)).b * (L.slot (i, false)).ℓ
        ≤ (L.slot (i, false)).b * Ω :=
          mul_le_mul_of_nonneg_left (hceil i) hbpos.le
      _ = Ω * (L.slot (i, false)).b := by ring
  have hquotle : W / (1 - Real.exp (-δ)) ≤
      (Ω * B) / (1 - Real.exp (-δ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hWceil (inv_nonneg.mpr hdenμ.le)
  have hcoeffcondK :
        (min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) / (1 + Real.exp (-L.ret.gap / 2)) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) * L.mass := hcoeff189
  have hgapfactorpos189 : (0 : ℝ) < 1 + Real.exp (-L.ret.gap) := by
    have hexppos189 : (0 : ℝ) < Real.exp (-L.ret.gap) := Real.exp_pos _
    linarith only [hexppos189]
  have hunitpos189 : (0 : ℝ) < 2 * (1 + Real.exp (-L.ret.gap)) := by
    linarith only [hgapfactorpos189]
  have hcovercharge : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) ≤ (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) :=
    le_refl _
  have hdiagle189 : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) ≤ (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * Real.exp (-(L.slot (i, false)).x / 2)) * (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) := by
    have hterm189 : ∀ i : I, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ))) =
        ((L.slot (i, false)).m * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * Real.exp (-(L.slot (i, false)).x / 2)) * ((L.slot (i, false)).m * (L.slot (i, false)).b * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ))) * Real.exp ((L.slot (i, false)).x / 2)) := by
      intro i
      have hexp189 : Real.exp (-(L.slot (i, false)).x / 2) *
          Real.exp ((L.slot (i, false)).x / 2) = 1 := by
        rw [← Real.exp_add,
          show -(L.slot (i, false)).x / 2 + (L.slot (i, false)).x / 2 = 0 by ring,
          Real.exp_zero]
      rw [show ((L.slot (i, false)).m * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * Real.exp (-(L.slot (i, false)).x / 2)) * ((L.slot (i, false)).m * (L.slot (i, false)).b * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ))) * Real.exp ((L.slot (i, false)).x / 2)) =
          ((L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) * (Real.exp (-(L.slot (i, false)).x / 2) *
            Real.exp ((L.slot (i, false)).x / 2)) by ring,
        hexp189, mul_one]
    have hsat189 : ∀ i : I, ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ))) ≤ (L.slot (i, false)).ℓ := by
      intro i
      have hpos189 := (L.slot (i, false)).pos
      have hsq189 : (0 : ℝ) ≤ (L.slot (i, false)).ℓ ^ 2 :=
        pow_nonneg hpos189.le 2
      have hden189 : (0 : ℝ) < 2 + (L.slot (i, false)).ℓ ^ 2 := by
        linarith only [hsq189]
      have htwo189 : (2 : ℝ) * (L.slot (i, false)).ℓ * 1 ≤
          (L.slot (i, false)).ℓ ^ 2 + 1 ^ 2 :=
        two_mul_le_add_sq (L.slot (i, false)).ℓ 1
      have hbase189 : (1 : ℝ) ≤ 2 + (L.slot (i, false)).ℓ ^ 2 := by
        linarith only [hsq189]
      have hle189 : (L.slot (i, false)).ℓ ≤
          (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 := by
        have hself189 : (2 + (L.slot (i, false)).ℓ ^ 2) ≤
            (2 + (L.slot (i, false)).ℓ ^ 2) ^ 2 :=
          le_self_pow₀ hbase189 (by norm_num)
        have hpow189 : (2 + (L.slot (i, false)).ℓ ^ 2) ^ 2 ≤
            (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 :=
          pow_le_pow_right₀ hbase189 (by norm_num)
        linarith only [htwo189, hself189, hpow189, hpos189]
      have hcube189 : (L.slot (i, false)).ℓ ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 ≤ (L.slot (i, false)).ℓ := by
        rw [div_le_iff₀ (pow_pos hden189 3)]
        have hmul189 : (L.slot (i, false)).ℓ * (L.slot (i, false)).ℓ ≤
            (L.slot (i, false)).ℓ * (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_left hle189 hpos189.le
        calc (L.slot (i, false)).ℓ ^ 2
            = (L.slot (i, false)).ℓ * (L.slot (i, false)).ℓ := pow_two _
          _ ≤ (L.slot (i, false)).ℓ * (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 :=
            hmul189
      have hsin189 : (Real.sin (L.slot (i, false)).ℓ) ^ 2 ≤ (L.slot (i, false)).ℓ ^ 2 := by
        have hupper189 : Real.sin (L.slot (i, false)).ℓ ≤ (L.slot (i, false)).ℓ :=
          (Real.sin_lt hpos189).le
        have hlower189 : -(L.slot (i, false)).ℓ ≤ Real.sin (L.slot (i, false)).ℓ := by
          by_cases hcase189 : (L.slot (i, false)).ℓ ≤ 1
          · have hnn189 : (0 : ℝ) ≤ Real.sin (L.slot (i, false)).ℓ :=
              Real.sin_nonneg_of_nonneg_of_le_pi hpos189.le
                (le_trans hcase189 (by linarith only [Real.pi_gt_three]))
            linarith only [hnn189, hpos189]
          · have hge189 : (-1 : ℝ) ≤ Real.sin (L.slot (i, false)).ℓ :=
              Real.neg_one_le_sin _
            linarith only [hge189, hcase189]
        exact sq_le_sq.mpr (by
          rw [abs_of_pos hpos189]
          exact abs_le.mpr ⟨hlower189, hupper189⟩)
      have hdiv189 : (Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 ≤
          (L.slot (i, false)).ℓ ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hsin189
          (inv_nonneg.mpr (pow_pos hden189 3).le)
      have hsine189 : (Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 ≤
          (L.slot (i, false)).ℓ :=
        le_trans hdiv189 hcube189
      have hnn189 : (0 : ℝ) ≤ (Real.sin (L.slot (i, false)).ℓ) ^ 2 /
          (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 := by
        positivity
      have hlog189 : (1 : ℝ) ≤ 1 + Real.log (1 + (L.slot (i, false)).ℓ) := by
        have hlognn189 : (0 : ℝ) ≤ Real.log (1 + (L.slot (i, false)).ℓ) :=
          Real.log_nonneg (by linarith only [hpos189])
        linarith only [hlognn189]
      have hdamp189 : (Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
            (1 + Real.log (1 + (L.slot (i, false)).ℓ)) ≤
          (Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 := by
        rw [div_le_iff₀ (by linarith only [hlog189] :
          (0 : ℝ) < 1 + Real.log (1 + (L.slot (i, false)).ℓ))]
        calc (Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3
            = ((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3) * 1 :=
              (mul_one _).symm
          _ ≤ ((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3) *
              (1 + Real.log (1 + (L.slot (i, false)).ℓ)) :=
              mul_le_mul_of_nonneg_left hlog189 hnn189
      have hlogle189 : (Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
            (1 + Real.log (1 + (L.slot (i, false)).ℓ)) ≤ (L.slot (i, false)).ℓ :=
        le_trans hdamp189 hsine189
      have hnnlog189 : (0 : ℝ) ≤ (Real.sin (L.slot (i, false)).ℓ) ^ 2 /
          (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ)) :=
        div_nonneg hnn189 (by linarith only [hlog189])
      have hexp189 : Real.exp (-Real.sqrt (L.slot (i, false)).ℓ) ≤ 1 := by
        have hsqrt189 : (0 : ℝ) ≤ Real.sqrt (L.slot (i, false)).ℓ :=
          Real.sqrt_nonneg _
        calc Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)
            ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hsqrt189])
          _ = 1 := Real.exp_zero
      have hweib189 : ((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
            (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
          Real.exp (-Real.sqrt (L.slot (i, false)).ℓ) ≤
          (Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
            (1 + Real.log (1 + (L.slot (i, false)).ℓ)) := by
        calc ((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
              (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
            Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)
            ≤ ((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
              (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * 1 :=
              mul_le_mul_of_nonneg_left hexp189 hnnlog189
          _ = (Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
              (1 + Real.log (1 + (L.slot (i, false)).ℓ)) := mul_one _
      have hnnweib189 : (0 : ℝ) ≤ ((Real.sin (L.slot (i, false)).ℓ) ^ 2 /
          (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
          Real.exp (-Real.sqrt (L.slot (i, false)).ℓ) :=
        mul_nonneg hnnlog189 (Real.exp_pos _).le
      have hsech189 : (((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
            (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
          Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ ≤
          ((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
            (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
          Real.exp (-Real.sqrt (L.slot (i, false)).ℓ) := by
        rw [div_le_iff₀ (Real.cosh_pos _)]
        calc ((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
              (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
            Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)
            = (((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
              (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
              Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) * 1 := (mul_one _).symm
          _ ≤ (((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
              (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
              Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) *
              Real.cosh (L.slot (i, false)).ℓ :=
              mul_le_mul_of_nonneg_left (Real.one_le_cosh _) hnnweib189
      have hnnsech189 : (0 : ℝ) ≤ (((Real.sin (L.slot (i, false)).ℓ) ^ 2 /
          (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
          Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ :=
        div_nonneg hnnweib189 (Real.cosh_pos _).le
      have hlogistic189 : ((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
            (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
          Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) /
          (1 + Real.exp (-(L.slot (i, false)).ℓ)) ≤
          (((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
            (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
          Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ := by
        have hgate189 : (0 : ℝ) < 1 + Real.exp (-(L.slot (i, false)).ℓ) := by
          have hexppos189 := Real.exp_pos (-(L.slot (i, false)).ℓ)
          linarith only [hexppos189]
        rw [div_le_iff₀ hgate189]
        calc (((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
              (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
            Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ
            = ((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
              (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
              Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) * 1 :=
              (mul_one _).symm
          _ ≤ ((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 /
              (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
              Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) *
              (1 + Real.exp (-(L.slot (i, false)).ℓ)) :=
              mul_le_mul_of_nonneg_left (by
                have hexppos189 := Real.exp_pos (-(L.slot (i, false)).ℓ)
                linarith only [hexppos189]) hnnsech189
      have hnnlogistic189 : (0 : ℝ) ≤ (((((Real.sin (L.slot (i, false)).ℓ) ^ 2 /
            (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
          Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) /
          (1 + Real.exp (-(L.slot (i, false)).ℓ))) :=
        div_nonneg hnnsech189 (by
          have hexpnn189 := (Real.exp_pos (-(L.slot (i, false)).ℓ)).le
          linarith only [hexpnn189])
      have hinv189 : (((((Real.sin (L.slot (i, false)).ℓ) ^ 2 /
            (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
          Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) /
          (1 + Real.exp (-(L.slot (i, false)).ℓ))) *
          Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)) ≤
          (((((Real.sin (L.slot (i, false)).ℓ) ^ 2 /
            (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
          Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) /
          (1 + Real.exp (-(L.slot (i, false)).ℓ))) := by
        have hgfactor189 : Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)) ≤ 1 := by
          calc Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ))
              ≤ Real.exp 0 := Real.exp_le_exp.mpr (by
                have hexppos189 := Real.exp_pos (1 / (L.slot (i, false)).ℓ)
                linarith only [hexppos189])
            _ = 1 := Real.exp_zero
        calc (((((Real.sin (L.slot (i, false)).ℓ) ^ 2 /
              (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
            Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) /
            (1 + Real.exp (-(L.slot (i, false)).ℓ))) *
            Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ))
            ≤ (((((Real.sin (L.slot (i, false)).ℓ) ^ 2 /
              (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
            Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) /
            (1 + Real.exp (-(L.slot (i, false)).ℓ))) * 1 :=
              mul_le_mul_of_nonneg_left hgfactor189 hnnlogistic189
          _ = (((((Real.sin (L.slot (i, false)).ℓ) ^ 2 /
              (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) *
            Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) /
            (1 + Real.exp (-(L.slot (i, false)).ℓ))) := mul_one _
      exact le_trans hinv189 (le_trans hlogistic189 (le_trans hsech189 (le_trans hweib189 hlogle189)))


    have hSIle189 : ∀ i : I, ((L.slot (i, false)).m * (L.slot (i, false)).b * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ))) * Real.exp ((L.slot (i, false)).x / 2)) ≤ (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) := by
      intro i
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j => (L.slot (j, false)).m * (L.slot (j, false)).b *
          (L.slot (j, false)).ℓ * Real.exp ((L.slot (j, false)).x / 2))
        (fun j _ => mul_nonneg (hBnonneg j) (Real.exp_pos _).le)
        (Finset.mem_univ i))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsat189 i)
          (mul_nonneg (L.slot (i, false)).weight.le
            (hbpos149 (i, false)).le))
        (Real.exp_pos _).le
    calc (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ))))
        = ∑ i, ((L.slot (i, false)).m * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * Real.exp (-(L.slot (i, false)).x / 2)) * ((L.slot (i, false)).m * (L.slot (i, false)).b * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ))) * Real.exp ((L.slot (i, false)).x / 2)) :=
          Finset.sum_congr rfl fun i _ => hterm189 i
      _ ≤ ∑ i, ((L.slot (i, false)).m * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * Real.exp (-(L.slot (i, false)).x / 2)) * (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hSIle189 i)
              (mul_nonneg (hAnonneg i) (Real.exp_pos _).le)
      _ = (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * Real.exp (-(L.slot (i, false)).x / 2)) * (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) := by
          rw [Finset.sum_mul]
  have hrewardcharge : |L.reward R χ| ≤ |L.reward R χ| :=
    le_refl _

  have hnumeric :
        (min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) / (1 + Real.exp (-L.ret.gap / 2)) ≤
      (1 + Real.exp (-L.ret.gap / 2)) *
        ((2 - 2 / L.d.N) * G.g * L.mass) := by
    have heq2 : (1 + Real.exp (-L.ret.gap / 2)) *
          ((2 - 2 / L.d.N) * G.g) * L.mass =
        (1 + Real.exp (-L.ret.gap / 2)) *
          ((2 - 2 / L.d.N) * G.g * L.mass) := by ring
    rw [heq2] at hcoeffcondK
    exact hcoeffcondK

  have hmain : (min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) /
        (1 + Real.exp (-L.ret.gap / 2)) ^ 2 ≤
      ((2 - 2 / L.d.N) * G.g) * L.mass := by
    apply le_of_mul_le_mul_left _ hfactorpos
    have hs189 : (1 + Real.exp (-L.ret.gap / 2)) ≠ 0 :=
      ne_of_gt hfactorpos
    have hgapne189 : (2 * (1 + Real.exp (-L.ret.gap))) ≠ 0 :=
      ne_of_gt hunitpos189
    have heq189 : (1 + Real.exp (-L.ret.gap / 2)) *
          ((min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) /
            (1 + Real.exp (-L.ret.gap / 2)) ^ 2) =
        (min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) /
          (1 + Real.exp (-L.ret.gap / 2)) := by
      field_simp <;> ring
    calc (1 + Real.exp (-L.ret.gap / 2)) *
            ((min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) /
              (1 + Real.exp (-L.ret.gap / 2)) ^ 2)
        = (min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) /
            (1 + Real.exp (-L.ret.gap / 2)) := heq189
      _ ≤ (min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) /
            (1 + Real.exp (-L.ret.gap / 2)) :=
        by
          have h189 : min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass ≤
              min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass := by
            exact min_le_min (max_le_max hcovercharge hrewardcharge) (le_refl L.mass)
          have h189b := mul_le_mul_of_nonneg_right h189
            (inv_nonneg.mpr hfactorpos.le)
          simpa [div_eq_mul_inv] using h189b
      _ ≤ (1 + Real.exp (-L.ret.gap / 2)) *
          (((2 - 2 / L.d.N) * G.g) * L.mass) := hnumeric
  have hcovernn : (0 : ℝ) ≤ L.cover := by
    rw [hcoverexact]
    have hUnn : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
        (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hAnonneg i) (Real.exp_pos _).le
    have hVnn : (0 : ℝ) ≤ ∑ i, (L.slot (i, false)).m *
        (L.slot (i, false)).b * (L.slot (i, false)).ℓ *
        Real.exp ((L.slot (i, false)).x / 2) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hBnonneg i) (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg hcoeff hUnn) hVnn
  have hVnn189 : (0 : ℝ) ≤ ∑ a, (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (L.slot (L.step a).low).weight.le
        (L.slot (L.step a).high).weight.le) (hbpos149 _).le)
        (hbpos149 _).le) (L.slot (L.step a).low).pos.le
  have hVeq189 : 24 * (∑ a, (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) =
      ∑ a, 24 * (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hVle189 : (∑ a, (L.slot (L.step a).low).m *
        (L.slot (L.step a).high).m * (L.slot (L.step a).low).b *
        (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) ≤
      M * B * ∑ a, (L.slot (L.step a).low).m *
        (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ := by
    have hstep189 := hstepcharge
    rw [← hVeq189] at hstep189
    have heq189 : 24 * M * B * (∑ a, (L.slot (L.step a).low).m *
          (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ) =
        24 * (M * B * ∑ a, (L.slot (L.step a).low).m *
          (L.slot (L.step a).low).b * (L.slot (L.step a).low).ℓ) := by ring
    rw [heq189] at hstep189
    exact le_of_mul_le_mul_left hstep189 (by norm_num)
  have hcoeffPsi189 :
        (min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) / (1 + Real.exp (-L.ret.gap / 2)) ≤
      (1 + Real.exp (-L.ret.gap / 2)) * ((2 - 2 / L.d.N) * G.g) * L.mass := by
    exact hcoeff189
  have hQeq189 : (∑ i, (L.slot (i, false)).b *
        ((L.slot (i, false)).mass + (L.slot (i, true)).mass)) =
      (1 + Real.exp (-L.ret.gap / 2)) *
        (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
          (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hmasspair i]
    ring
  have hDleQ189 : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) ≤
      ∑ i, (L.slot (i, false)).b *
        ((L.slot (i, false)).mass + (L.slot (i, true)).mass) := hAle
  have hκ189 : (min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass) /
        (1 + Real.exp (-L.ret.gap / 2)) ^ 2 ≤
      ((2 - 2 / L.d.N) * G.g) * L.mass :=
    hmain
  have hratio189 : ∃ α β γ δ ε ζ : ℝ, α = L.cover / L.mass ∧
      β = |L.reward R χ| / L.mass ∧
      γ = α / (2 * (1 + Real.exp (-L.ret.gap))) ∧
      δ = (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) / L.mass ∧
      ε = (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ *
        Real.exp ((L.slot (i, false)).x / 2)) ∧
      γ = δ * ε ∧
      ζ = (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass ∧
      ζ ≤ γ ∧
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ 0 ≤ ε ∧ 0 ≤ ζ ∧
      ((min (max ζ β) 1) / (1 + Real.exp (-L.ret.gap / 2)) ^ 2 ≤
        (2 - 2 / L.d.N) * G.g ∨ L.mass = 0) := by
    have hγeq189 : (L.cover / L.mass) /
          (2 * (1 + Real.exp (-L.ret.gap))) =
        ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) / L.mass) *
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ *
        Real.exp ((L.slot (i, false)).x / 2)) := by
      by_cases hm189 : L.mass = 0
      · simp [hm189]
      · rw [hcoverexact]
        field_simp [hm189, ne_of_gt hunitpos189] <;> ring
    have hζnn189 : (0 : ℝ) ≤ (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass :=
      div_nonneg hdiagnn189 hmassnn
    have hζle189 : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass ≤
        (L.cover / L.mass) / (2 * (1 + Real.exp (-L.ret.gap))) := by
      by_cases hm189 : L.mass = 0
      · simp [hm189]
      · have hmpos189 : (0 : ℝ) < L.mass :=
          lt_of_le_of_ne hmassnn (Ne.symm hm189)
        rw [hγeq189]
        have h189 : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass ≤
            ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * Real.exp (-(L.slot (i, false)).x / 2)) * (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2))) / L.mass :=
          by
            rw [div_le_div_iff₀ hmpos189 hmpos189]
            exact mul_le_mul_of_nonneg_right hdiagle189 hmpos189.le
        have heq189 : ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * Real.exp (-(L.slot (i, false)).x / 2)) * (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2))) / L.mass =
            ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * Real.exp (-(L.slot (i, false)).x / 2)) / L.mass) * (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).ℓ * Real.exp ((L.slot (i, false)).x / 2)) := by ring
        rwa [heq189] at h189
    refine ⟨L.cover / L.mass, |L.reward R χ| / L.mass,
      (L.cover / L.mass) / (2 * (1 + Real.exp (-L.ret.gap))),
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (1 - Real.exp (-(L.slot (i, false)).ℓ)) *
        Real.exp (-(L.slot (i, false)).x / 2)) / L.mass,
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ *
        Real.exp ((L.slot (i, false)).x / 2)),
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass,
      rfl, rfl, rfl, rfl, rfl, hγeq189, rfl, hζle189,
      div_nonneg hcovernn hmassnn, div_nonneg (abs_nonneg _) hmassnn,
      div_nonneg (div_nonneg hcovernn hmassnn) hunitpos189.le,
      div_nonneg hAxnn189 hmassnn, hBxnn189, hζnn189, ?_⟩
    by_cases hm189 : L.mass = 0
    · exact Or.inr hm189
    · left
      have hmpos189 : (0 : ℝ) < L.mass :=
        lt_of_le_of_ne hmassnn (Ne.symm hm189)
      have hs189 : (1 + Real.exp (-L.ret.gap / 2)) ≠ 0 :=
        ne_of_gt hfactorpos
      have hgapne189 : (2 * (1 + Real.exp (-L.ret.gap))) ≠ 0 :=
        ne_of_gt hunitpos189
      have hγmass189 : ((L.cover / L.mass) /
            (2 * (1 + Real.exp (-L.ret.gap)))) * L.mass =
          L.cover / (2 * (1 + Real.exp (-L.ret.gap))) := by
        field_simp [hm189, hgapne189]
      have hβmass189 : (|L.reward R χ| / L.mass) * L.mass =
          |L.reward R χ| := by
        field_simp [hm189]
      have hζmass189 : ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass) * L.mass =
          (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) := by
        exact div_mul_cancel₀ _ hm189
      have hmaxmass189 : (max ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass) (|L.reward R χ| / L.mass)) * L.mass =
          max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ| := by
        rcases le_total ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass) (|L.reward R χ| / L.mass) with hle189 | hle189
        · have h189 : (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) ≤ |L.reward R χ| := by
            have h189b := mul_le_mul_of_nonneg_right hle189 hmpos189.le
            rwa [hζmass189, hβmass189] at h189b
          rw [max_eq_right hle189, hβmass189, max_eq_right h189]
        · have h189 : |L.reward R χ| ≤ (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) := by
            have h189b := mul_le_mul_of_nonneg_right hle189 hmpos189.le
            rwa [hβmass189, hζmass189] at h189b
          rw [max_eq_left hle189, hζmass189, max_eq_left h189]
      have hminmax189 : min (max ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass) (|L.reward R χ| / L.mass)) 1 * L.mass =
          min (max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ|) L.mass := by
        rcases le_total (max ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass) (|L.reward R χ| / L.mass)) 1 with hle189 | hle189
        · have h189 : max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ| ≤ L.mass := by
            have h189b := mul_le_mul_of_nonneg_right hle189 hmpos189.le
            rwa [hmaxmass189, one_mul] at h189b
          rw [min_eq_left hle189, min_eq_left h189, hmaxmass189]
        · have h189 : L.mass ≤ max (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) |L.reward R χ| := by
            have h189b := mul_le_mul_of_nonneg_right hle189 hmpos189.le
            rwa [hmaxmass189, one_mul] at h189b
          rw [min_eq_right hle189, min_eq_right h189, one_mul]
      apply le_of_mul_le_mul_right _ hmpos189
      have heq189 : ((min (max ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass) (|L.reward R χ| / L.mass)) 1) /
            (1 + Real.exp (-L.ret.gap / 2)) ^ 2) * L.mass =
          (min (max ((∑ i, (L.slot (i, false)).m * (L.slot (i, false)).m * (L.slot (i, false)).b * (L.slot (i, false)).b * (1 - Real.exp (-(L.slot (i, false)).ℓ)) * ((((((Real.sin (L.slot (i, false)).ℓ) ^ 2 / (2 + (L.slot (i, false)).ℓ ^ 2) ^ 3 / (1 + Real.log (1 + (L.slot (i, false)).ℓ))) * Real.exp (-Real.sqrt (L.slot (i, false)).ℓ)) / Real.cosh (L.slot (i, false)).ℓ) / (1 + Real.exp (-(L.slot (i, false)).ℓ))) * Real.exp (-Real.exp (1 / (L.slot (i, false)).ℓ)))) / L.mass) (|L.reward R χ| / L.mass)) 1 * L.mass) /
            (1 + Real.exp (-L.ret.gap / 2)) ^ 2 := by
        ring
      rw [heq189, hminmax189]
      exact hmain
  refine ⟨hKle2, hMle, hcardle, hT0le150, haggcharge, hcardcharge, hchargeK, hVle189, hmain, ?_, hcovernn, hWceil, hbound, hfloor, hratio, ⟨∑ a, (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ, rfl, hVnn189, hVle189⟩, ⟨δ, Φ, δ, hδpos, hbound, hΦnn, hratio, hδpos, hfloor, le_refl Φ, le_refl δ, le_refl δ⟩, hchargeB, hQeq189, hcross, hcoverexact, hmassexact, ⟨(2 - 2 / L.d.N) * G.g, rfl, hκ189, hgnn189⟩, hratio189, ⟨T, hT, hTreal, hTle⟩, ⟨δ, hδpos, hbound, hfloor, hcoeff189, hmax148⟩, hbpos149⟩
  have hre : L.reward R χ ≤ |L.reward R χ| := le_abs_self _
  linarith only [hre, hcovernn, hgnn189]
