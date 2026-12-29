import Conjectures.TriangleLogSaving.Hd01.SampleChoice
import Conjectures.TriangleLogSaving.Hd01.Clean
import Conjectures.TriangleLogSaving.Hd01.Choose

-- ArSupply
section
open Finset Real Filter
noncomputable section
namespace HD01.Ar

variable {Y Z z d P R H : ℕ} {D : Finset ℕ} {α ε : ℝ}

theorem select_good [Fact P.Prime] (s : Sample Y Z d P z D)
    (hH : 1 ≤ H) (hh : H ≤ Y) (hR : 2*Z+10 ≤ R)
    (hc : Cleanable Y H R D (threshold / Z))
    (hn : (D.card:ℝ) ≤ 4*(d:ℝ)/log Y)
    (hlocal : ∀ t ∈ D, ((Grid.close D (ε*d) t).card:ℝ) ≤ (α^2/2)*(4*(d:ℝ)/log Y)) :
    ∃ (b n₀ : ℕ) (S : Finset (Cell Y Z z D)), Good Y Z z R d b n₀ D S (measure Y) α ε
      (density (threshold / Z)) (spread (FP.mainConstant Z H) (density (threshold / Z))) := by
  obtain ⟨U,hi,hu,hs⟩ := clean_cells s hc
  have ha : 0 < threshold / Z := div_pos threshold_pos (Nat.cast_pos.mpr s.scale.zpos)
  have hf (x) (hx : x ∈ U) (y) (hy : y ∈ U) (he : x.mid = y.mid) (i : Fin 4)
      (he' : edge 1 x i = edge 1 y i) : x = y :=
    hi hx hy (recover_edge he i he')
  obtain ⟨m,b,T,ht,hm,hb,hb',hne,hmid,hstable,hsep,hsize⟩ :=
    select_family U Cell.mid Cell.row Cell.col (edge 1) s.scale.ypos (by omega : 5 ≤ R) ha
      (fun x => mem_Icc.mpr x.mid_bounds)
      (fun x => (s.divs.shape x.row x.rowcol.1).1)
      (fun x => (s.divs.shape x.col x.rowcol.2).1) hf hs
  have hi' := hi.mono (show (↑T : Set (Cell Y Z z D)) ⊆ ↑U from ht)
  exact ⟨b,3*(z+2)*m,T,good_family s.scale s.divs hH hh hR (density_pos ha) hn hlocal T hne
    hi' (fun x hx => hu x (ht hx)) hm hmid hb hb' hstable hsep hsize⟩

/-- All constants are chosen before the local window parameter. -/
theorem supply :
    ∃ Z : ℕ, 4 ≤ Z ∧ ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∀ α : ℝ, 0 < α → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ R : ℕ in atTop,
    ∀ k : ℕ, Z ≤ k → ∀ᶠ Y : ℕ in atTop,
      ∃ (z b n₀ : ℕ) (D : Finset ℕ) (S : Finset (Cell Y Z z D))
        (μ : Fin 4 → ℕ × ℕ → ℝ), Good Y Z z R (k*Y^125) b n₀ D S μ α ε c C := by
  obtain ⟨Z,hZ,he⟩ := enough
  have ha : 0 < threshold / Z := div_pos threshold_pos (Nat.cast_pos.mpr (by omega))
  obtain ⟨H,hH,clean⟩ := DC.clean _ ha
  have hc := density_pos ha
  refine ⟨Z,hZ,density (threshold / Z),spread (FP.mainConstant Z H) (density (threshold / Z)),
    hc,spread_ge (zero_le_one.trans (const_ge hZ hH)) hc,?_⟩
  intro α hα
  obtain ⟨ε,hε,near⟩ := DC.local_count α hα
  refine ⟨ε,hε,?_⟩
  filter_upwards [clean,eventually_ge_atTop (2*Z+10)] with R hclean hR
  intro k hk
  filter_upwards [he k hk,hclean,near,eventually_ge_atTop H] with Y hs hcl hloc hh
  obtain ⟨P,hp,hs⟩ := hs
  have : Fact P.Prime := ⟨hp⟩
  obtain ⟨z,D,s⟩ := hs
  obtain ⟨hn,hlocal⟩ := hloc _ D s.scale.dlow s.divs
  have hc' : Cleanable Y H R D (threshold / Z) :=
    fun U => hcl _ D U s.scale.dlow s.divs
  obtain ⟨b,n₀,S,hg⟩ := select_good s hH hh hR hc' hn hlocal
  exact ⟨z,b,n₀,D,S,measure Y,hg⟩

end HD01.Ar
end
end

-- Assemble
section
/-!
Fix all loss constants before taking the large scales. In particular
the reference measure bounds are independent of the prime window.
-/
open Finset Filter Real
open scoped Classical
noncomputable section
namespace HD01.Out

theorem ranges {R Z : ℕ} (hR : 5 ≤ R) (hZ : 4 ≤ Z) :
    ∃ k L : ℕ, Z ≤ k ∧ 1 ≤ L ∧
      ∀ Y b N : ℕ, 1 ≤ Y → 24*R ≤ b → b+1 ≤ 25*R →
      Z*Y^2000 ≤ N → N ≤ 75*Z*Y^2000 → SW.Adjust R b (k*Y^125) N L := by
  obtain ⟨A,hA⟩ := SW.adjust_exists hR
  let k := Z + A*(75*Z)
  have hk : Z ≤ k := Nat.le_add_right _ _
  obtain ⟨L,hL⟩ := hA (k^16)
  refine ⟨k,L+1,hk,by omega,?_⟩
  intro Y b N hy hb hu hl hn
  have h0 : Y^2000 ≤ N :=
    (Nat.le_mul_of_pos_left _ (show 0 < Z by omega)).trans hl
  have h1 : 1 ≤ N := (Nat.one_le_pow _ _ hy).trans h0
  have ht : (k*Y^125)^16 = k^16*Y^2000 := by rw [mul_pow,← pow_mul]
  have hp : A*N ≤ (k*Y^125)^16 := by
    rw [ht]
    refine (Nat.mul_le_mul_left _ hn).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.le_add_left (A*(75*Z)) Z).trans
      (Nat.le_self_pow (by decide : (16:ℕ) ≠ 0) k))
  have hp' : (k*Y^125)^16 ≤ k^16*N := by rw [ht]; exact Nat.mul_le_mul_left _ h0
  intro r hr hr'
  obtain ⟨m,hm,hb',hh,ha⟩ := hL b _ N hb hu h1 hp hp' r hr hr'
  exact ⟨m,hm,hb',hh.trans (Nat.le_succ _),ha⟩

theorem produce :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max N 4, Even n ∧
      Output n (δ*n/(1+log n)^2) := by
  obtain ⟨ρ,hρ,hres⟩ := ready
  obtain ⟨Z,hZ,c,C,hc,hC,h⟩ := Ar.supply
  obtain ⟨η,hη,hsmall⟩ := small_exists hρ hC
  obtain ⟨ε,he,hR⟩ := h η hη
  obtain ⟨R,hsupp,hw,h5⟩ :=
    (hR.and ((SW.windows_eventually ε he).and (eventually_ge_atTop (5:ℕ)))).exists
  obtain ⟨k,L,hk,hL,hadj⟩ := ranges h5 hZ
  have hLZ : 4 ≤ L*Z := hZ.trans (Nat.le_mul_of_pos_left _ hL)
  refine ⟨ratio R L Z ρ c,ratio_pos R hL hZ hρ hc,?_⟩
  intro N
  have ht : Tendsto (fun s : ℕ => (2:ℕ)^s) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hs := Scale.eventually (L*Z) (L*Z) hLZ le_rfl
  have hu : Tendsto (fun Y : ℕ => (Y:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ Y : ℕ in atTop,
      max N 4 ≤ Y ∧ L*(9*(2*Z+2)*(2*Z+2)) ≤ Y ∧ 75*(L*Z) ≤ Y ∧
      1/c ≤ (Y:ℝ) ∧ 160*(↑((4*R+2)^2 : ℕ):ℝ)/ρ ≤ Y := by
    exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((hu.eventually (eventually_ge_atTop _)).and
        (hu.eventually (eventually_ge_atTop _)))))
  obtain ⟨s,hready,⟨z,b,n₀,D,S,μ,hg⟩,⟨P,_,sc⟩,hN,hsize,hbig,h1,h2⟩ :=
    (hres.and (ht.eventually ((hsupp k hk).and (hs.and hev)))).exists
  have ha := hadj _ _ _ sc.ypos hg.blo hg.bhi hg.nlo hg.nhi
  obtain ⟨x,hx,h0,r,hr,hr',hscore⟩ :=
    choose_table hg hρ hC hc hsmall hw he (by omega) hready h1 h2
  obtain ⟨n,hn,hpar,hout⟩ := actual hg hZ hL hρ hc sc hsize hbig ha hr hr' hx h0 hscore
  exact ⟨n,hN.trans hn,hpar,hout⟩

end HD01.Out
end
end
