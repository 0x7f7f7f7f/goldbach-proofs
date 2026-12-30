import Conjectures.EdgePublic.GeoPotentialRangeGeometry.ChartBounds

noncomputable section
open Filter Topology
namespace PotentialRange

theorem window_nonempty {d : ℕ} (_hd : 2 ≤ d) : Nonempty (Window d) := by
  let φ : ContDiffBump (0 : Flat d) := ⟨1,2,zero_lt_one,by norm_num⟩
  refine ⟨φ,φ.contDiff,φ.nonneg',fun _ => φ.le_one,φ.neg,?_,?_⟩
  · intro z hz
    apply φ.one_of_mem_closedBall
    simpa [Metric.mem_closedBall,φ] using hz
  · intro z hz
    apply φ.zero_of_le_dist
    simpa [φ] using hz

/-- A failing cap is used as the center before the anchor is selected.
The chart is only required to lift particles away from its pole. -/
private theorem scene_of_bad {d : ℕ} {s l u : ℝ} {T : ℝ}
    (hfail : ¬ Recovery d s l u) (ht : 2^d ≤ T) :
    ∃ (N : ℕ) (x : Fin N → Point d) (h r : ℝ) (o : Point d),
      2 ≤ N ∧ best s x ∧ Coarse x l u h ∧ T < (N:ℝ)*h^d ∧
      h/2 < r ∧ r ≤ h ∧ sphere o ∧
      ¬ (l*((N:ℝ)*r^d) ≤ population x o r ∧ population x o r ≤ u*((N:ℝ)*r^d)) := by
  by_contra! hall
  refine hfail ⟨T,ht,?_⟩
  intro N hn x hx h hc hg r hr hr' o ho
  exact hall N x h r o hn hx hc hg hr hr' ho

theorem crash_of_not_recovery {d : ℕ} {s l u : ℝ} (hd : 2 ≤ d)
    (_hl : 0 < l) (_hu : 0 < u)
    (hmac : ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ N : ℕ, 2 ≤ N → T < (N:ℝ) →
      ∀ x : Fin N → Point d, best s x → ∀ r : ℝ, δ ≤ r → r ≤ 2 → densityAt x l u r)
    (hfail : ¬ Recovery d s l u) :
    ∃ P : ℕ → Scene d s l u, Crash P ∧ ∀ n, ∃ r : ℝ,
      (P n).h/2 < r ∧ r ≤ (P n).h ∧
      ¬ (l*((↑(P n).N:ℝ)*r^d) ≤ population (P n).x (P n).o r ∧
          population (P n).x (P n).o r ≤ u*((↑(P n).N:ℝ)*r^d)) := by
  obtain ⟨T,hT⟩ := hmac (1/2) (by norm_num)
  have build (n : ℕ) :
      ∃ P : Scene d s l u, (n:ℝ) < P.K ∧ ∃ r : ℝ,
        P.h/2 < r ∧ r ≤ P.h ∧
        ¬ (l*((P.N:ℝ)*r^d) ≤ population P.x P.o r ∧
            population P.x P.o r ≤ u*((P.N:ℝ)*r^d)) := by
    let U := max ((2:ℝ)^d) (max (n:ℝ) (T*2^d))
    obtain ⟨N,x,h,r,o,hn,hx,hc,hg,hr,hr',ho,hbad⟩ :=
      scene_of_bad hfail (show (2:ℝ)^d ≤ U from le_max_left _ _)
    have hN : T < (N:ℝ) := by
      apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^d)
      exact ((le_max_of_le_right (le_max_right _ _)).trans_lt hg).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.1.le hc.2.1 _) (Nat.cast_nonneg _))
    have hh : h ≤ 1 := by
      by_contra! ht
      exact hbad (hT N hn hN x hx r (by linarith) (hr'.trans hc.2.1) o ho)
    obtain ⟨a,ha⟩ := penalized_anchor hx hn hc.1 o
    obtain ⟨chart⟩ := stereo_exists hd hc.1 ho
    have lift (i : Fin N) : ∃ z : Flat d, chord o (x i) < 2 → chart.act z = x i := by
      by_cases e : chord o (x i) < 2
      · obtain ⟨z,hz⟩ := chart.lift (x i) (hx.1.1 i) e
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h => (e h).elim⟩
    choose z hz using lift
    refine ⟨⟨N,x,h,o,a,hn,hx,hc,hh,ho,ha,chart,z,hz⟩, ?_, r,hr,hr',hbad⟩
    exact (le_max_of_le_right (le_max_left _ _)).trans_lt hg
  choose P hp using build
  have hK : Tendsto (fun n => (P n).K) atTop atTop :=
    tendsto_atTop_mono (fun n => (hp n).1.le) tendsto_natCast_atTop_atTop
  refine ⟨P, ⟨tendsto_order.mpr ⟨?_,?_⟩,hK⟩,fun n => (hp n).2⟩
  · exact fun t ht => Eventually.of_forall fun n => ht.trans (P n).hc.1
  · intro ε hε
    obtain ⟨T',ht⟩ := hmac (ε/2) (by positivity)
    filter_upwards [hK.eventually (eventually_gt_atTop T')] with n hn
    have hN : T' < ((P n).N : ℝ) :=
      hn.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ (P n).hc.1.le (P n).hh))
    obtain ⟨r,hr,hr',bad⟩ := (hp n).2
    by_contra! hn'
    exact bad (ht _ (P n).hn hN _ (P n).hb r (by linarith) (hr'.trans (P n).hc.2.1)
      _ (P n).ho)

end PotentialRange
end
