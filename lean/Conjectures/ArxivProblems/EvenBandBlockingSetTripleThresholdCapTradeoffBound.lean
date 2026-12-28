import Mathlib
theorem EB27: ∀ m d: ℕ,43^m≤2^d+1→27*m≤5*d+4:= by
  intro m d h43
  by_contra hcon
  push_neg at hcon
  have hmpos: 0 < m:=by omega
  have hlt: (2: ℕ)^(27*m)<43^(5*m):= by
    calc (2: ℕ)^(27*m)=(2^27)^m:=by rw [pow_mul]
      _<(43^5)^m:=Nat.pow_lt_pow_left (by norm_num) (by omega: m ≠ 0)
      _ = 43^(5*m):= by rw [← pow_mul]
  have hle1: 43^(5*m)≤(2^d+1)^5:= by
    calc 43^(5*m)=(43^m)^5:= by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (2^d+1)^5:= Nat.pow_le_pow_left h43 5
  have hle2: (2^d+1)^5≤2^(5*d+5):= by
    calc (2^d+1)^5≤(2^(d+1))^5:= by
          apply Nat.pow_le_pow_left _ 5
          rw [pow_succ]
          have h1: 1≤2^d:=Nat.one_le_pow d 2 (by norm_num)
          omega
      _ = 2^(5*d+5):= by
          rw [← pow_mul]
          congr 1
          ring
  have hle3: 2^(5*d+5)≤2^(27*m):= Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem EB65: ∀ m d: ℕ,43^m≤2^d+1→65*m≤12*d+11:= by
  intro m d h43
  by_contra hcon
  push_neg at hcon
  have hmpos: 0 < m:=by omega
  have hlt: (2: ℕ)^(65*m)<43^(12*m):= by
    calc (2: ℕ)^(65*m)=(2^65)^m:=by rw [pow_mul]
      _<(43^12)^m:=Nat.pow_lt_pow_left (by norm_num) (by omega: m ≠ 0)
      _ = 43^(12*m):= by rw [← pow_mul]
  have hle1: 43^(12*m)≤(2^d+1)^12:= by
    calc 43^(12*m)=(43^m)^12:= by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (2^d+1)^12:= Nat.pow_le_pow_left h43 12
  have hle2: (2^d+1)^12≤2^(12*d+12):= by
    calc (2^d+1)^12≤(2^(d+1))^12:= by
          apply Nat.pow_le_pow_left _ 12
          rw [pow_succ]
          have h1: 1≤2^d:=Nat.one_le_pow d 2 (by norm_num)
          omega
      _ = 2^(12*d+12):= by
          rw [← pow_mul]
          congr 1
          ring
  have hle3: 2^(12*d+12)≤2^(65*m):= Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem EBPw: ∀ C m d a b: ℕ,0 < a→0 < b → C^m≤2^d+1→2^a < C^b → a*m ≤ b*d+(b-1):= by
  intro C m d a b ha hb hC hlt0
  by_contra hcon
  push_neg at hcon
  have hmpos: 0 < m:=by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp at hcon
    · exact hmpos
  have hlt: (2: ℕ)^(a*m) < C^(b*m):= by
    calc (2: ℕ)^(a*m)=(2^a)^m:=by rw [pow_mul]
      _<(C^b)^m:=Nat.pow_lt_pow_left hlt0 (by omega: m ≠ 0)
      _ = C^(b*m):= by rw [← pow_mul]
  have hle1: C^(b*m)≤(2^d+1)^b:=by
    calc C^(b*m)=(C^m)^b:=by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (2^d+1)^b:=Nat.pow_le_pow_left hC b
  have hle2: (2^d+1)^b≤2^(b*d+b):= by
    calc (2^d+1)^b≤(2^(d+1))^b:=by
          apply Nat.pow_le_pow_left _ b
          rw [pow_succ]
          have h1: 1≤2^d:=Nat.one_le_pow d 2 (by norm_num)
          omega
      _ = 2^(b*d+b):= by
          rw [← pow_mul]
          congr 1
          ring
  have hle3: 2^(b*d+b)≤2^(a*m):= Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem EBSl: ∀ m d: ℕ,d % 6=1 ∨ d % 6=5→43^m≤2^d+1→(2*d+1)^m≤2^d+1→7*m ≤ d+6∧15*m≤2*d+17∧8*m ≤ d+13:= by
  intro m d hres h43 h2d
  have hbase: ∀ C: ℕ,C≤2*d+1 → C^m≤2^d+1:= fun C hC=>le_trans (Nat.pow_le_pow_left hC m) h2d
  by_cases h1: d<32
  · have h:=EB27 m d h43
    clear h43 h2d hbase
    interval_cases d <;> omega
  by_cases h2: d<40
  · have h:=EBPw 65 m d 12 2 (by norm_num) (by norm_num) (hbase 65 (by omega)) (by norm_num)
    clear h43 h2d hbase
    refine ⟨?_,?_,?_⟩ <;> rcases hres with hres | hres <;> omega
  by_cases h3: d<48
  · have h:=EBPw 81 m d 19 3 (by norm_num) (by norm_num) (hbase 81 (by omega)) (by norm_num)
    clear h43 h2d hbase
    interval_cases d <;> omega
  by_cases h4: d<64
  · have h:=EBPw 97 m d 13 2 (by norm_num) (by norm_num) (hbase 97 (by omega)) (by norm_num)
    clear h43 h2d hbase
    interval_cases d <;> omega
  by_cases h5: d<100
  · have h:=EBPw 129 m d 14 2 (by norm_num) (by norm_num) (hbase 129 (by omega)) (by norm_num)
    clear h43 h2d hbase
    refine ⟨?_,?_,?_⟩ <;> rcases hres with hres | hres <;> omega
  by_cases h6: d<200
  · have h:=EBPw 201 m d 15 2 (by norm_num) (by norm_num) (hbase 201 (by omega)) (by norm_num)
    clear h43 h2d hbase
    refine ⟨?_,?_,?_⟩ <;> rcases hres with hres | hres <;> omega
  by_cases h7: d<500
  · have h:=EBPw 401 m d 17 2 (by norm_num) (by norm_num) (hbase 401 (by omega)) (by norm_num)
    clear h43 h2d hbase
    refine ⟨?_,?_,?_⟩ <;> rcases hres with hres | hres <;> omega
  by_cases h8: d<1000
  · have h:=EBPw 1001 m d 19 2 (by norm_num) (by norm_num) (hbase 1001 (by omega)) (by norm_num)
    omega
  · have h:=EBPw 2001 m d 21 2 (by norm_num) (by norm_num) (hbase 2001 (by omega)) (by norm_num)
    clear h43 h2d hbase
    refine ⟨?_,?_,?_⟩ <;> rcases hres with hres | hres <;> omega
theorem EBMS: ∀ (L D: Finset ℕ) (f: ℕ → ℕ),(∀ ℓ ∈ L,f ℓ ∈ D ∧ ℓ∣2^(f ℓ)+1∧2*f ℓ ∣ ℓ-1)→(∀ Y: ℕ,∀ d ∈ D,((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ min (Y/(2*d)) (Nat.sqrt (Y/10))∧7*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ d+6∧15*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+17∧8*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ d+13∧(483 ≤ d→29*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(1031 ≤ d→33*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(2184 ≤ d→37*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(4599 ≤ d→41*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(9636 ≤ d→45*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(20109 ≤ d→49*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(41828 ≤ d→53*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(86755 ≤ d→57*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(179495 ≤ d→61*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(370574 ≤ d→65*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)) → ∀ Y: ℕ,(L.filter (fun ℓ=>ℓ ≤ Y)).card ≤ ∑ d ∈ D,min (min (Y/(2*d)) (Nat.sqrt (Y/10))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (max ((2*d+1)/65) 12149))))))))))))):= by
  intro L D f hfD hfb Y
  have hsum: (L.filter (fun ℓ=>ℓ ≤ Y)).card = ∑ d ∈ D,((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card:=by
    apply Finset.card_eq_sum_card_fiberwise
    intro ℓ hℓ
    exact (hfD ℓ (Finset.mem_filter.mp hℓ).1).1
  rw [hsum]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hmin,h7,h15,h8,h29,h33,h37,h41,h45,h49,h53,h57,h61,h65⟩:=hfb Y d hd
  apply le_min hmin
  apply le_min
  · rw [Nat.le_div_iff_mul_le (by norm_num: 0<7)]
    omega
  · apply le_min
    · rw [Nat.le_div_iff_mul_le (by norm_num: 0<15)]
      omega
    · apply le_min
      · rw [Nat.le_div_iff_mul_le (by norm_num: 0<8)]
        omega
      · apply le_min
        · omega
        · apply le_min
          · omega
          · apply le_min
            · omega
            · apply le_min
              · omega
              · apply le_min
                · omega
                · apply le_min
                  · omega
                  · apply le_min
                    · omega
                    · apply le_min
                      · omega
                      · apply le_min
                        · omega
                        · omega
theorem EBIM: ∀ (L: Finset ℕ) (Y c: ℕ),(∑ ℓ ∈ L,c*(if ℓ ≤ Y then 1 else 0)) = c*(L.filter (fun ℓ=>ℓ ≤ Y)).card:=by
  intro L Y c
  rw [← Finset.mul_sum,← Finset.sum_filter]
  simp [Finset.sum_const,mul_comm]
theorem EBRationalEight: ∀ (L: Finset ℕ) (B m Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 k0 k1 k2 k3 k4 k5 k6 k7 k8 C1 C2 C3 C4 C5 C6 C7 C8: ℕ),(∏ ℓ ∈ L,ℓ)≤3^B→(∀ ℓ ∈ L,43 ≤ ℓ) → Y1 ≤ Y2 → Y2 ≤ Y3 → Y3 ≤ Y4 → Y4 ≤ Y5 → Y5 ≤ Y6 → Y6 ≤ Y7 → Y7 ≤ Y8 → k0 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → k4 ≤ k5 → k5 ≤ k6 → k6 ≤ k7 → k7 ≤ k8→3^k0≤43^m→3^k1≤(Y1+1)^m→3^k2≤(Y2+1)^m→3^k3≤(Y3+1)^m→3^k4≤(Y4+1)^m→3^k5≤(Y5+1)^m→3^k6≤(Y6+1)^m→3^k7≤(Y7+1)^m→3^k8≤(Y8+1)^m→(L.filter (fun ℓ=>ℓ ≤ Y1)).card ≤ C1→(L.filter (fun ℓ=>ℓ ≤ Y2)).card ≤ C2→(L.filter (fun ℓ=>ℓ ≤ Y3)).card ≤ C3→(L.filter (fun ℓ=>ℓ ≤ Y4)).card ≤ C4→(L.filter (fun ℓ=>ℓ ≤ Y5)).card ≤ C5→(L.filter (fun ℓ=>ℓ ≤ Y6)).card ≤ C6→(L.filter (fun ℓ=>ℓ ≤ Y7)).card ≤ C7→(L.filter (fun ℓ=>ℓ ≤ Y8)).card ≤ C8→(∑ ℓ ∈ L,if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8) ≤ m*B ∧ k8*L.card ≤ m*B+(k1-k0)*C1+(k2-k1)*C2+(k3-k2)*C3+(k4-k3)*C4+(k5-k4)*C5+(k6-k5)*C6+(k7-k6)*C7+(k8-k7)*C8:= by
  intro L B m Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 k0 k1 k2 k3 k4 k5 k6 k7 k8 C1 C2 C3 C4 C5 C6 C7 C8 hpl h43 hY12 hY23 hY34 hY45 hY56 hY67 hY78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8
  set w: ℕ → ℕ:=fun ℓ=>if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8 with hwdef
  have hw_le: ∀ ℓ: ℕ,w ℓ ≤ k8:= by
    intro ℓ
    show (if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8) ≤ k8
    split_ifs <;> omega
  have hw_pow: ∀ ℓ ∈ L,3^(w ℓ) ≤ ℓ^m:=by
    intro ℓ hℓ
    have h43ℓ: 43 ≤ ℓ:=h43 ℓ hℓ
    show 3^(if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8) ≤ ℓ^m
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    · exact le_trans hp0 (Nat.pow_le_pow_left h43ℓ m)
    · exact le_trans hp1 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp2 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp3 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp4 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp5 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp6 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp7 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp8 (Nat.pow_le_pow_left (by omega) m)
  have hw_deficit: ∀ ℓ: ℕ,k8-w ℓ≤(k1-k0)*(if ℓ ≤ Y1 then 1 else 0)+(k2-k1)*(if ℓ ≤ Y2 then 1 else 0)+(k3-k2)*(if ℓ ≤ Y3 then 1 else 0)+(k4-k3)*(if ℓ ≤ Y4 then 1 else 0)+(k5-k4)*(if ℓ ≤ Y5 then 1 else 0)+(k6-k5)*(if ℓ ≤ Y6 then 1 else 0)+(k7-k6)*(if ℓ ≤ Y7 then 1 else 0)+(k8-k7)*(if ℓ ≤ Y8 then 1 else 0):= by
    intro ℓ
    show k8-(if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8)≤(k1-k0)*(if ℓ ≤ Y1 then 1 else 0)+(k2-k1)*(if ℓ ≤ Y2 then 1 else 0)+(k3-k2)*(if ℓ ≤ Y3 then 1 else 0)+(k4-k3)*(if ℓ ≤ Y4 then 1 else 0)+(k5-k4)*(if ℓ ≤ Y5 then 1 else 0)+(k6-k5)*(if ℓ ≤ Y6 then 1 else 0)+(k7-k6)*(if ℓ ≤ Y7 then 1 else 0)+(k8-k7)*(if ℓ ≤ Y8 then 1 else 0)
    by_cases h1: ℓ ≤ Y1
    · simp [show ℓ ≤ Y1 from by omega,show ℓ ≤ Y2 from by omega,show ℓ ≤ Y3 from by omega,show ℓ ≤ Y4 from by omega,show ℓ ≤ Y5 from by omega,show ℓ ≤ Y6 from by omega,show ℓ ≤ Y7 from by omega,show ℓ ≤ Y8 from by omega] <;> omega
    ·
      by_cases h2: ℓ ≤ Y2
      · simp [h1,show ℓ ≤ Y2 from by omega,show ℓ ≤ Y3 from by omega,show ℓ ≤ Y4 from by omega,show ℓ ≤ Y5 from by omega,show ℓ ≤ Y6 from by omega,show ℓ ≤ Y7 from by omega,show ℓ ≤ Y8 from by omega] <;> omega
      ·
        by_cases h3: ℓ ≤ Y3
        · simp [h1,h2,show ℓ ≤ Y3 from by omega,show ℓ ≤ Y4 from by omega,show ℓ ≤ Y5 from by omega,show ℓ ≤ Y6 from by omega,show ℓ ≤ Y7 from by omega,show ℓ ≤ Y8 from by omega] <;> omega
        ·
          by_cases h4: ℓ ≤ Y4
          · simp [h1,h2,h3,show ℓ ≤ Y4 from by omega,show ℓ ≤ Y5 from by omega,show ℓ ≤ Y6 from by omega,show ℓ ≤ Y7 from by omega,show ℓ ≤ Y8 from by omega] <;> omega
          ·
            by_cases h5: ℓ ≤ Y5
            · simp [h1,h2,h3,h4,show ℓ ≤ Y5 from by omega,show ℓ ≤ Y6 from by omega,show ℓ ≤ Y7 from by omega,show ℓ ≤ Y8 from by omega] <;> omega
            ·
              by_cases h6: ℓ ≤ Y6
              · simp [h1,h2,h3,h4,h5,show ℓ ≤ Y6 from by omega,show ℓ ≤ Y7 from by omega,show ℓ ≤ Y8 from by omega] <;> omega
              ·
                by_cases h7: ℓ ≤ Y7
                · simp [h1,h2,h3,h4,h5,h6,show ℓ ≤ Y7 from by omega,show ℓ ≤ Y8 from by omega] <;> omega
                ·
                  by_cases h8: ℓ ≤ Y8
                  · simp [h1,h2,h3,h4,h5,h6,h7,show ℓ ≤ Y8 from by omega] <;> omega
                  · simp [h1,h2,h3,h4,h5,h6,h7,h8] <;> omega
  have hprod_pow: 3^(∑ ℓ ∈ L,w ℓ)≤3^(m*B):= by
    calc 3^(∑ ℓ ∈ L,w ℓ) = ∏ ℓ ∈ L,3^(w ℓ):= (Finset.prod_pow_eq_pow_sum L w 3).symm
      _ ≤ ∏ ℓ ∈ L,ℓ^m:=Finset.prod_le_prod' (fun ℓ hℓ=>hw_pow ℓ hℓ)
      _ = (∏ ℓ ∈ L,ℓ)^m:=Finset.prod_pow L m (fun ℓ=>ℓ)
      _ ≤ (3^B)^m:=Nat.pow_le_pow_left hpl m
      _ = 3^(m*B):= by rw [← pow_mul,mul_comm]
  have hweighted: (∑ ℓ ∈ L,w ℓ) ≤ m*B:=by
    by_contra hcon
    push_neg at hcon
    have hge: 3^(m*B+1)≤3^(∑ ℓ ∈ L,w ℓ):= Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3pow: 3^(m*B+1)=3*3^(m*B):= by
      rw [pow_succ]
      ring
    have hpos: 1≤3^(m*B):= Nat.one_le_pow (m*B) 3 (by norm_num)
    omega
  have hcard_eq: k8*L.card=(∑ ℓ ∈ L,w ℓ)+∑ ℓ ∈ L,(k8-w ℓ):= by
    have hsum: (∑ ℓ ∈ L,(w ℓ+(k8-w ℓ))) = ∑ ℓ ∈ L,k8:= Finset.sum_congr rfl (fun ℓ _=>by have h:=hw_le ℓ; omega)
    rw [← Finset.sum_add_distrib,hsum,Finset.sum_const,smul_eq_mul,mul_comm]
  have hdef_sum: (∑ ℓ ∈ L,(k8-w ℓ))≤(k1-k0)*C1+(k2-k1)*C2+(k3-k2)*C3+(k4-k3)*C4+(k5-k4)*C5+(k6-k5)*C6+(k7-k6)*C7+(k8-k7)*C8:= by
    calc (∑ ℓ ∈ L,(k8-w ℓ)) ≤ ∑ ℓ ∈ L,((k1-k0)*(if ℓ ≤ Y1 then 1 else 0)+(k2-k1)*(if ℓ ≤ Y2 then 1 else 0)+(k3-k2)*(if ℓ ≤ Y3 then 1 else 0)+(k4-k3)*(if ℓ ≤ Y4 then 1 else 0)+(k5-k4)*(if ℓ ≤ Y5 then 1 else 0)+(k6-k5)*(if ℓ ≤ Y6 then 1 else 0)+(k7-k6)*(if ℓ ≤ Y7 then 1 else 0)+(k8-k7)*(if ℓ ≤ Y8 then 1 else 0)):= Finset.sum_le_sum (fun ℓ _=>hw_deficit ℓ)
      _ = (∑ ℓ ∈ L,(k1-k0)*(if ℓ ≤ Y1 then 1 else 0))+(∑ ℓ ∈ L,(k2-k1)*(if ℓ ≤ Y2 then 1 else 0))+(∑ ℓ ∈ L,(k3-k2)*(if ℓ ≤ Y3 then 1 else 0))+(∑ ℓ ∈ L,(k4-k3)*(if ℓ ≤ Y4 then 1 else 0))+(∑ ℓ ∈ L,(k5-k4)*(if ℓ ≤ Y5 then 1 else 0))+(∑ ℓ ∈ L,(k6-k5)*(if ℓ ≤ Y6 then 1 else 0))+(∑ ℓ ∈ L,(k7-k6)*(if ℓ ≤ Y7 then 1 else 0))+(∑ ℓ ∈ L,(k8-k7)*(if ℓ ≤ Y8 then 1 else 0)):= by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
      _ = (k1-k0)*(L.filter (fun ℓ=>ℓ ≤ Y1)).card+(k2-k1)*(L.filter (fun ℓ=>ℓ ≤ Y2)).card+(k3-k2)*(L.filter (fun ℓ=>ℓ ≤ Y3)).card+(k4-k3)*(L.filter (fun ℓ=>ℓ ≤ Y4)).card+(k5-k4)*(L.filter (fun ℓ=>ℓ ≤ Y5)).card+(k6-k5)*(L.filter (fun ℓ=>ℓ ≤ Y6)).card+(k7-k6)*(L.filter (fun ℓ=>ℓ ≤ Y7)).card+(k8-k7)*(L.filter (fun ℓ=>ℓ ≤ Y8)).card:=by rw [EBIM L Y1 (k1-k0),EBIM L Y2 (k2-k1),EBIM L Y3 (k3-k2),EBIM L Y4 (k4-k3),EBIM L Y5 (k5-k4),EBIM L Y6 (k6-k5),EBIM L Y7 (k7-k6),EBIM L Y8 (k8-k7)]
      _ ≤ (k1-k0)*C1+(k2-k1)*C2+(k3-k2)*C3+(k4-k3)*C4+(k5-k4)*C5+(k6-k5)*C6+(k7-k6)*C7+(k8-k7)*C8:= Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (k1-k0) hC1) (Nat.mul_le_mul_left (k2-k1) hC2)) (Nat.mul_le_mul_left (k3-k2) hC3)) (Nat.mul_le_mul_left (k4-k3) hC4)) (Nat.mul_le_mul_left (k5-k4) hC5)) (Nat.mul_le_mul_left (k6-k5) hC6)) (Nat.mul_le_mul_left (k7-k6) hC7)) (Nat.mul_le_mul_left (k8-k7) hC8)
  exact ⟨hweighted,by omega⟩
theorem EBSC: ∀ q N a u: ℕ,0 < q → a*u+q≤2*q*u → q*u^2 ≤ N+a*u → u ≤ Nat.sqrt (N/q)+1:= by
  intro q N a u hq h1 h2
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · omega
  obtain ⟨v,rfl⟩: ∃ v,u = v+1:= ⟨u-1,by omega⟩
  have hle: v ≤ Nat.sqrt (N/q):= by
    apply Nat.le_sqrt.mpr
    rw [Nat.le_div_iff_mul_le hq]
    nlinarith [h1,h2]
  omega
theorem EBTC: ∀ s d u: ℕ,u≤10*s^2/(2*d) → u≤(d+13)/8 → u ≤ max ((2*d+1)/29) 61 → u ≤ max ((2*d+1)/33) 71 → u ≤ max ((2*d+1)/37) 132 → u ≤ max ((2*d+1)/41) 248 → u ≤ max ((2*d+1)/45) 470 → u ≤ max ((2*d+1)/49) 893 → u ≤ max ((2*d+1)/53) 1707 → u ≤ max ((2*d+1)/57) 3273 → u ≤ max ((2*d+1)/61) 6298 → u ≤ max ((2*d+1)/65) 12149 → u ≤ min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))):= by
  intro s d u hY h8 h29 h33 h37 h41 h45 h49 h53 h57 h61 h65
  have hmul: u*(2*d)≤10*s^2:= by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · calc u*(2*0)=0:= by ring
        _ ≤ 10*s^2:= Nat.zero_le _
    · exact (Nat.le_div_iff_mul_le (by omega)).mp hY
  have hcomp: ∀ q c: ℕ,2 ≤ q → u ≤ max ((2*d+1)/q) c → u ≤ max c (Nat.sqrt (10*s^2/q)+1):= by
    intro q c hq h
    by_cases hc: u ≤ c
    · exact le_trans hc (le_max_left c (Nat.sqrt (10*s^2/q)+1))
    · have hc': c < u:=by omega
      have h1: u≤(2*d+1)/q:=by omega
      have hqu: q*u≤2*d+1:= by
        have h2:= (Nat.le_div_iff_mul_le (by omega: 0 < q)).mp h1
        nlinarith [h2]
      have hquu: u*(q*u) ≤ u*(2*d+1):= Nat.mul_le_mul_left u hqu
      have hsqrt: u ≤ Nat.sqrt (10*s^2/q)+1:= by
        apply EBSC q (10*s^2) 1 u (by omega)
        · have hqa: q ≤ q*u:=Nat.le_mul_of_pos_right q (by omega)
          have hqb: u ≤ q*u:=Nat.le_mul_of_pos_left u (by omega)
          nlinarith [hqa,hqb]
        · nlinarith [hmul,hquu]
      exact le_trans hsqrt (le_max_right c (Nat.sqrt (10*s^2/q)+1))
  have h58: u ≤ Nat.sqrt (5*s^2/8)+2:= by
    by_cases h: u≤2
    · omega
    · have h': 2 < u:=by omega
      have h8u: 8*u ≤ d+13:= by
        have h2:= (Nat.le_div_iff_mul_le (by norm_num: 0<8)).mp h8
        nlinarith [h2]
      have h8uu: (2*u)*(8*u)≤(2*u)*(d+13):= Nat.mul_le_mul_left (2*u) h8u
      have hsqrt: u ≤ Nat.sqrt (5*s^2/8)+1:= by
        apply EBSC 8 (5*s^2) 13 u (by norm_num)
        · omega
        · nlinarith [hmul,h8uu]
      omega
  exact le_min h58 (le_min (hcomp 29 61 (by norm_num) h29) (le_min (hcomp 33 71 (by norm_num) h33) (le_min (hcomp 37 132 (by norm_num) h37) (le_min (hcomp 41 248 (by norm_num) h41) (le_min (hcomp 45 470 (by norm_num) h45) (le_min (hcomp 49 893 (by norm_num) h49) (le_min (hcomp 53 1707 (by norm_num) h53) (le_min (hcomp 57 3273 (by norm_num) h57) (le_min (hcomp 61 6298 (by norm_num) h61) (hcomp 65 12149 (by norm_num) h65))))))))))
def EBCu (s: ℕ): ℕ:=min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1)))))))))))
def EBSm (a s: ℕ): ℕ:=min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (max ((2*(a*s)+1)/65) 12149))))))))))
def EBTm (s d: ℕ): ℕ:=min (min (10*s^2/(2*d)) (Nat.sqrt (10*s^2/10))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (max ((2*d+1)/65) 12149)))))))))))))
def EBCp (B w s: ℕ): ℕ:=(w-min w ((8*B+11)/(75*s)+1))*min (EBSm 5 s) (EBCu s)+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (EBSm 7 s) (EBCu s)+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (EBSm 10 s) (EBCu s)+min w ((8*B+11)/(150*s)+1)*(EBCu s)
theorem EBCapEq: ∀ B w s: ℕ,EBCp B w s=((w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (max ((2*(5*s)+1)/65) 12149))))))))))) (min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (max ((2*(7*s)+1)/65) 12149))))))))))) (min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (max ((2*(10*s)+1)/65) 12149))))))))))) (min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))+min w ((8*B+11)/(150*s)+1)*(min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))):=fun B w s=>rfl
theorem EBDl: ∀ (t: ℕ) (D: Finset ℕ) (T: ℕ),0 < t→0 < T→(∀ d ∈ D,7 ≤ d ∧ d∣6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d)→(D.filter (fun d=>¬ d ≤ T)).card≤(6*t-1)/T/3+1:= by
  intro t D T ht hT hDp
  have hqprop: ∀ d ∈ D.filter (fun d=>¬ d ≤ T),(6*t-1)/d∣6*t-1∧(6*t-1)/d ≤ (6*t-1)/T∧((6*t-1)/d % 6=1∨(6*t-1)/d % 6=5):= by
    intro d hd
    have h:=Finset.mem_filter.mp hd
    obtain ⟨hd7,hdvd,-,-⟩:=hDp d h.1
    obtain ⟨q,hq⟩:=hdvd
    have hdpos: 0 < d:=by omega
    have hqpos: 0 < q:=by
      by_contra hcon
      push_neg at hcon
      interval_cases q
      simp at hq
      omega
    have hdiv: (6*t-1)/d = q:=by
      rw [hq]
      exact Nat.mul_div_cancel_left q hdpos
    have hqle: q ≤ (6*t-1)/T:=by
      rw [Nat.le_div_iff_mul_le hT]
      have hmul: q*T ≤ q*d:=Nat.mul_le_mul_left q (by omega)
      have hqd: q*d=6*t-1:= by
        rw [mul_comm]
        exact hq.symm
      omega
    have hqdvd: q∣6*t-1:= ⟨d,by rw [hq]; ring⟩
    have hqres: q % 6=1 ∨ q % 6=5:= by
      have hmod2: q % 2=1:= by
        by_contra hcon
        have h2: 2 ∣ q:=by omega
        obtain ⟨u,hu⟩:=dvd_trans h2 hqdvd
        omega
      have hmod3: q % 3 ≠ 0:= by
        intro hcon
        have h3: 3 ∣ q:=Nat.dvd_of_mod_eq_zero hcon
        obtain ⟨u,hu⟩:=dvd_trans h3 hqdvd
        omega
      omega
    rw [hdiv]
    exact ⟨hqdvd,hqle,hqres⟩
  have hle:=Finset.card_le_card_of_injOn (fun d=>((6*t-1)/d)/3) (s:=D.filter (fun d=>¬ d ≤ T)) (t:=Finset.Icc 0 ((6*t-1)/T/3)) ?_ ?_
  · rw [Nat.card_Icc] at hle
    omega
  · intro d hd
    have hq:=hqprop d hd
    rw [Finset.mem_coe,Finset.mem_Icc]
    show 0≤((6*t-1)/d)/3∧((6*t-1)/d)/3 ≤ (6*t-1)/T/3
    exact ⟨Nat.zero_le _,Nat.div_le_div_right hq.2.1⟩
  · intro p hp q hq hpq
    have hpq2:= hqprop p hp
    have hqq2:= hqprop q hq
    change ((6*t-1)/p)/3=((6*t-1)/q)/3 at hpq
    have hquot: (6*t-1)/p=(6*t-1)/q:=by omega
    obtain ⟨qp,hqp⟩:=(hDp p (Finset.mem_filter.mp hp).1).2.1
    obtain ⟨qq,hqq⟩:=(hDp q (Finset.mem_filter.mp hq).1).2.1
    have hppos: 0 < p:=by
      have:=(hDp p (Finset.mem_filter.mp hp).1).1
      omega
    have hqpos2: 0 < q:=by
      have:=(hDp q (Finset.mem_filter.mp hq).1).1
      omega
    have hqppos: 0 < qp:=by
      by_contra hcon
      push_neg at hcon
      interval_cases qp
      simp at hqp
      omega
    have hdivp: (6*t-1)/p = qp:=by
      rw [hqp]
      exact Nat.mul_div_cancel_left qp hppos
    have hdivq: (6*t-1)/q = qq:=by
      rw [hqq]
      exact Nat.mul_div_cancel_left qq hqpos2
    rw [hdivp,hdivq] at hquot
    have heq: p*qp = q*qp:=by
      calc p*qp=6*t-1:= hqp.symm
        _ = q*qq:=hqq
        _ = q*qp:=by rw [hquot]
    exact Nat.mul_right_cancel hqppos heq
theorem EBL: ∀ x y z: ℕ,x≤z→min x y≤z:= fun x y z h=>le_trans (min_le_left x y) h
theorem EBR: ∀ x y z: ℕ,y≤z→min x y≤z:= fun x y z h=>le_trans (min_le_right x y) h
theorem EBCS: ∀ (B: ℕ) (L D: Finset ℕ) (w s: ℕ),(∀ Y: ℕ,(L.filter (fun ℓ=>ℓ ≤ Y)).card ≤ ∑ d ∈ D,min (min (Y/(2*d)) (Nat.sqrt (Y/10))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (max ((2*d+1)/65) 12149))))))))))))))→D.card≤w→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1→(D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1→(D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1→0 < s→(L.filter (fun ℓ=>ℓ≤10*s^2)).card≤EBCp B w s:= by
  intro B L D w s zq13 hwD hl5 hl7 hl10 hs
  have htc: ∀ d: ℕ,EBTm s d≤EBCu s:= by
    intro d
    show (min (min (10*s^2/(2*d)) (Nat.sqrt (10*s^2/10))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (max ((2*d+1)/65) 12149)))))))))))))) ≤ (min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))
    exact EBTC s d (min (min (10*s^2/(2*d)) (Nat.sqrt (10*s^2/10))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (max ((2*d+1)/65) 12149)))))))))))))) (EBL _ _ _ (min_le_left _ _)) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))) (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ le_rfl)))))))))))))
  have hts: ∀ a d: ℕ,d ≤ a*s→EBTm s d≤ min (EBSm a s) (EBCu s):= by
    intro a d hd
    apply le_min _ (htc d)
    show (min (min (10*s^2/(2*d)) (Nat.sqrt (10*s^2/10))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (max ((2*d+1)/65) 12149)))))))))))))) ≤ (min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (max ((2*(a*s)+1)/65) 12149)))))))))))
    exact le_min (le_trans (EBR _ _ _ (min_le_left _ _)) (Nat.div_le_div_right (by omega))) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _)))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) (le_min (le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (min_le_left _ _))))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl)) ((le_trans (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ (EBR _ _ _ le_rfl))))))))))))) (max_le_max (Nat.div_le_div_right (by omega)) le_rfl))))))))))))
  have hsm: ∀ a b: ℕ,a≤b→EBSm a s≤EBSm b s:= by
    intro a b hab
    have hmul: a*s≤b*s:= Nat.mul_le_mul_right s hab
    show (min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (max ((2*(a*s)+1)/65) 12149))))))))))) ≤ (min ((b*s+6)/7) (min (max ((2*(b*s)+1)/29) 61) (min (max ((2*(b*s)+1)/33) 71) (min (max ((2*(b*s)+1)/37) 132) (min (max ((2*(b*s)+1)/41) 248) (min (max ((2*(b*s)+1)/45) 470) (min (max ((2*(b*s)+1)/49) 893) (min (max ((2*(b*s)+1)/53) 1707) (min (max ((2*(b*s)+1)/57) 3273) (min (max ((2*(b*s)+1)/61) 6298) (max ((2*(b*s)+1)/65) 12149)))))))))))
    exact min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) (min_le_min (by omega) ((by omega)))))))))))
  have hs1: ∑ d ∈ D,EBTm s d=(∑ d ∈ D.filter (fun d=>d ≤ 5*s),EBTm s d)+(∑ d ∈ D.filter (fun d=>¬ d ≤ 5*s),EBTm s d):= (Finset.sum_filter_add_sum_filter_not D (fun d=>d ≤ 5*s) (fun d=>EBTm s d)).symm
  have hs2: ∑ d ∈ D.filter (fun d=>¬ d ≤ 5*s),EBTm s d=(∑ d ∈ (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s),EBTm s d)+(∑ d ∈ (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s),EBTm s d):= (Finset.sum_filter_add_sum_filter_not (D.filter (fun d=>¬ d ≤ 5*s)) (fun d=>d ≤ 7*s) (fun d=>EBTm s d)).symm
  have hs3: ∑ d ∈ (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s),EBTm s d=(∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s),EBTm s d)+(∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s),EBTm s d):= (Finset.sum_filter_add_sum_filter_not ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)) (fun d=>d ≤ 10*s) (fun d=>EBTm s d)).symm
  have hce: (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)=D.filter (fun d=>¬ d ≤ 7*s):= by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro d _
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by omega,h⟩
  have hde: ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)=D.filter (fun d=>¬ d ≤ 10*s):= by
    rw [hce,Finset.filter_filter]
    apply Finset.filter_congr
    intro d _
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by omega,h⟩
  have hcv: ∑ d ∈ D,min (min (10*s^2/(2*d)) (Nat.sqrt (10*s^2/10))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (max ((2*d+1)/65) 12149)))))))))))))=∑ d ∈ D,EBTm s d:= Finset.sum_congr rfl (fun d _=>rfl)
  have hA: ∑ d ∈ D.filter (fun d=>d ≤ 5*s),EBTm s d≤(D.filter (fun d=>d ≤ 5*s)).card*(min (EBSm 5 s) (EBCu s)):= by
    have h:=Finset.sum_le_card_nsmul (D.filter (fun d=>d ≤ 5*s)) (fun d=>EBTm s d) (min (EBSm 5 s) (EBCu s)) (fun d hd=>hts 5 d (Finset.mem_filter.mp hd).2)
    rwa [smul_eq_mul] at h
  have hM1: ∑ d ∈ (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s),EBTm s d≤((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s)).card*(min (EBSm 7 s) (EBCu s)):= by
    have h:=Finset.sum_le_card_nsmul ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s)) (fun d=>EBTm s d) (min (EBSm 7 s) (EBCu s)) (fun d hd=>hts 7 d (Finset.mem_filter.mp hd).2)
    rwa [smul_eq_mul] at h
  have hM2: ∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s),EBTm s d≤(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s)).card*(min (EBSm 10 s) (EBCu s)):= by
    have h:=Finset.sum_le_card_nsmul (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s)) (fun d=>EBTm s d) (min (EBSm 10 s) (EBCu s)) (fun d hd=>hts 10 d (Finset.mem_filter.mp hd).2)
    rwa [smul_eq_mul] at h
  have hC: ∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s),EBTm s d≤(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card*(EBCu s):= by
    have h:=Finset.sum_le_card_nsmul (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)) (fun d=>EBTm s d) (EBCu s) (fun d _=>htc d)
    rwa [smul_eq_mul] at h
  have hc1: (D.filter (fun d=>d ≤ 5*s)).card+(D.filter (fun d=>¬ d ≤ 5*s)).card=D.card:= Finset.card_filter_add_card_filter_not (fun d=>d ≤ 5*s)
  have hc2: ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s)).card+((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card=(D.filter (fun d=>¬ d ≤ 5*s)).card:= Finset.card_filter_add_card_filter_not (fun d=>d ≤ 7*s)
  have hc3: (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s)).card+(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card=((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card:= Finset.card_filter_add_card_filter_not (fun d=>d ≤ 10*s)
  have hcc: ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card=(D.filter (fun d=>¬ d ≤ 7*s)).card:= by rw [hce]
  have hdc2: (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card=(D.filter (fun d=>¬ d ≤ 10*s)).card:= by rw [hde]
  have hb1: (8*B+11)/(105*s)+1≤(8*B+11)/(75*s)+1:= by
    have hdiv: (8*B+11)/(105*s)≤(8*B+11)/(75*s):= by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc (8*B+11)/(105*s)*(75*s)≤(8*B+11)/(105*s)*(105*s):= Nat.mul_le_mul_left _ (by omega)
        _ ≤8*B+11:= Nat.div_mul_le_self (8*B+11) (105*s)
    omega
  have hb2: (8*B+11)/(150*s)+1≤(8*B+11)/(105*s)+1:= by
    have hdiv: (8*B+11)/(150*s)≤(8*B+11)/(105*s):= by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc (8*B+11)/(150*s)*(105*s)≤(8*B+11)/(150*s)*(150*s):= Nat.mul_le_mul_left _ (by omega)
        _ ≤8*B+11:= Nat.div_mul_le_self (8*B+11) (150*s)
    omega
  have har: ∀ dc lg1 lg2 lg3 L1 L2 L3 x y z u: ℕ,dc≤w→lg1≤dc→lg2≤lg1→lg3≤lg2→lg1≤L1→lg2≤L2→lg3≤L3→L2≤L1→L3≤L2→L1≤w→x≤y→y≤z→z≤u→(dc-lg1)*x+(lg1-lg2)*y+(lg2-lg3)*z+lg3*u≤(w-L1)*x+(L1-L2)*y+(L2-L3)*z+L3*u:= by
    intro dc lg1 lg2 lg3 L1 L2 L3 x y z u hdc hlg1dc hlg2lg1 hlg3lg2 hlg1L1 hlg2L2 hlg3L3 hL2L1 hL3L2 hL1w hxy hyz hzu
    have key: ∀ dc lg1 lg2 lg3 x y z u: ℕ,lg3≤lg2→lg2≤lg1→lg1≤dc→x≤y→y≤z→z≤u→(dc-lg1)*x+(lg1-lg2)*y+(lg2-lg3)*z+lg3*u=dc*x+lg1*(y-x)+lg2*(z-y)+lg3*(u-z):= by
      intro dc lg1 lg2 lg3 x y z u h3 h2 h1 hx hy hz
      obtain ⟨p,rfl⟩: ∃ p: ℕ,y=x+p:= ⟨y-x,by omega⟩
      obtain ⟨q,rfl⟩: ∃ q: ℕ,z=(x+p)+q:= ⟨z-(x+p),by omega⟩
      obtain ⟨r,rfl⟩: ∃ r: ℕ,u=((x+p)+q)+r:= ⟨u-((x+p)+q),by omega⟩
      obtain ⟨a,rfl⟩: ∃ a: ℕ,dc=lg1+a:= ⟨dc-lg1,by omega⟩
      obtain ⟨b,rfl⟩: ∃ b: ℕ,lg1=lg2+b:= ⟨lg1-lg2,by omega⟩
      obtain ⟨c,rfl⟩: ∃ c: ℕ,lg2=lg3+c:= ⟨lg2-lg3,by omega⟩
      have e1: lg3+c+b+a-(lg3+c+b)=a:= by omega
      have e2: lg3+c+b-(lg3+c)=b:= by omega
      have e3: lg3+c-lg3=c:= by omega
      rw [e1,e2,e3]
      simp only [Nat.add_sub_cancel_left]
      ring
    rw [key dc lg1 lg2 lg3 x y z u hlg3lg2 hlg2lg1 hlg1dc hxy hyz hzu,key w L1 L2 L3 x y z u hL3L2 hL2L1 hL1w hxy hyz hzu]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right x hdc) (Nat.mul_le_mul_right (y-x) hlg1L1)) (Nat.mul_le_mul_right (z-y) hlg2L2)) (Nat.mul_le_mul_right (u-z) hlg3L3)
  calc (L.filter (fun ℓ=>ℓ≤10*s^2)).card≤∑ d ∈ D,min (min (10*s^2/(2*d)) (Nat.sqrt (10*s^2/10))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (max ((2*d+1)/65) 12149))))))))))))):= zq13 (10*s^2)
    _ =∑ d ∈ D,EBTm s d:= hcv
    _ =(((∑ d ∈ D.filter (fun d=>d ≤ 5*s),EBTm s d)+(∑ d ∈ (D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s),EBTm s d))+(∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s),EBTm s d))+(∑ d ∈ ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s),EBTm s d):= by rw [hs1,hs2,hs3]; omega
    _ ≤(((D.filter (fun d=>d ≤ 5*s)).card*(min (EBSm 5 s) (EBCu s))+((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s)).card*(min (EBSm 7 s) (EBCu s)))+(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s)).card*(min (EBSm 10 s) (EBCu s)))+(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card*(EBCu s):= Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hM1) hM2) hC
    _ =(((D.card-(D.filter (fun d=>¬ d ≤ 5*s)).card)*(min (EBSm 5 s) (EBCu s))+((D.filter (fun d=>¬ d ≤ 5*s)).card-((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card)*(min (EBSm 7 s) (EBCu s)))+(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card-(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card)*(min (EBSm 10 s) (EBCu s)))+(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card*(EBCu s):= by have e1: (D.filter (fun d=>d ≤ 5*s)).card=D.card-(D.filter (fun d=>¬ d ≤ 5*s)).card:= (by omega); have e2: ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>d ≤ 7*s)).card=(D.filter (fun d=>¬ d ≤ 5*s)).card-((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card:= (by omega); have e3: (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>d ≤ 10*s)).card=((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card-(((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card:= (by omega); rw [e1,e2,e3]
    _ ≤EBCp B w s:= har D.card (D.filter (fun d=>¬ d ≤ 5*s)).card ((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).card (((D.filter (fun d=>¬ d ≤ 5*s)).filter (fun d=>¬ d ≤ 7*s)).filter (fun d=>¬ d ≤ 10*s)).card (min w ((8*B+11)/(75*s)+1)) (min w ((8*B+11)/(105*s)+1)) (min w ((8*B+11)/(150*s)+1)) (min (EBSm 5 s) (EBCu s)) (min (EBSm 7 s) (EBCu s)) (min (EBSm 10 s) (EBCu s)) (EBCu s) hwD (by omega) (by omega) (by omega) (le_min (by omega) hl5) (le_min (by omega) (by omega)) (le_min (by omega) (by omega)) (min_le_min le_rfl hb1) (min_le_min le_rfl hb2) (min_le_left _ _) (min_le_min (hsm 5 7 (by norm_num)) le_rfl) (min_le_min (hsm 7 10 (by norm_num)) le_rfl) (min_le_right _ _)

theorem EBTL: ∀ (B: ℕ) (L D: Finset ℕ) (w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ),(∏ ℓ ∈ L,ℓ)≤3^B→(∀ ℓ ∈ L,43 ≤ ℓ) → s1 ≤ s2 → s2 ≤ s3 → s3 ≤ s4 → s4 ≤ s5 → s5 ≤ s6 → s6 ≤ s7 → s7 ≤ s8 → k0 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → k4 ≤ k5 → k5 ≤ k6 → k6 ≤ k7 → k7 ≤ k8→3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→(∀ s: ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card≤EBCp B w s)→(∑ ℓ ∈ L,if ℓ≤10*s1^2 then k0 else if ℓ≤10*s2^2 then k1 else if ℓ≤10*s3^2 then k2 else if ℓ≤10*s4^2 then k3 else if ℓ≤10*s5^2 then k4 else if ℓ≤10*s6^2 then k5 else if ℓ≤10*s7^2 then k6 else if ℓ≤10*s8^2 then k7 else k8) ≤ m*B ∧ k8*L.card ≤ m*B+(k1-k0)*EBCp B w s1+(k2-k1)*EBCp B w s2+(k3-k2)*EBCp B w s3+(k4-k3)*EBCp B w s4+(k5-k4)*EBCp B w s5+(k6-k5)*EBCp B w s6+(k7-k6)*EBCp B w s7+(k8-k7)*EBCp B w s8:= by
  intro B L D w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 hprod h43 hs12 hs23 hs34 hs45 hs56 hs67 hs78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hcard
  set C1:= EBCp B w s1 with hC1
  set C2:= EBCp B w s2 with hC2
  set C3:= EBCp B w s3 with hC3
  set C4:= EBCp B w s4 with hC4
  set C5:= EBCp B w s5 with hC5
  set C6:= EBCp B w s6 with hC6
  set C7:= EBCp B w s7 with hC7
  set C8:= EBCp B w s8 with hC8
  exact EBRationalEight L B m (10*s1^2) (10*s2^2) (10*s3^2) (10*s4^2) (10*s5^2) (10*s6^2) (10*s7^2) (10*s8^2) k0 k1 k2 k3 k4 k5 k6 k7 k8 C1 C2 C3 C4 C5 C6 C7 C8 hprod h43 (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs12 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs23 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs34 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs45 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs56 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs67 2)) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs78 2)) hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 (hcard s1) (hcard s2) (hcard s3) (hcard s4) (hcard s5) (hcard s6) (hcard s7) (hcard s8)
theorem EBSP: ∀ (B: ℕ) (L D: Finset ℕ),(∀ Y: ℕ,(L.filter (fun ℓ=>ℓ ≤ Y)).card ≤ ∑ d ∈ D,min (min (Y/(2*d)) (Nat.sqrt (Y/10))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (max ((2*d+1)/65) 12149))))))))))))))→(∀ w: ℕ,663*((8*B+11)/5)<50*(w+2)^4∨17343*((8*B+11)/5)<10*(w+2)^5∨10600*((8*B+11)/5)^2<(w+2)^9∨1170320*((8*B+11)/5)^4<(w+2)^17∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 → D.card ≤ w)→(∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1)→(∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1)→(∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1)→(∏ ℓ ∈ L,ℓ)≤3^B→(∀ ℓ ∈ L,43 ≤ ℓ)→(∀ w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ,663*((8*B+11)/5)<50*(w+2)^4∨17343*((8*B+11)/5)<10*(w+2)^5∨10600*((8*B+11)/5)^2<(w+2)^9∨1170320*((8*B+11)/5)^4<(w+2)^17∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 → s1 ≤ s2 → s2 ≤ s3 → s3 ≤ s4 → s4 ≤ s5 → s5 ≤ s6 → s6 ≤ s7 → s7 ≤ s8 → k0 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → k4 ≤ k5 → k5 ≤ k6 → k6 ≤ k7 → k7 ≤ k8→3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→(∑ ℓ ∈ L,if ℓ≤10*s1^2 then k0 else if ℓ≤10*s2^2 then k1 else if ℓ≤10*s3^2 then k2 else if ℓ≤10*s4^2 then k3 else if ℓ≤10*s5^2 then k4 else if ℓ≤10*s6^2 then k5 else if ℓ≤10*s7^2 then k6 else if ℓ≤10*s8^2 then k7 else k8) ≤ m*B ∧ k8*L.card ≤ m*B+(k1-k0)*EBCp B w s1+(k2-k1)*EBCp B w s2+(k3-k2)*EBCp B w s3+(k4-k3)*EBCp B w s4+(k5-k4)*EBCp B w s5+(k6-k5)*EBCp B w s6+(k7-k6)*EBCp B w s7+(k8-k7)*EBCp B w s8):= by
  intro B L D zq13 zq52 hl5 hl7 hl10 hprod h43 w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 hw hs12 hs23 hs34 hs45 hs56 hs67 hs78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
  exact EBTL B L D w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 hprod h43 hs12 hs23 hs34 hs45 hs56 hs67 hs78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 (fun s=>by
      by_cases hs: 0 < s
      · exact EBCS B L D w s zq13 (zq52 w hw) (hl5 s hs) (hl7 s hs) (hl10 s hs) hs
      · have hs0: s=0:= by omega
        subst hs0
        have hempty: (L.filter (fun ℓ=>ℓ≤10*0^2)).card=0:= by
          rw [Finset.card_eq_zero]
          apply Finset.eq_empty_of_forall_notMem
          intro ℓ hℓ
          have h1:= (Finset.mem_filter.mp hℓ).1
          have h2:= (Finset.mem_filter.mp hℓ).2
          have h3:= h43 ℓ h1
          omega
        rw [hempty]
        exact Nat.zero_le _)
theorem EBSt: ∀ (t: ℕ) (L: Finset ℕ),0 < t→(∀ ℓ ∈ L,Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ∣2^(6*t-1)+1) → ∀ ℓ ∈ L,43 ≤ ℓ∧(ℓ % 24=1 ∨ ℓ % 24=11 ∨ ℓ % 24=17 ∨ ℓ % 24=19) ∧ ∃ d: ℕ,7 ≤ d ∧ d∣6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ∣2^d+1∧2*d ∣ ℓ-1∧2*d+1 ≤ ℓ:=by
  intro t L ht hmem
  have hodd: Odd (2^(6*t-1)+1):= by
    obtain ⟨k,hk⟩: ∃ k,6*t-1 = k+1:= ⟨6*t-2,by omega⟩
    rw [hk,pow_succ]
    exact ⟨2^k,by ring⟩
  have hst: ∀ ℓ ∈ L,43 ≤ ℓ∧(ℓ % 24=1 ∨ ℓ % 24=11 ∨ ℓ % 24=17 ∨ ℓ % 24=19) ∧ ∃ d: ℕ,7 ≤ d ∧ d∣6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ∣2^d+1∧2*d ∣ ℓ-1∧2*d+1 ≤ ℓ:=by
    intro ℓ hℓ
    have h:=hmem ℓ hℓ
    have hne2: ℓ ≠ 2:= by
      intro h2
      obtain ⟨q,hq⟩:=h.2.2.2
      rw [h2] at hq
      exact Nat.not_even_iff_odd.mpr hodd ⟨q,by omega⟩
    haveI: Fact ℓ.Prime:=⟨h.1⟩
    have hcast: ((2^(6*t-1)+1: ℕ): ZMod ℓ)=0:= (ZMod.natCast_eq_zero_iff _ _).mpr h.2.2.2
    push_cast at hcast
    have heq: (2: ZMod ℓ)^(6*t-1) = -1:= by
      have:=eq_neg_of_add_eq_zero_left hcast
      simpa using this
    have h6: (2: ZMod ℓ)^(6*t) = -2:= by
      rw [show 6*t=(6*t-1)+1 by omega,pow_succ,heq]
      ring
    have hsq: IsSquare (-2: ZMod ℓ):= by
      refine ⟨(2: ZMod ℓ)^(3*t),?_⟩
      rw [← pow_add,show 3*t+3*t=6*t by ring]
      exact h6.symm
    have hmod8: ℓ % 8=1 ∨ ℓ % 8=3:= (ZMod.exists_sq_eq_neg_two_iff hne2).mp hsq
    have hmod3: ℓ % 3=1 ∨ ℓ % 3=2:= by
      by_contra hcon
      push_neg at hcon
      have hdvd3: 3 ∣ ℓ:=by omega
      rcases h.1.eq_one_or_self_of_dvd 3 hdvd3 with h1 | h1
      · omega
      · exact h.2.1 h1.symm
    have hmod24: ℓ % 24=1 ∨ ℓ % 24=11 ∨ ℓ % 24=17 ∨ ℓ % 24=19:= by omega
    have hge: 43 ≤ ℓ:=by
      by_contra hlt
      push_neg at hlt
      have h2le: 2 ≤ ℓ:=h.1.two_le
      have hprime: Nat.Prime ℓ:=h.1
      have hne3: ℓ ≠ 3:= h.2.1
      have hne11: ℓ ≠ 11:= h.2.2.1
      have hsmall: ℓ=17 ∨ ℓ=19 ∨ ℓ=41:= by
        interval_cases ℓ <;> first | omega | norm_num at hprime
      rcases hsmall with rfl | rfl | rfl
      · have h4: (2: ZMod 17)^(4*(6*t-1))=1:= by
          rw [mul_comm,pow_mul,heq]
          norm_num
        have hmul: (2: ZMod 17)^(4*(6*t-1))*(2: ZMod 17)^4=1:= by
          rw [← pow_add,show 4*(6*t-1)+4=8*(3*t) by omega,pow_mul,show (2: ZMod 17)^8=1 by
              have hcast: ((256: ℕ): ZMod 17)=((1: ℕ): ZMod 17):= (ZMod.natCast_eq_natCast_iff 256 1 17).mpr rfl
              push_cast at hcast
              rw [show (2: ZMod 17)^8=256 by ring]
              exact hcast,one_pow]
        rw [h4] at hmul
        have hcast: ((16: ℕ): ZMod 17)=((1: ℕ): ZMod 17):= by
          push_cast
          linear_combination hmul
        have hmod:=(ZMod.natCast_eq_natCast_iff 16 1 17).mp hcast
        norm_num [Nat.ModEq] at hmod
      · have h3: (2: ZMod 19)^(3*(6*t-1)) = -1:= by
          rw [mul_comm,pow_mul,heq]
          norm_num
        have hmul: (2: ZMod 19)^(3*(6*t-1))*(2: ZMod 19)^3=1:= by
          rw [← pow_add,show 3*(6*t-1)+3=18*t by omega,pow_mul,show (2: ZMod 19)^18=1 by
              have hcast: ((262144: ℕ): ZMod 19)=((1: ℕ): ZMod 19):= (ZMod.natCast_eq_natCast_iff 262144 1 19).mpr rfl
              push_cast at hcast
              rw [show (2: ZMod 19)^18=262144 by ring]
              exact hcast,one_pow]
        rw [h3] at hmul
        have h19: ((19: ℕ): ZMod 19)=0:= ZMod.natCast_self 19
        push_cast at h19
        have hcast: ((11: ℕ): ZMod 19)=((1: ℕ): ZMod 19):= by
          push_cast
          linear_combination hmul+h19
        have hmod:=(ZMod.natCast_eq_natCast_iff 11 1 19).mp hcast
        norm_num [Nat.ModEq] at hmod
      · have h10: (2: ZMod 41)^(10*(6*t-1))=1:= by
          rw [mul_comm,pow_mul,heq]
          norm_num
        have hmul: (2: ZMod 41)^(10*(6*t-1))*(2: ZMod 41)^10=1:= by
          rw [← pow_add,show 10*(6*t-1)+10=20*(3*t) by omega,pow_mul,show (2: ZMod 41)^20=1 by
              have hcast: ((1048576: ℕ): ZMod 41)=((1: ℕ): ZMod 41):= (ZMod.natCast_eq_natCast_iff 1048576 1 41).mpr rfl
              push_cast at hcast
              rw [show (2: ZMod 41)^20=1048576 by ring]
              exact hcast,one_pow]
        rw [h10] at hmul
        have hcast: ((1024: ℕ): ZMod 41)=((1: ℕ): ZMod 41):= by
          push_cast
          linear_combination hmul
        have hmod:=(ZMod.natCast_eq_natCast_iff 1024 1 41).mp hcast
        norm_num [Nat.ModEq] at hmod
    have hcop: Nat.Coprime 2 ℓ:=(Nat.coprime_primes Nat.prime_two h.1).mpr (Ne.symm hne2)
    set u: (ZMod ℓ)ˣ:=ZMod.unitOfCoprime 2 hcop with hu
    have huval: (u: ZMod ℓ)=2:= ZMod.coe_unitOfCoprime 2 hcop
    have hum: u^(6*t-1) ≠ 1:= by
      intro hcon
      have hv: ((u^(6*t-1): (ZMod ℓ)ˣ): ZMod ℓ)=1:= by
        rw [hcon]
        simp
      rw [Units.val_pow_eq_pow_val,huval,heq] at hv
      have h2z: ((2: ℕ): ZMod ℓ)=0:= by
        push_cast
        linear_combination -hv
      have hdvd2: ℓ∣2:= (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2z
      have hle2: ℓ≤2:= Nat.le_of_dvd (by norm_num) hdvd2
      omega
    have hu2m: u^(2*(6*t-1))=1:= by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,huval,show 2*(6*t-1)=(6*t-1)*2 by ring,pow_mul,heq]
      simp
    have zq53: orderOf u∣2*(6*t-1):= orderOf_dvd_iff_pow_eq_one.mpr hu2m
    have zq54: ¬ orderOf u∣6*t-1:= fun hd=>hum (orderOf_dvd_iff_pow_eq_one.mp hd)
    have zq36: Even (orderOf u):= by
      by_contra hcon
      have hcop2: Nat.Coprime (orderOf u) 2:= by
        apply Nat.Coprime.symm
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        exact fun hdvd=>hcon (even_iff_two_dvd.mpr hdvd)
      exact zq54 (hcop2.dvd_of_dvd_mul_left zq53)
    obtain ⟨d,hd⟩: ∃ d: ℕ,orderOf u=2*d:=even_iff_two_dvd.mp zq36
    have hdvd_m: d∣6*t-1:= by
      apply Nat.dvd_of_mul_dvd_mul_left (show 0<2 by norm_num)
      rwa [hd] at zq53
    have hdpos: 0 < d:=by
      have hpos: 0 < orderOf u:=orderOf_pos u
      omega
    have zq55: (2: ZMod ℓ)^d ≠ 1:= by
      intro hcon
      have hud: u^d=1:= by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val,huval,hcon]
        simp
      have hdvd: orderOf u ∣ d:=orderOf_dvd_iff_pow_eq_one.mpr hud
      rw [hd] at hdvd
      have hle: 2*d ≤ d:=Nat.le_of_dvd hdpos hdvd
      omega
    have zq56: ((2: ZMod ℓ)^d)^2=1:= by
      rw [← pow_mul,show d*2=2*d by ring,← hd,← huval,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]
      simp
    have hpowd: (2: ZMod ℓ)^d = -1:= by
      have hfact: ((2: ZMod ℓ)^d-1)*((2: ZMod ℓ)^d+1)=0:= by
        linear_combination zq56
      rcases mul_eq_zero.mp hfact with hfact | hfact
      · exact absurd (eq_of_sub_eq_zero hfact) zq55
      · linear_combination hfact
    have zq57: ℓ∣2^d+1:= by
      have hcast0: ((2^d+1: ℕ): ZMod ℓ)=0:= by
        push_cast
        rw [hpowd]
        ring
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast0
    have h3not: ¬ 3 ∣ d:=by
      intro h3
      have h3m: 3∣6*t-1:= dvd_trans h3 hdvd_m
      obtain ⟨k,hk⟩:=h3m
      omega
    have hodd_d: Odd d:=by
      by_contra hcon
      have h2d: 2 ∣ d:=even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hcon)
      have h2m: 2∣6*t-1:= dvd_trans h2d hdvd_m
      obtain ⟨k,hk⟩:=h2m
      omega
    have hdge7: 7 ≤ d:=by
      by_contra hlt
      push_neg at hlt
      have hmod2: d % 2=1:= Nat.odd_iff.mp hodd_d
      have hmod3: d % 3 ≠ 0:= by
        intro hmod
        exact h3not (Nat.dvd_of_mod_eq_zero hmod)
      have hcases: d=1 ∨ d=5:= by omega
      rcases hcases with rfl | rfl
      · norm_num at zq57
        have hle: ℓ≤3:= Nat.le_of_dvd (by norm_num) zq57
        omega
      · norm_num at zq57
        have hle: ℓ≤33:= Nat.le_of_dvd (by norm_num) zq57
        omega
    have h2d_dvd: 2*d ∣ ℓ-1:= by
      have hcard: orderOf u ∣ Fintype.card (ZMod ℓ)ˣ:=orderOf_dvd_card
      rw [ZMod.card_units_eq_totient,Nat.totient_prime h.1,hd] at hcard
      exact hcard
    have hle_ell: 2*d+1 ≤ ℓ:=by
      have hle: 2*d ≤ ℓ-1:= Nat.le_of_dvd (by omega) h2d_dvd
      omega
    exact ⟨hge,hmod24,d,hdge7,hdvd_m,h3not,hodd_d,zq57,h2d_dvd,hle_ell⟩
  exact hst
theorem EBFS: ∀ m: ℕ,m^(2*m)≤8^m*m.factorial^2:= by
  intro m
  induction m with
  | zero=>simp
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      have hkey: (m+1)^(2*m)≤8*m^(2*m):= by
        have hmR: (0: ℝ) < m:=by exact_mod_cast hm
        have h1: (1: ℝ)+1/m ≤ Real.exp (1/m):= by
          have hlog: Real.log (1+1/m)≤1/m:=by
            have h:=Real.log_le_sub_one_of_pos (show (0: ℝ)<1+1/m by positivity)
            linarith [h]
          have hexp: Real.exp (Real.log (1+1/m)) ≤ Real.exp (1/m):= Real.exp_le_exp.mpr hlog
          rwa [Real.exp_log (by positivity)] at hexp
        have h2: ((1: ℝ)+1/m)^(2*m)≤8:= by
          calc ((1: ℝ)+1/m)^(2*m)≤(Real.exp (1/m))^(2*m):= pow_le_pow_left₀ (by positivity) h1 _
            _ = Real.exp 2:= by
                have hexp2: ((2*m: ℕ): ℝ)*(1/m)=2:= by
                  push_cast
                  rw [mul_one_div,div_eq_iff (ne_of_gt hmR)]
                rw [← Real.exp_nat_mul,hexp2]
            _ ≤ 8:= by
                have he:=Real.exp_one_lt_d9
                have hpos: (0: ℝ) < Real.exp 1:= Real.exp_pos 1
                have h22: Real.exp 2 = Real.exp 1*Real.exp 1:= by
                  rw [← Real.exp_add]
                  norm_num
                have hsq: Real.exp 1^2<(2.7182818286: ℝ)^2 :=
                  pow_lt_pow_left₀ he hpos.le (by norm_num)
                nlinarith [h22,hsq]
        have h3: (((m+1)^(2*m): ℕ): ℝ)≤((8*m^(2*m): ℕ): ℝ):= by
          push_cast
          have hfrac: ((m: ℝ)+1)^(2*m)=((1: ℝ)+1/m)^(2*m)*(m: ℝ)^(2*m):= by
            rw [← mul_pow]
            congr 1
            calc (m: ℝ)+1 = m+(1/m)*m:=by
                  rw [one_div,inv_mul_cancel₀ (ne_of_gt hmR)]
              _ = (1+1/m)*m:=by ring
          rw [hfrac]
          calc ((1: ℝ)+1/m)^(2*m)*(m: ℝ)^(2*m)≤8*(m: ℝ)^(2*m) :=
                mul_le_mul_of_nonneg_right h2 (pow_nonneg hmR.le _)
            _ = 8*(m: ℝ)^(2*m):= rfl
        exact_mod_cast h3
      calc (m+1)^(2*(m+1))=(m+1)^(2*m)*(m+1)^2:= by
            rw [show 2*(m+1)=2*m+2 by ring,pow_add]
        _ ≤ (8*m^(2*m))*(m+1)^2:= Nat.mul_le_mul_right _ hkey
        _ ≤ (8*(8^m*m.factorial^2))*(m+1)^2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 ih)
        _ = 8^(m+1)*(m+1).factorial^2:= by
            rw [Nat.factorial_succ,pow_succ']
            ring
theorem EBR12: ∀ d ℓ t: ℕ,Odd d → ¬ 3 ∣ d → Nat.Prime ℓ → ℓ ≠ 3 → ℓ∣2^d+1 → ℓ=2*d*t+1→(d % 12=1∧(t % 12=0 ∨ t % 12=5 ∨ t % 12=8 ∨ t % 12=9))∨(d % 12=5∧(t % 12=0 ∨ t % 12=1 ∨ t % 12=4 ∨ t % 12=9))∨(d % 12=7∧(t % 12=0 ∨ t % 12=3 ∨ t % 12=8 ∨ t % 12=11))∨(d % 12=11∧(t % 12=0 ∨ t % 12=3 ∨ t % 12=4 ∨ t % 12=7)):= by
  intro d ℓ t hdodd hd3 hprime hne3 hdvd hℓeq
  have hdmod2: d % 2=1:= Nat.odd_iff.mp hdodd
  have hdmod3: d % 3 ≠ 0:= by
    intro hcon
    exact hd3 (Nat.dvd_of_mod_eq_zero hcon)
  have hd12: d % 12=1 ∨ d % 12=5 ∨ d % 12=7 ∨ d % 12=11:= by omega
  have hℓ1: 1 < ℓ:=hprime.one_lt
  have hne2: ℓ ≠ 2:= by
    intro h2
    rw [h2] at hℓeq
    have he: 2*d*t=1:= by omega
    obtain ⟨k,hk⟩: Even (2*d*t):= ⟨d*t,by ring⟩
    omega
  haveI: Fact ℓ.Prime:=⟨hprime⟩
  have hcast: ((2^d+1: ℕ): ZMod ℓ)=0:= (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have heq: (2: ZMod ℓ)^d = -1:= by
    have htmp:=eq_neg_of_add_eq_zero_left hcast
    simpa using htmp
  obtain ⟨k,hk⟩:=hdodd
  have hsq: IsSquare (-2: ZMod ℓ):= by
    refine ⟨(2: ZMod ℓ)^(k+1),?_⟩
    rw [← pow_add,show k+1+(k+1) = d+1 by omega,pow_succ,heq]
    ring
  have hmod8: ℓ % 8=1 ∨ ℓ % 8=3:= (ZMod.exists_sq_eq_neg_two_iff hne2).mp hsq
  have hmod3: ℓ % 3 ≠ 0:= by
    intro hcon
    have hdvd3: 3 ∣ ℓ:=Nat.dvd_of_mod_eq_zero hcon
    rcases hprime.eq_one_or_self_of_dvd 3 hdvd3 with h1 | h1
    · omega
    · exact hne3 h1.symm
  have hmod24: ℓ % 24=1 ∨ ℓ % 24=11 ∨ ℓ % 24=17 ∨ ℓ % 24=19:= by omega
  set r: ℕ:=d % 12 with hr
  set u: ℕ:=t % 12 with hu
  obtain ⟨a,ha⟩: ∃ a: ℕ,d=12*a+r:=⟨d/12,by omega⟩
  obtain ⟨b,hb⟩: ∃ b: ℕ,t=12*b+u:=⟨t/12,by omega⟩
  have hℓmod: ℓ % 24=(2*r*u+1) % 24:= by
    have hexp: ℓ=(2*r*u+1)+24*(12*a*b+a*u+r*b):= by
      rw [hℓeq,ha,hb]
      ring
    rw [hexp,Nat.add_mul_mod_self_left]
  have hucases: u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11:= by omega
  have hr12: r=1 ∨ r=5 ∨ r=7 ∨ r=11:= by omega
  rcases hr12 with h | h | h | h <;> rcases hucases with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h,h2] at hℓmod <;> omega
theorem EBPS: ∀ (f: ℕ → ℕ),Monotone f→∀ m: ℕ,∀ U: Finset ℕ,U.card=m→(∀ u ∈ U,1 ≤ u)→∏ i ∈ Finset.range m,f (i+1)≤∏ u ∈ U,f u:= by
  intro f hf m
  induction m with
  | zero =>
      intro U hcard hpos
      have hU: U=∅:= Finset.card_eq_zero.mp hcard
      simp [hU]
  | succ m ih =>
      intro U hcard hpos
      have hne: U.Nonempty:= Finset.card_pos.mp (by omega)
      set M:= U.max' hne with hM
      have hMmem: M ∈ U:= Finset.max'_mem U hne
      have hM1: 1 ≤ M:= hpos M hMmem
      have hMge: m+1 ≤ M:= by
        have hsub: U ⊆ Finset.Icc 1 M:= fun u hu=>Finset.mem_Icc.mpr ⟨hpos u hu,Finset.le_max' U u hu⟩
        have hle:= Finset.card_le_card hsub
        rw [hcard,Nat.card_Icc] at hle
        omega
      have hcard': (U.erase M).card=m:= by
        rw [Finset.card_erase_of_mem hMmem,hcard]
        omega
      have hprodU: ∏ u ∈ U,f u=(∏ u ∈ U.erase M,f u)*f M:= (Finset.prod_erase_mul U f hMmem).symm
      have hprodI: ∏ i ∈ Finset.range (m+1),f (i+1)=(∏ i ∈ Finset.range m,f (i+1))*f (m+1):= by
        rw [Finset.prod_range_succ]
      rw [hprodI,hprodU]
      exact Nat.mul_le_mul (ih (U.erase M) hcard' (fun u hu=>hpos u (Finset.mem_of_mem_erase hu))) (hf hMge)
theorem EBPN: ∀ m: ℕ,23^m*m.factorial≤9*4^m*∏ i ∈ Finset.range m,(6*i+2):= by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
      by_cases hm: m<15
      · interval_cases m <;> norm_num [Finset.prod_range_succ]
      · have hfactor: 23*(m+1)≤4*(6*m+2):= by omega
        calc 23^(m+1)*(m+1).factorial=(23^m*m.factorial)*(23*(m+1)):= by
              rw [pow_succ,Nat.factorial_succ]
              ring
          _ ≤ (9*4^m*∏ i ∈ Finset.range m,(6*i+2))*(4*(6*m+2)):= Nat.mul_le_mul ih hfactor
          _ = 9*4^(m+1)*∏ i ∈ Finset.range (m+1),(6*i+2):= by
              rw [Finset.prod_range_succ,pow_succ]
              ring
theorem EBPAR: ∀ (S: Finset ℕ) (d: ℕ),0 < d → Odd d → ¬ 3 ∣ d→(∀ ℓ ∈ S,Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ∣2^d+1∧2*d ∣ ℓ-1)→(529*d^2*S.card^2)^S.card≤81*128^S.card*(∏ ℓ ∈ S,ℓ)^2:= by
  intro S d hdpos hdodd hd3 hS
  have hdmod2: d % 2=1:= Nat.odd_iff.mp hdodd
  have hdmod3: d % 3 ≠ 0:= by
    intro hcon
    exact hd3 (Nat.dvd_of_mod_eq_zero hcon)
  have hd12: d % 12=1 ∨ d % 12=5 ∨ d % 12=7 ∨ d % 12=11:= by omega
  set c: ℕ:=if d % 12=5 ∨ d % 12=11 then 2 else 0 with hc
  have hc2: c≤2:= by
    rw [hc]
    split <;> omega
  have hcval: (d % 12=1 ∧ c=0)∨(d % 12=5 ∧ c=2)∨(d % 12=7 ∧ c=0)∨(d % 12=11 ∧ c=2):= by
    rcases hd12 with hd | hd | hd | hd <;> rw [hc] <;> simp [hd]
  have ht12: ∀ ℓ ∈ S,(d % 12=1∧(((ℓ-1)/(2*d)) % 12=0∨((ℓ-1)/(2*d)) % 12=5∨((ℓ-1)/(2*d)) % 12=8∨((ℓ-1)/(2*d)) % 12=9))∨(d % 12=5∧(((ℓ-1)/(2*d)) % 12=0∨((ℓ-1)/(2*d)) % 12=1∨((ℓ-1)/(2*d)) % 12=4∨((ℓ-1)/(2*d)) % 12=9))∨(d % 12=7∧(((ℓ-1)/(2*d)) % 12=0∨((ℓ-1)/(2*d)) % 12=3∨((ℓ-1)/(2*d)) % 12=8∨((ℓ-1)/(2*d)) % 12=11))∨(d % 12=11∧(((ℓ-1)/(2*d)) % 12=0∨((ℓ-1)/(2*d)) % 12=3∨((ℓ-1)/(2*d)) % 12=4∨((ℓ-1)/(2*d)) % 12=7)):= by
    intro ℓ hℓ
    obtain ⟨hprime,hne3,hdvd,h2d⟩:=hS ℓ hℓ
    obtain ⟨t,ht⟩:=h2d
    have hℓ1: 1 < ℓ:=hprime.one_lt
    have hdiv: (ℓ-1)/(2*d) = t:=by
      rw [ht]
      exact Nat.mul_div_cancel_left t (by omega)
    have hℓeq: ℓ=2*d*t+1:= by
      have he: 2*d*t=(2*d)*t:=by ring
      omega
    rw [hdiv]
    exact EBR12 d ℓ t hdodd hd3 hprime hne3 hdvd hℓeq
  have hℓeq_of: ∀ ℓ ∈ S,ℓ=2*d*((ℓ-1)/(2*d))+1∧0<(ℓ-1)/(2*d):= by
    intro ℓ hℓ
    obtain ⟨hprime,-,-,h2d⟩:=hS ℓ hℓ
    obtain ⟨t,ht⟩:=h2d
    have hℓ1: 1 < ℓ:=hprime.one_lt
    have hdiv: (ℓ-1)/(2*d) = t:=by
      rw [ht]
      exact Nat.mul_div_cancel_left t (by omega)
    have htpos: 0 < t:=by
      by_contra hcon
      push_neg at hcon
      interval_cases t
      simp at ht
      omega
    refine ⟨?_,by rw [hdiv]; exact htpos⟩
    rw [hdiv]
    have he: 2*d*t=(2*d)*t:=by ring
    omega
  set φ: ℕ → ℕ:=fun ℓ=>((ℓ-1)/(2*d)+c)/3 with hφ
  have hinj: Set.InjOn φ S:=by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    have hta:=ht12 a ha
    have htb:=ht12 b hb
    have hea:=(hℓeq_of a ha).1
    have heb:=(hℓeq_of b hb).1
    have hpa:=(hℓeq_of a ha).2
    have hpb:=(hℓeq_of b hb).2
    change ((a-1)/(2*d)+c)/3=((b-1)/(2*d)+c)/3 at hab
    have hteq: (a-1)/(2*d)=(b-1)/(2*d):= by
      omega
    rw [hteq] at hea
    exact hea.trans heb.symm
  set U: Finset ℕ:=S.image φ with hU
  have hcardU: U.card = S.card:=Finset.card_image_of_injOn hinj
  have hupos: ∀ u ∈ U,1 ≤ u:=by
    intro u hu
    rw [hU,Finset.mem_image] at hu
    obtain ⟨ℓ,hℓ,rfl⟩:=hu
    have ht:=ht12 ℓ hℓ
    have hp:=(hℓeq_of ℓ hℓ).2
    show 1≤((ℓ-1)/(2*d)+c)/3
    omega
  have hprod6: 23^S.card*S.card.factorial≤9*4^S.card*∏ u ∈ U,(6*u-4):= by
    have hsort:= EBPS (fun u=>6*u-4) (by intro a b hab; show 6*a-4≤6*b-4; omega) S.card U hcardU hupos
    have hnum:= EBPN S.card
    have hIcc: ∏ i ∈ Finset.range S.card,(6*(i+1)-4)=∏ i ∈ Finset.range S.card,(6*i+2):= by
      apply Finset.prod_congr rfl
      intro i _
      show 6*(i+1)-4=6*i+2
      omega
    calc 23^S.card*S.card.factorial≤9*4^S.card*∏ i ∈ Finset.range S.card,(6*i+2):= hnum
      _ = 9*4^S.card*∏ i ∈ Finset.range S.card,(6*(i+1)-4):= by rw [hIcc]
      _ ≤ 9*4^S.card*∏ u ∈ U,(6*u-4):= Nat.mul_le_mul_left _ hsort
  have hℓbound: ∀ ℓ ∈ S,d*(6*φ ℓ-4) ≤ ℓ:=by
    intro ℓ hℓ
    have hea:=(hℓeq_of ℓ hℓ).1
    have hp:=(hℓeq_of ℓ hℓ).2
    have hu1: 1 ≤ φ ℓ:=hupos (φ ℓ) (Finset.mem_image.mpr ⟨ℓ,hℓ,rfl⟩)
    have htle: 6*φ ℓ-4≤2*((ℓ-1)/(2*d)):= by
      show 6*(((ℓ-1)/(2*d)+c)/3)-4≤2*((ℓ-1)/(2*d))
      omega
    calc d*(6*φ ℓ-4) ≤ d*(2*((ℓ-1)/(2*d))):= Nat.mul_le_mul_left d htle
      _ = 2*d*((ℓ-1)/(2*d)):= by ring
      _ ≤ ℓ:=by omega
  have hinj': ∀ x ∈ S,∀ y ∈ S,φ x = φ y → x = y:=fun x hx y hy h=>hinj hx hy h
  have hprodimage: ∏ ℓ ∈ S,(6*φ ℓ-4) = ∏ u ∈ U,(6*u-4):= by
    rw [hU]
    exact (Finset.prod_image (f:=fun u: ℕ=>6*u-4) hinj').symm
  have hprodS: d^S.card*∏ u ∈ U,(6*u-4) ≤ ∏ ℓ ∈ S,ℓ:=by
    calc d^S.card*∏ u ∈ U,(6*u-4) = ∏ ℓ ∈ S,(d*(6*φ ℓ-4)):= by
          rw [← hprodimage,Finset.prod_mul_distrib,Finset.prod_const]
      _ ≤ ∏ ℓ ∈ S,ℓ:=Finset.prod_le_prod hℓbound
  have hkey: (23*d)^S.card*S.card.factorial≤9*4^S.card*∏ ℓ ∈ S,ℓ:= by
    calc (23*d)^S.card*S.card.factorial=d^S.card*(23^S.card*S.card.factorial):= by
          rw [mul_pow]
          ring
      _ ≤ d^S.card*(9*4^S.card*∏ u ∈ U,(6*u-4)):= Nat.mul_le_mul_left _ hprod6
      _ = 9*4^S.card*(d^S.card*∏ u ∈ U,(6*u-4)):= by ring
      _ ≤ 9*4^S.card*∏ ℓ ∈ S,ℓ:= Nat.mul_le_mul_left _ hprodS
  have hstirling: S.card^(2*S.card)≤8^S.card*S.card.factorial^2:= EBFS S.card
  have hsq: ((23*d)^S.card*S.card.factorial)^2≤(9*4^S.card*∏ ℓ ∈ S,ℓ)^2:=
    Nat.pow_le_pow_left hkey 2
  calc (529*d^2*S.card^2)^S.card=(23*d)^(2*S.card)*S.card^(2*S.card):= by
        have e1: ((23*d)^2)^S.card=(23*d)^(2*S.card):= by rw [pow_mul]
        have e2: (S.card^2)^S.card=S.card^(2*S.card):= by rw [pow_mul]
        rw [show 529*d^2*S.card^2=(23*d)^2*S.card^2 by ring,mul_pow,e1,e2]
    _ ≤ (23*d)^(2*S.card)*(8^S.card*S.card.factorial^2):= Nat.mul_le_mul_left _ hstirling
    _ = 8^S.card*((23*d)^S.card*S.card.factorial)^2:= by
        have e3: (23*d)^(2*S.card)=((23*d)^S.card)^2:= by rw [pow_mul']
        rw [e3,mul_pow]
        ring
    _ ≤ 8^S.card*(9*4^S.card*∏ ℓ ∈ S,ℓ)^2:= Nat.mul_le_mul_left _ hsq
    _ = 81*128^S.card*(∏ ℓ ∈ S,ℓ)^2:= by
        have e4: (4^S.card)^2=16^S.card:= by
          rw [← pow_mul,mul_comm S.card 2,pow_mul]
          norm_num
        have e5: (8: ℕ)^S.card*16^S.card=128^S.card:= by
          rw [← mul_pow]
          norm_num
        calc 8^S.card*(9*4^S.card*∏ ℓ ∈ S,ℓ)^2
            =81*(8^S.card*16^S.card)*(∏ ℓ ∈ S,ℓ)^2:= by
              rw [show (9*4^S.card*∏ ℓ ∈ S,ℓ)^2=81*(4^S.card)^2*(∏ ℓ ∈ S,ℓ)^2 by ring,e4]
              ring
          _ = 81*128^S.card*(∏ ℓ ∈ S,ℓ)^2:= by rw [e5]
theorem EBPCR: ∀ q m d: ℕ,6*q≤2*d+1→64*q^2*2^q<529*d^2*(d+1)^2→(529*d^2*m^2)^m≤81*2^(2*d+7*m+2) → q*m≤2*d+1:= by
  intro q m d hqd hthresh hpow
  by_contra hcon
  push_neg at hcon
  have hm7: 7 ≤ m:= by
    by_contra hc
    push_neg at hc
    have h1: q*m≤q*6:= Nat.mul_le_mul_left q (by omega)
    omega
  have hqpos: 0 < q:= by
    by_contra hc
    push_neg at hc
    interval_cases q
    simp at hcon
  have hbase: 2^(q+8)≤529*d^2*m^2:= by
    have h1: 4*(d+1)^2≤q^2*m^2:= by
      have h:= Nat.pow_le_pow_left (show 2*(d+1)≤q*m by omega) 2
      nlinarith [h]
    have hmul: 529*d^2*(4*(d+1)^2)≤529*d^2*(q^2*m^2):= Nat.mul_le_mul_left _ h1
    have hlt: q^2*(2^(q+8))<q^2*(529*d^2*m^2):= by
      have e: (2: ℕ)^(q+8)=256*2^q:= by
        rw [pow_add]
        norm_num
        ring
      rw [e]
      nlinarith [hthresh,hmul]
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  have hpow2: (2^(q+8))^m≤81*2^(2*d+7*m+2):=
    le_trans (Nat.pow_le_pow_left hbase m) hpow
  have e1: (2^(q+8))^m=2^((q+8)*m):= by rw [← pow_mul]
  rw [e1] at hpow2
  have hexp: 2*d+2+8*m≤(q+8)*m:= by
    have he: (q+8)*m=q*m+8*m:= by ring
    omega
  have hle: 2^(2*d+2+8*m)≤81*2^(2*d+7*m+2):=
    le_trans (Nat.pow_le_pow_right (by norm_num) hexp) hpow2
  have e2: (2: ℕ)^(2*d+2+8*m)=2^m*2^(2*d+7*m+2):= by
    rw [show 2*d+2+8*m=m+(2*d+7*m+2) by ring,pow_add]
  rw [e2] at hle
  have hle81: 2^m≤81:= Nat.le_of_mul_le_mul_right hle (by positivity)
  have h128: 128≤2^m:= by
    calc (128: ℕ)=2^7:= by norm_num
      _ ≤ 2^m:= Nat.pow_le_pow_right (by norm_num) hm7
  omega
theorem EBGp: ∀ (t: ℕ) (L: Finset ℕ),(∀ ℓ ∈ L,Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ∣2^(6*t-1)+1)→(∀ ℓ ∈ L,43 ≤ ℓ∧(ℓ % 24=1 ∨ ℓ % 24=11 ∨ ℓ % 24=17 ∨ ℓ % 24=19) ∧ ∃ d: ℕ,7 ≤ d ∧ d∣6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ∣2^d+1∧2*d ∣ ℓ-1∧2*d+1 ≤ ℓ) → ∀ d: ℕ,∀ S: Finset ℕ,0 < d → Odd d → ¬ 3 ∣ d → S ⊆ L→(∀ ℓ ∈ S,ℓ∣2^d+1∧2*d ∣ ℓ-1)→(∏ ℓ ∈ S,ℓ)∣2^d+1∧43^S.card≤2^d+1∧(2*d+1)^S.card≤2^d+1∧(d≤10 → S.card≤1)∧(d≤16 → S.card≤2)∧(d≤21 → S.card≤3)∧(d≤27 → S.card≤4)∧(∀ Y: ℕ,(∀ ℓ ∈ S,ℓ ≤ Y) → S.card ≤ Y/(2*d))∧(529*d^2*S.card^2)^S.card≤81*2^(2*d+7*S.card+2):= by
  intro t L hmem hst
  have zq17: ∀ s: Finset ℕ,∀ c: ℕ,(∀ ℓ ∈ s,c ≤ ℓ) → c^s.card ≤ ∏ ℓ ∈ s,ℓ:=by
    intro s
    induction s using Finset.induction with
    | empty=>intro c _; simp
    | insert a s ha ih =>
        intro c hc
        rw [Finset.card_insert_of_notMem ha,pow_succ',Finset.prod_insert ha]
        exact Nat.mul_le_mul (hc a (Finset.mem_insert_self a s)) (ih c (fun ℓ hℓ=>hc ℓ (Finset.mem_insert_of_mem hℓ)))
  have hgroup: ∀ d: ℕ,∀ S: Finset ℕ,0 < d → Odd d → ¬ 3 ∣ d → S ⊆ L→(∀ ℓ ∈ S,ℓ∣2^d+1∧2*d ∣ ℓ-1)→(∏ ℓ ∈ S,ℓ)∣2^d+1∧43^S.card≤2^d+1∧(2*d+1)^S.card≤2^d+1∧(d≤10 → S.card≤1)∧(d≤16 → S.card≤2)∧(d≤21 → S.card≤3)∧(d≤27 → S.card≤4)∧(∀ Y: ℕ,(∀ ℓ ∈ S,ℓ ≤ Y) → S.card ≤ Y/(2*d))∧(529*d^2*S.card^2)^S.card≤81*2^(2*d+7*S.card+2):= by
    intro d S hdpos hdodd hd3 hSL hS
    have zq37: (∏ ℓ ∈ S,ℓ)∣2^d+1:= Finset.prod_primes_dvd (2^d+1) (fun ℓ hℓ=>(hmem ℓ (hSL hℓ)).1.prime) (fun ℓ hℓ=>(hS ℓ hℓ).1)
    have zq58: (∏ ℓ ∈ S,ℓ)≤2^d+1:= Nat.le_of_dvd (by positivity) zq37
    have h43S: 43^S.card≤2^d+1:= le_trans (zq17 S 43 (fun ℓ hℓ=>(hst ℓ (hSL hℓ)).1)) zq58
    have h2dS: (2*d+1)^S.card≤2^d+1:= by
      apply le_trans _ zq58
      apply zq17
      intro ℓ hℓ
      have hge: 43 ≤ ℓ:=(hst ℓ (hSL hℓ)).1
      have hle: 2*d ≤ ℓ-1:= Nat.le_of_dvd (by omega) (hS ℓ hℓ).2
      omega
    have hcap: ∀ c e: ℕ,d ≤ e→2^e+1<43^(c+1) → S.card ≤ c:=by
      intro c e hde hlt
      by_contra hcon
      push_neg at hcon
      have h1: 43^(c+1)≤43^S.card:=Nat.pow_le_pow_right (by norm_num) hcon
      have h2: 2^d+1≤2^e+1:= by
        have:=Nat.pow_le_pow_right (show 0<2 by norm_num) hde
        omega
      omega
    refine ⟨zq37,h43S,h2dS,fun hd=>hcap 1 10 hd (by norm_num),fun hd=>hcap 2 16 hd (by norm_num),fun hd=>hcap 3 21 hd (by norm_num),fun hd=>hcap 4 27 hd (by norm_num),?_,?_⟩
    · intro Y hY
      have hle:=Finset.card_le_card_of_injOn (fun ℓ=>(ℓ-1)/(2*d)-1) (s:=S) (t:=Finset.range (Y/(2*d))) ?_ ?_
      · rwa [Finset.card_range] at hle
      · intro ℓ hℓ
        have hge: 43 ≤ ℓ:=(hst ℓ (hSL hℓ)).1
        obtain ⟨k,hk⟩:=(hS ℓ hℓ).2
        have hkpos: 0 < k:=by
          by_contra hcon
          push_neg at hcon
          interval_cases k
          simp at hk
          omega
        have hdiv: (ℓ-1)/(2*d) = k:=by
          rw [hk]
          exact Nat.mul_div_cancel_left k (by omega)
        have hkY: k ≤ Y/(2*d):= by
          rw [Nat.le_div_iff_mul_le (by omega: 0<2*d)]
          have hleY: ℓ ≤ Y:=hY ℓ hℓ
          have: k*(2*d) = ℓ-1:= by rw [hk]; ring
          omega
        rw [Finset.mem_coe,Finset.mem_range]
        show (ℓ-1)/(2*d)-1 < Y/(2*d)
        rw [hdiv]
        omega
      · intro a ha b hb hab
        have hage: 43 ≤ a:=(hst a (hSL ha)).1
        have hbge: 43 ≤ b:=(hst b (hSL hb)).1
        obtain ⟨ka,hka⟩:=(hS a ha).2
        obtain ⟨kb,hkb⟩:=(hS b hb).2
        have hapos: 0 < ka:=by
          by_contra hcon
          push_neg at hcon
          interval_cases ka
          simp at hka
          omega
        have hbpos: 0 < kb:=by
          by_contra hcon
          push_neg at hcon
          interval_cases kb
          simp at hkb
          omega
        have hdiva: (a-1)/(2*d) = ka:=by
          rw [hka]
          exact Nat.mul_div_cancel_left ka (by omega)
        have hdivb: (b-1)/(2*d) = kb:=by
          rw [hkb]
          exact Nat.mul_div_cancel_left kb (by omega)
        change (a-1)/(2*d)-1=(b-1)/(2*d)-1 at hab
        rw [hdiva,hdivb] at hab
        have hkk: ka = kb:=by omega
        rw [hkk] at hka
        omega
    · calc (529*d^2*S.card^2)^S.card≤81*128^S.card*(∏ ℓ ∈ S,ℓ)^2 :=
            EBPAR S d hdpos hdodd hd3 (fun ℓ hℓ=>⟨(hmem ℓ (hSL hℓ)).1,(hmem ℓ (hSL hℓ)).2.1,(hS ℓ hℓ).1,(hS ℓ hℓ).2⟩)
        _ ≤ 81*128^S.card*(2^d+1)^2:= Nat.mul_le_mul_left _ (Nat.pow_le_pow_left zq58 2)
        _ ≤ 81*128^S.card*(2^(d+1))^2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have h1: 1≤2^d:=Nat.one_le_pow d 2 (by norm_num); rw [pow_succ]; omega) 2)
        _ = 81*2^(2*d+7*S.card+2):= by
            have e1: (128: ℕ)^S.card=2^(7*S.card):= by
              rw [show (128: ℕ)=2^7 by norm_num,← pow_mul]
            have e2: ((2: ℕ)^(d+1))^2=2^(2*d+2):= by
              rw [← pow_mul]
              congr 1
              ring
            rw [e1,e2,show 81*2^(7*S.card)*2^(2*d+2)=81*(2^(7*S.card)*2^(2*d+2)) by ring,← pow_add,show 7*S.card+(2*d+2)=2*d+7*S.card+2 by ring]
  exact hgroup
theorem EBCt: ∀ (D: Finset ℕ),(∀ d ∈ D,7 ≤ d)→(∀ d ∈ D,d % 6=1 ∨ d % 6=5)→(∀ a b: ℕ,(D.filter (fun d=>a < d ∧ d ≤ b)).card≤(b-a)/3+1)∧(∀ u: ℕ,(D.filter (fun d=>d ≤ u)).card ≤ u/3-1):= by
  intro D hD7 zq27
  have zq2: ∀ a b: ℕ,(D.filter (fun d=>a < d ∧ d ≤ b)).card≤(b-a)/3+1:= by
    intro a b
    have hle:=Finset.card_le_card_of_injOn (fun d=>d/3) (s:=D.filter (fun d=>a < d ∧ d ≤ b)) (t:=Finset.Icc ((a+1)/3) ((b-1)/3)) ?_ ?_
    · rw [Nat.card_Icc] at hle
      have zq59: (b-1)/3+1-(a+1)/3≤(b-a)/3+1:= by
        omega
      omega
    · intro d hd
      have h:=Finset.mem_filter.mp hd
      have hd7:= hD7 d h.1
      have hdres:=zq27 d h.1
      rw [Finset.mem_coe,Finset.mem_Icc]
      show (a+1)/3 ≤ d/3 ∧ d/3≤(b-1)/3
      exact ⟨Nat.div_le_div_right (by omega),by omega⟩
    · intro p hp q hq hpq
      have hp2:= zq27 p (Finset.mem_filter.mp hp).1
      have hq2:= zq27 q (Finset.mem_filter.mp hq).1
      change p/3 = q/3 at hpq
      omega
  have zq1: ∀ u: ℕ,(D.filter (fun d=>d ≤ u)).card ≤ u/3-1:= by
    intro u
    have hle:=Finset.card_le_card_of_injOn (fun d=>d/3) (s:=D.filter (fun d=>d ≤ u)) (t:=Finset.Icc 2 (u/3)) ?_ ?_
    · rw [Nat.card_Icc] at hle
      omega
    · intro d hd
      have h:=Finset.mem_filter.mp hd
      have hd7:= hD7 d h.1
      rw [Finset.mem_coe,Finset.mem_Icc]
      show 2 ≤ d/3 ∧ d/3 ≤ u/3
      exact ⟨by omega,Nat.div_le_div_right h.2⟩
    · intro p hp q hq hpq
      have hp2:= zq27 p (Finset.mem_filter.mp hp).1
      have hq2:= zq27 q (Finset.mem_filter.mp hq).1
      change p/3 = q/3 at hpq
      omega
  exact ⟨zq2,zq1⟩
theorem EBFb: ∀ (L D: Finset ℕ) (f: ℕ → ℕ),(∀ d: ℕ,∀ S: Finset ℕ,0 < d → Odd d → ¬ 3 ∣ d → S ⊆ L→(∀ ℓ ∈ S,ℓ∣2^d+1∧2*d ∣ ℓ-1)→(∏ ℓ ∈ S,ℓ)∣2^d+1∧43^S.card≤2^d+1∧(2*d+1)^S.card≤2^d+1∧(d≤10 → S.card≤1)∧(d≤16 → S.card≤2)∧(d≤21 → S.card≤3)∧(d≤27 → S.card≤4)∧(∀ Y: ℕ,(∀ ℓ ∈ S,ℓ ≤ Y) → S.card ≤ Y/(2*d))∧(529*d^2*S.card^2)^S.card≤81*2^(2*d+7*S.card+2))→(∀ ℓ ∈ L,f ℓ ∈ D ∧ ℓ∣2^(f ℓ)+1∧2*f ℓ ∣ ℓ-1)→(∀ d ∈ D,7 ≤ d)→(∀ d ∈ D,d % 6=1 ∨ d % 6=5) → ∀ Y: ℕ,∀ d ∈ D,10*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card^2 ≤ Y∧((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ min (Y/(2*d)) (Nat.sqrt (Y/10))∧27*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤5*d+4∧65*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤12*d+11∧7*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ d+6∧15*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+17∧8*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ d+13∧(483 ≤ d→29*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(1031 ≤ d→33*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(2184 ≤ d→37*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(4599 ≤ d→41*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(9636 ≤ d→45*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(20109 ≤ d→49*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(41828 ≤ d→53*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(86755 ≤ d→57*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(179495 ≤ d→61*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(370574 ≤ d→65*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1):= by
  intro L D f hgroup hfD hD7 hresD
  intro Y d hd
  set S: Finset ℕ:=L.filter (fun ℓ=>ℓ ≤ Y) with hSdef
  have hd7: 7 ≤ d:=hD7 d hd
  set m:=(S.filter (fun ℓ=>f ℓ = d)).card with hm
  have hsub: S.filter (fun ℓ=>f ℓ = d) ⊆ L:=by
    intro ℓ hℓ
    have h1:= (Finset.mem_filter.mp hℓ).1
    rw [hSdef] at h1
    exact (Finset.mem_filter.mp h1).1
  have hprop: ∀ ℓ ∈ S.filter (fun ℓ=>f ℓ = d),ℓ∣2^d+1∧2*d ∣ ℓ-1:= by
    intro ℓ hℓ
    have hℓL: ℓ ∈ L:=hsub hℓ
    have hfeq: f ℓ = d:=(Finset.mem_filter.mp hℓ).2
    obtain ⟨-,h1,h2⟩:=hfD ℓ hℓL
    rw [hfeq] at h1 h2
    exact ⟨h1,h2⟩
  have hdodd: Odd d:=by
    rcases hresD d hd with hres | hres <;> exact ⟨d/2,by omega⟩
  have hd3: ¬ 3 ∣ d:=by
    intro hdvd3
    obtain ⟨k,hk⟩:=hdvd3
    rcases hresD d hd with hres | hres <;> omega
  obtain ⟨-,h43,h2d,-,-,-,-,hcount,hfact⟩:=hgroup d (S.filter (fun ℓ=>f ℓ = d)) (by omega) hdodd hd3 hsub hprop
  have hmY: m ≤ Y/(2*d):= by
    apply hcount
    intro ℓ hℓ
    have h1:= (Finset.mem_filter.mp hℓ).1
    rw [hSdef] at h1
    exact (Finset.mem_filter.mp h1).2
  have h5m: 5*m ≤ d:=by
    by_contra hcon
    push_neg at hcon
    have h32: 32^m≤43^m:=Nat.pow_le_pow_left (by norm_num) m
    have hpow: (32: ℕ)^m=2^(5*m):= by
      rw [show (32: ℕ)=2^5 by norm_num,← pow_mul]
    have hle: 2^(d+1)≤2^(5*m):= Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos: 128≤2^d:=by
      have h7: (2: ℕ)^7≤2^d:=Nat.pow_le_pow_right (by norm_num) hd7
      norm_num at h7
      exact h7
    have hsucc: 2^(d+1)=2*2^d:=by rw [pow_succ]; ring
    have hcontra: 2^(d+1)≤2^d+1:= le_trans hle (by rw [← hpow]; exact le_trans h32 h43)
    omega
  have hmY2: m*(2*d) ≤ Y:=(Nat.le_div_iff_mul_le (by omega: 0<2*d)).mp hmY
  have h10: 10*m^2 ≤ Y:=by
    calc 10*m^2=(5*m)*(2*m):= by ring
      _ ≤ d*(2*m):= Nat.mul_le_mul_right (2*m) h5m
      _ = m*(2*d):= by ring
      _ ≤ Y:=hmY2
  have hsqrt: m ≤ Nat.sqrt (Y/10):= by
    apply Nat.le_sqrt.mpr
    rw [Nat.le_div_iff_mul_le (by norm_num: 0<10)]
    have heq: m*m*10=10*m^2:= by ring
    omega
  have h27: 27*m≤5*d+4:= EB27 m d h43
  have h65: 65*m≤12*d+11:= EB65 m d h43
  have hslope:=EBSl m d (hresD d hd) h43 h2d
  have hq29: 483 ≤ d→29*m≤2*d+1:= fun hd=>EBPCR 29 m d (by omega) (by have hmono: 529*483^2*(483+1)^2≤529*d^2*(d+1)^2:= Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_left (show 483+1 ≤ d+1 by omega) 2); exact lt_of_lt_of_le (by norm_num) hmono) hfact
  have hq33: 1031 ≤ d→33*m≤2*d+1:= fun hd=>EBPCR 33 m d (by omega) (by have hmono: 529*1031^2*(1031+1)^2≤529*d^2*(d+1)^2:= Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_left (show 1031+1 ≤ d+1 by omega) 2); exact lt_of_lt_of_le (by norm_num) hmono) hfact
  have hq37: 2184 ≤ d→37*m≤2*d+1:= fun hd=>EBPCR 37 m d (by omega) (by have hmono: 529*2184^2*(2184+1)^2≤529*d^2*(d+1)^2:= Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_left (show 2184+1 ≤ d+1 by omega) 2); exact lt_of_lt_of_le (by norm_num) hmono) hfact
  have hq41: 4599 ≤ d→41*m≤2*d+1:= fun hd=>EBPCR 41 m d (by omega) (by have hmono: 529*4599^2*(4599+1)^2≤529*d^2*(d+1)^2:= Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_left (show 4599+1 ≤ d+1 by omega) 2); exact lt_of_lt_of_le (by norm_num) hmono) hfact
  have hq45: 9636 ≤ d→45*m≤2*d+1:= fun hd=>EBPCR 45 m d (by omega) (by have hmono: 529*9636^2*(9636+1)^2≤529*d^2*(d+1)^2:= Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_left (show 9636+1 ≤ d+1 by omega) 2); exact lt_of_lt_of_le (by norm_num) hmono) hfact
  have hq49: 20109 ≤ d→49*m≤2*d+1:= fun hd=>EBPCR 49 m d (by omega) (by have hmono: 529*20109^2*(20109+1)^2≤529*d^2*(d+1)^2:= Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_left (show 20109+1 ≤ d+1 by omega) 2); exact lt_of_lt_of_le (by norm_num) hmono) hfact
  have hq53: 41828 ≤ d→53*m≤2*d+1:= fun hd=>EBPCR 53 m d (by omega) (by have hmono: 529*41828^2*(41828+1)^2≤529*d^2*(d+1)^2:= Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_left (show 41828+1 ≤ d+1 by omega) 2); exact lt_of_lt_of_le (by norm_num) hmono) hfact
  have hq57: 86755 ≤ d→57*m≤2*d+1:= fun hd=>EBPCR 57 m d (by omega) (by have hmono: 529*86755^2*(86755+1)^2≤529*d^2*(d+1)^2:= Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_left (show 86755+1 ≤ d+1 by omega) 2); exact lt_of_lt_of_le (by norm_num) hmono) hfact
  have hq61: 179495 ≤ d→61*m≤2*d+1:= fun hd=>EBPCR 61 m d (by omega) (by have hmono: 529*179495^2*(179495+1)^2≤529*d^2*(d+1)^2:= Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_left (show 179495+1 ≤ d+1 by omega) 2); exact lt_of_lt_of_le (by norm_num) hmono) hfact
  have hq65: 370574 ≤ d→65*m≤2*d+1:= fun hd=>EBPCR 65 m d (by omega) (by have hmono: 529*370574^2*(370574+1)^2≤529*d^2*(d+1)^2:= Nat.mul_le_mul (Nat.mul_le_mul_left 529 (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_left (show 370574+1 ≤ d+1 by omega) 2); exact lt_of_lt_of_le (by norm_num) hmono) hfact
  exact ⟨h10,le_min hmY hsqrt,h27,h65,hslope.1,hslope.2.1,hslope.2.2,hq29,hq33,hq37,hq41,hq45,hq49,hq53,hq57,hq61,hq65⟩
theorem EBLg: ∀ (t B: ℕ) (L: Finset ℕ),0 < t→(∀ ℓ ∈ L,Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ∣2^(6*t-1)+1)→(∏ ℓ ∈ L,ℓ)∣2^(6*t-1)+1→2^(6*t-1)+1≤3^(B+1)+1→(∀ s: Finset ℕ,∀ c: ℕ,(∀ ℓ ∈ s,c ≤ ℓ) → c^s.card ≤ ∏ ℓ ∈ s,ℓ) → ∀ Y: ℕ,(Y+1)^(L.filter (fun ℓ=>Y < ℓ)).card≤3^B:=by
  intro t B L ht hmem zq37 hNle zq17
  have h3dvd: 3∣2^(6*t-1)+1:= by
    have hexp: 6*t-1=2*(3*t-1)+1:= by omega
    have hpow: 2^(6*t-1)=2*4^(3*t-1):= by
      rw [hexp,pow_succ,pow_mul]
      ring
    have hmod: 4^(3*t-1) % 3=1:= by
      rw [Nat.pow_mod]
      norm_num
    rw [hpow]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  intro Y
  have zq4: (∏ ℓ ∈ L.filter (fun ℓ=>Y < ℓ),ℓ)∣2^(6*t-1)+1:= by
    apply dvd_trans _ zq37
    exact ⟨∏ ℓ ∈ L.filter (fun ℓ=>¬ Y < ℓ),ℓ,(Finset.prod_filter_mul_prod_filter_not L (fun ℓ=>Y < ℓ) (fun ℓ=>ℓ)).symm⟩
  have hcop: Nat.Coprime 3 (∏ ℓ ∈ L.filter (fun ℓ=>Y < ℓ),ℓ):= by
    rw [Nat.coprime_prod_right_iff]
    intro ℓ hℓ
    have hℓL: ℓ ∈ L:=(Finset.mem_filter.mp hℓ).1
    have hprime: Nat.Prime ℓ:=(hmem ℓ hℓL).1
    have hne: ℓ ≠ 3:= (hmem ℓ hℓL).2.1
    rw [Nat.Prime.coprime_iff_not_dvd (by norm_num: Nat.Prime 3)]
    intro hdvd
    rcases hprime.eq_one_or_self_of_dvd 3 hdvd with h | h
    · omega
    · exact hne h.symm
  have zq29: 3*(∏ ℓ ∈ L.filter (fun ℓ=>Y < ℓ),ℓ)∣2^(6*t-1)+1:= Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3dvd zq4
  have zq40: 3*(∏ ℓ ∈ L.filter (fun ℓ=>Y < ℓ),ℓ)≤3^(B+1)+1:= le_trans (Nat.le_of_dvd (by positivity) zq29) hNle
  have zq58: (∏ ℓ ∈ L.filter (fun ℓ=>Y < ℓ),ℓ)≤3^B:=by
    have h3pow: 3^(B+1)=3*3^B:=by
      rw [pow_succ]
      ring
    omega
  have hpow: (Y+1)^(L.filter (fun ℓ=>Y < ℓ)).card ≤ ∏ ℓ ∈ L.filter (fun ℓ=>Y < ℓ),ℓ:=by
    apply zq17
    intro ℓ hℓ
    have h:=(Finset.mem_filter.mp hℓ).2
    omega
  exact le_trans hpow zq58
def EBG (k b p: ℕ): ℚ:=max 1 (max ((2: ℚ)^k/(p: ℚ)^b) ((3: ℚ)^k/(p: ℚ)^(2*b)))
theorem EBP5: ∀ p: ℕ,Nat.Prime p→p ≠ 2→p ≠ 3→5 ≤ p:=by
  intro p hp hp2 hp3
  by_contra hcon
  push_neg at hcon
  have h2:= hp.two_le
  interval_cases p <;> simp_all <;> norm_num at hp
theorem EBPG2: ∀ (k: ℕ) (c: ℚ) (q e: ℕ),2 ≤ e→(4/3: ℚ)^k ≤ q→(3: ℚ)^k ≤ c*(q: ℚ)^2→((e+1: ℕ): ℚ)^k ≤ c*(q: ℚ)^e:=by
  intro k c q e he hq hc
  induction e,he using Nat.le_induction with
  | base =>
    have h: ((2+1: ℕ): ℚ)^k=(3: ℚ)^k:= by norm_num
    rw [h]
    exact hc
  | succ e he ih =>
    have hq0: (0: ℚ) ≤ q:=Nat.cast_nonneg q
    have he1: (2: ℚ) ≤ e:=by exact_mod_cast he
    have hstep: ((e+1+1: ℕ): ℚ)^k ≤ q*((e+1: ℕ): ℚ)^k:= by
      have h1: ((e+1+1: ℕ): ℚ)≤4/3*((e+1: ℕ): ℚ):= by
        push_cast
        linarith
      have h2:= pow_le_pow_left₀ (by positivity: (0: ℚ)≤((e+1+1: ℕ): ℚ)) h1 k
      have h3: (4/3*((e+1: ℕ): ℚ))^k=(4/3: ℚ)^k*((e+1: ℕ): ℚ)^k:= mul_pow _ _ _
      rw [h3] at h2
      exact le_trans h2 (mul_le_mul_of_nonneg_right hq (by positivity))
    calc ((e+1+1: ℕ): ℚ)^k ≤ q*((e+1: ℕ): ℚ)^k:= hstep
      _ ≤ q*(c*(q: ℚ)^e):= mul_le_mul_of_nonneg_left ih hq0
      _ = c*(q: ℚ)^(e+1):= by rw [pow_succ]; ring
theorem EBPG: ∀ (g: ℕ → ℚ) (S T: Finset ℕ) (C: ℚ),(∀ p: ℕ,1 ≤ g p)→(∀ p ∈ S,p ∉ T → g p=1) → ∏ p ∈ T,g p ≤ C → ∏ p ∈ S,g p ≤ C:=by
  intro g S T C hg1 hgT hTC
  have hA: ∏ p ∈ S ∩ T,g p = ∏ p ∈ S,g p:=by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hpS hpA
    apply hgT p hpS
    intro hcon
    exact hpA (Finset.mem_inter.mpr ⟨hpS,hcon⟩)
  have hB: (∏ p ∈ T \ (S ∩ T),g p)*(∏ p ∈ S ∩ T,g p) = ∏ p ∈ T,g p:=Finset.prod_sdiff Finset.inter_subset_right
  have hC: (1: ℚ) ≤ ∏ p ∈ T \ (S ∩ T),g p:=by
    have hall: ∀ s: Finset ℕ,(1: ℚ) ≤ ∏ p ∈ s,g p:=by
      intro s
      induction s using Finset.induction with
      | empty=>simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        nlinarith [hg1 a,ih,mul_nonneg (sub_nonneg.mpr (hg1 a)) (sub_nonneg.mpr ih)]
    exact hall _
  have hD: (0: ℚ) ≤ ∏ p ∈ S ∩ T,g p:=Finset.prod_nonneg (fun p _=>le_trans (by norm_num) (hg1 p))
  have hE: ∏ p ∈ S ∩ T,g p≤(∏ p ∈ T \ (S ∩ T),g p)*(∏ p ∈ S ∩ T,g p):= by
    have hnn: (0: ℚ)≤((∏ p ∈ T \ (S ∩ T),g p)-1)*(∏ p ∈ S ∩ T,g p):= mul_nonneg (sub_nonneg.mpr hC) hD
    nlinarith [hnn]
  rw [hA] at hE
  have hB2: (∏ p ∈ T \ (S ∩ T),g p)*(∏ p ∈ S,g p) = ∏ p ∈ T,g p:=by
    rw [← hA]
    exact hB
  exact le_trans hE (by rw [hB2]; exact hTC)
theorem EBG1: ∀ k b p P: ℕ,0 < P→P ≤ p→(2: ℚ)^k ≤ (P: ℚ)^b→(3: ℚ)^k ≤ (P: ℚ)^(2*b)→EBG k b p≤1:=by
  intro k b p P hP0 hP h2 h3
  have hp0: (0: ℚ)<p:= by exact_mod_cast (by omega: 0 < p)
  have hPle: (P: ℚ)≤p:= by exact_mod_cast hP
  have hPnn: (0: ℚ)≤P:= by exact_mod_cast (by omega: 0 ≤ P)
  show max 1 (max ((2: ℚ)^k/(p: ℚ)^b) ((3: ℚ)^k/(p: ℚ)^(2*b)))≤1
  apply max_le_iff.mpr
  constructor
  · exact le_rfl
  · apply max_le_iff.mpr
    constructor
    · rw [div_le_iff₀ (pow_pos hp0 b)]
      simpa using le_trans h2 (pow_le_pow_left₀ hPnn hPle b)
    · rw [div_le_iff₀ (pow_pos hp0 (2*b))]
      simpa using le_trans h3 (pow_le_pow_left₀ hPnn hPle (2*b))
theorem EBTG: ∀ (k b: ℕ) (C: ℚ) (T: Finset ℕ),0 ≤ C→(4/3: ℚ)^k ≤ (5: ℚ)^b→(∀ p: ℕ,Nat.Prime p→p ≠ 2→p ≠ 3→p ∉ T→EBG k b p≤1)→∏ p ∈ T,EBG k b p≤C→∀ n: ℕ,0 < n→¬ 2 ∣ n→¬ 3 ∣ n→(n.divisors.card: ℚ)^k≤C*(n: ℚ)^b:=by
  intro k b C T hC hstep hT1 hTC n hn h2 h3
  have hcard: n.divisors.card = ∏ p ∈ n.factorization.support,(n.factorization p+1):= Nat.card_divisors (by omega)
  have hprod: ∏ p ∈ n.factorization.support,(p: ℚ)^(n.factorization p) = n:=by
    have h:=Nat.prod_factorization_pow_eq_self (show n ≠ 0 by omega)
    rw [Finsupp.prod] at h
    exact_mod_cast h
  have hprodb: ∏ p ∈ n.factorization.support,((p: ℚ)^b)^(n.factorization p) = (n: ℚ)^b:=by
    have heach: ∀ p ∈ n.factorization.support,((p: ℚ)^b)^(n.factorization p) = ((p: ℚ)^(n.factorization p))^b:=by
      intro p _
      rw [← pow_mul,← pow_mul,mul_comm b (n.factorization p)]
    rw [Finset.prod_congr rfl heach,Finset.prod_pow,hprod]
  have hprime: ∀ p ∈ n.factorization.support,Nat.Prime p∧p ≠ 2∧p ≠ 3:=by
    intro p hpS
    rw [Nat.support_factorization] at hpS
    have hmem:= Nat.mem_primeFactors.mp hpS
    refine ⟨hmem.1,?_,?_⟩
    · intro h
      rw [h] at hmem
      exact h2 hmem.2.1
    · intro h
      rw [h] at hmem
      exact h3 hmem.2.1
  have hgS: ∏ p ∈ n.factorization.support,EBG k b p≤C:= by
    apply EBPG _ _ T C
    · intro p
      exact le_max_left _ _
    · intro p hpS hpT
      exact le_antisymm (hT1 p (hprime p hpS).1 (hprime p hpS).2.1 (hprime p hpS).2.2 hpT) (le_max_left _ _)
    · exact hTC
  have hper: ∀ p ∈ n.factorization.support,((n.factorization p+1: ℕ): ℚ)^k ≤ EBG k b p*((p: ℚ)^b)^(n.factorization p):=by
    intro p hpS
    have hp5:= EBP5 p (hprime p hpS).1 (hprime p hpS).2.1 (hprime p hpS).2.2
    have he1: 1 ≤ n.factorization p:=by
      rw [Finsupp.mem_support_iff] at hpS
      omega
    have hp0: (0: ℚ)<p:= by exact_mod_cast (by omega: 0 < p)
    have hstepp: (4/3: ℚ)^k≤(p: ℚ)^b:= le_trans hstep (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp5) b)
    have hge2: (2: ℚ)^k≤EBG k b p*(p: ℚ)^b:= by
      have hle: (2: ℚ)^k/(p: ℚ)^b≤EBG k b p:= le_trans (le_max_left _ _) (le_max_right _ _)
      rwa [div_le_iff₀ (pow_pos hp0 b)] at hle
    have hge3: (3: ℚ)^k≤EBG k b p*((p: ℚ)^b)^2:= by
      have hle: (3: ℚ)^k/(p: ℚ)^(2*b)≤EBG k b p:= le_trans (le_max_right _ _) (le_max_right _ _)
      rw [div_le_iff₀ (pow_pos hp0 (2*b))] at hle
      have hpow: ((p: ℚ)^b)^2=(p: ℚ)^(2*b):= by rw [← pow_mul,mul_comm b 2]
      rwa [hpow]
    rcases (by omega: n.factorization p=1∨2≤n.factorization p) with he|he
    · rw [he]
      have hcast: ((1+1: ℕ): ℚ)^k=(2: ℚ)^k:= by norm_num
      rw [hcast,pow_one]
      exact hge2
    · have h:= EBPG2 k (EBG k b p) (p^b) (n.factorization p) he (by push_cast; exact hstepp) (by push_cast; exact hge3)
      rw [Nat.cast_pow] at h
      exact h
  calc (n.divisors.card: ℚ)^k = ∏ p ∈ n.factorization.support,((n.factorization p+1: ℕ): ℚ)^k:=by
          rw [hcard]
          push_cast
          rw [Finset.prod_pow]
    _ ≤ ∏ p ∈ n.factorization.support,EBG k b p*((p: ℚ)^b)^(n.factorization p):= by
          gcongr with p hp
          exact hper p hp
    _ = (∏ p ∈ n.factorization.support,EBG k b p)*(∏ p ∈ n.factorization.support,((p: ℚ)^b)^(n.factorization p)):= Finset.prod_mul_distrib
    _ ≤ C*(n: ℚ)^b:= mul_le_mul hgS (le_of_eq hprodb) (by positivity) hC
theorem EBT4: ∀ n: ℕ,0 < n→¬ 2 ∣ n→¬ 3 ∣ n→n.divisors.card^4*50≤663*n:=by
  intro n hn h2 h3
  have h: (n.divisors.card: ℚ)^4≤(663/50)*(n: ℚ)^1:= by
    apply EBTG 4 1 (663/50) {5,7,11,13} (by norm_num) (by norm_num) _ _ n hn h2 h3
    · intro p hp hp2 hp3 hpT
      have hp5:= EBP5 p hp hp2 hp3
      refine EBG1 4 1 p 17 (by norm_num) ?_ (by norm_num) (by norm_num)
      by_contra hcon
      push_neg at hcon
      interval_cases p <;> simp_all <;> norm_num at hp
    · norm_num [EBG,Finset.prod_insert,Finset.prod_singleton]
  have hq: ((n.divisors.card^4*50: ℕ): ℚ)≤((663*n: ℕ): ℚ):= by
    push_cast
    rw [pow_one] at h
    linarith [h]
  exact_mod_cast hq
theorem EBT5: ∀ n: ℕ,0 < n→¬ 2 ∣ n→¬ 3 ∣ n→n.divisors.card^5*10≤17343*n:=by
  intro n hn h2 h3
  have h: (n.divisors.card: ℚ)^5≤(17343/10)*(n: ℚ)^1:= by
    apply EBTG 5 1 (17343/10) {5,7,11,13,17,19,23,29,31} (by norm_num) (by norm_num) _ _ n hn h2 h3
    · intro p hp hp2 hp3 hpT
      have hp5:= EBP5 p hp hp2 hp3
      refine EBG1 5 1 p 37 (by norm_num) ?_ (by norm_num) (by norm_num)
      by_contra hcon
      push_neg at hcon
      interval_cases p <;> simp_all <;> norm_num at hp
    · norm_num [EBG,Finset.prod_insert,Finset.prod_singleton]
  have hq: ((n.divisors.card^5*10: ℕ): ℚ)≤((17343*n: ℕ): ℚ):= by
    push_cast
    rw [pow_one] at h
    linarith [h]
  exact_mod_cast hq
theorem EBT9h: ∀ n: ℕ,0 < n→¬ 2 ∣ n→¬ 3 ∣ n→n.divisors.card^9≤10600*n^2:=by
  intro n hn h2 h3
  have h: (n.divisors.card: ℚ)^9≤10600*(n: ℚ)^2:= by
    apply EBTG 9 2 10600 {5,7,11,13,17,19} (by norm_num) (by norm_num) _ _ n hn h2 h3
    · intro p hp hp2 hp3 hpT
      have hp5:= EBP5 p hp hp2 hp3
      refine EBG1 9 2 p 23 (by norm_num) ?_ (by norm_num) (by norm_num)
      by_contra hcon
      push_neg at hcon
      interval_cases p <;> simp_all <;> norm_num at hp
    · norm_num [EBG,Finset.prod_insert,Finset.prod_singleton]
  have hq: ((n.divisors.card^9: ℕ): ℚ)≤((10600*n^2: ℕ): ℚ):= by
    push_cast
    linarith [h]
  exact_mod_cast hq
theorem EBT17: ∀ n: ℕ,0 < n→¬ 2 ∣ n→¬ 3 ∣ n→n.divisors.card^17≤1170320*n^4:=by
  intro n hn h2 h3
  have h: (n.divisors.card: ℚ)^17≤1170320*(n: ℚ)^4:= by
    apply EBTG 17 4 1170320 {5,7,11,13,17,19} (by norm_num) (by norm_num) _ _ n hn h2 h3
    · intro p hp hp2 hp3 hpT
      have hp5:= EBP5 p hp hp2 hp3
      refine EBG1 17 4 p 23 (by norm_num) ?_ (by norm_num) (by norm_num)
      by_contra hcon
      push_neg at hcon
      interval_cases p <;> simp_all <;> norm_num at hp
    · norm_num [EBG,Finset.prod_insert,Finset.prod_singleton]
  have hq: ((n.divisors.card^17: ℕ): ℚ)≤((1170320*n^4: ℕ): ℚ):= by
    push_cast
    linarith [h]
  exact_mod_cast hq
theorem EBT39: ∀ n: ℕ,0 < n→¬ 2 ∣ n→¬ 3 ∣ n→n.divisors.card^39≤110172446671147734642461*n^8:=by
  intro n hn h2 h3
  have h: (n.divisors.card: ℚ)^39≤110172446671147734642461*(n: ℚ)^8:= by
    apply EBTG 39 8 110172446671147734642461 {5,7,11,13,17,19,23,29} (by norm_num) (by norm_num) _ _ n hn h2 h3
    · intro p hp hp2 hp3 hpT
      have hp5:= EBP5 p hp hp2 hp3
      refine EBG1 39 8 p 31 (by norm_num) ?_ (by norm_num) (by norm_num)
      by_contra hcon
      push_neg at hcon
      interval_cases p <;> simp_all <;> norm_num at hp
    · norm_num [EBG,Finset.prod_insert,Finset.prod_singleton]
  have hq: ((n.divisors.card^39: ℕ): ℚ)≤((110172446671147734642461*n^8: ℕ): ℚ):= by
    push_cast
    linarith [h]
  exact_mod_cast hq
theorem EBTDC: ∀ (B t d: ℕ),0 < t→d+1≤(6*t-1).divisors.card→¬ 2∣6*t-1→¬ 3∣6*t-1→5*(6*t-1)≤8*B+11→(d+1)^4*50≤663*((8*B+11)/5)∧(d+1)^5*10≤17343*((8*B+11)/5)∧(d+1)^9≤10600*((8*B+11)/5)^2∧(d+1)^17≤1170320*((8*B+11)/5)^4∧(d+1)^39≤110172446671147734642461*((8*B+11)/5)^8:=by
  intro B t d ht hd h2 h3 h5
  have hNX: 6*t-1≤(8*B+11)/5:= by
    rw [Nat.le_div_iff_mul_le (by norm_num: 0 < 5)]
    omega
  have h4:= EBT4 (6*t-1) (by omega) h2 h3
  have h5t:= EBT5 (6*t-1) (by omega) h2 h3
  have h9:= EBT9h (6*t-1) (by omega) h2 h3
  have h17:= EBT17 (6*t-1) (by omega) h2 h3
  have h39:= EBT39 (6*t-1) (by omega) h2 h3
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hpow: (d+1)^4≤(6*t-1).divisors.card^4:= Nat.pow_le_pow_left hd 4
    omega
  · have hpow: (d+1)^5≤(6*t-1).divisors.card^5:= Nat.pow_le_pow_left hd 5
    omega
  · exact le_trans (Nat.pow_le_pow_left hd 9) (le_trans h9 (Nat.mul_le_mul_left 10600 (Nat.pow_le_pow_left hNX 2)))
  · exact le_trans (Nat.pow_le_pow_left hd 17) (le_trans h17 (Nat.mul_le_mul_left 1170320 (Nat.pow_le_pow_left hNX 4)))
  · exact le_trans (Nat.pow_le_pow_left hd 39) (le_trans h39 (Nat.mul_le_mul_left 110172446671147734642461 (Nat.pow_le_pow_left hNX 8)))
theorem EBWB: ∀ (B w d: ℕ),(d+1)^4*50≤663*((8*B+11)/5)→(d+1)^5*10≤17343*((8*B+11)/5)→(d+1)^9≤10600*((8*B+11)/5)^2→(d+1)^17≤1170320*((8*B+11)/5)^4→(d+1)^39≤110172446671147734642461*((8*B+11)/5)^8→663*((8*B+11)/5)<50*(w+2)^4∨17343*((8*B+11)/5)<10*(w+2)^5∨10600*((8*B+11)/5)^2<(w+2)^9∨1170320*((8*B+11)/5)^4<(w+2)^17∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39→d≤w:=by
  intro B w d h4 h5 h9 h17 h39 hw
  by_contra hcon
  push_neg at hcon
  rcases hw with hw|hw|hw|hw|hw
  · have hpow: (w+2)^4≤(d+1)^4:= Nat.pow_le_pow_left (by omega) 4
    omega
  · have hpow: (w+2)^5≤(d+1)^5:= Nat.pow_le_pow_left (by omega) 5
    omega
  · have hpow: (w+2)^9≤(d+1)^9:= Nat.pow_le_pow_left (by omega) 9
    omega
  · have hpow: (w+2)^17≤(d+1)^17:= Nat.pow_le_pow_left (by omega) 17
    omega
  · have hpow: (w+2)^39≤(d+1)^39:= Nat.pow_le_pow_left (by omega) 39
    omega
theorem EBDT: ∀ (t B: ℕ) (D: Finset ℕ),0 < t→(∀ d ∈ D,7 ≤ d ∧ d∣6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d)→(∀ u: ℕ,(D.filter (fun d=>d ≤ u)).card ≤ u/3-1)→5*(6*t-1)≤8*B+11→(D.card≤2*(Nat.sqrt (6*t-1)/3)+1)∧(D.card≤2*(Nat.sqrt ((8*B+11)/5)/3)+1):= by
  intro t B D ht hDp zq1 h6t5
  have zq43: D.card≤2*(Nat.sqrt (6*t-1)/3)+1:= by
    set r: ℕ:=Nat.sqrt (6*t-1) with hr
    have hsplit:=Finset.card_filter_add_card_filter_not (s:=D) (fun d=>d ≤ r)
    have hlow: (D.filter (fun d=>d ≤ r)).card ≤ r/3-1:= zq1 r
    have hhigh: (D.filter (fun d=>¬ d ≤ r)).card ≤ r/3+1:= by
      have hqprop: ∀ d ∈ D.filter (fun d=>¬ d ≤ r),(6*t-1)/d∣6*t-1∧(6*t-1)/d ≤ r∧((6*t-1)/d % 6=1∨(6*t-1)/d % 6=5):= by
        intro d hd
        have h:=Finset.mem_filter.mp hd
        obtain ⟨hd7,hdvd,-,-⟩:=hDp d h.1
        obtain ⟨q,hq⟩:=hdvd
        have hdpos: 0 < d:=by omega
        have hqpos: 0 < q:=by
          by_contra hcon
          push_neg at hcon
          interval_cases q
          simp at hq
          omega
        have hdiv: (6*t-1)/d = q:=by
          rw [hq]
          exact Nat.mul_div_cancel_left q hdpos
        have hqle: q ≤ r:=by
          by_contra hcon
          push_neg at hcon
          have hmul: (r+1)*(r+1) ≤ d*q:=Nat.mul_le_mul (by omega) (by omega)
          have zq63: (r+1)*(r+1)≤6*t-1:= by omega
          have hsqrt:=Nat.le_sqrt.mpr zq63
          rw [← hr] at hsqrt
          omega
        have hqdvd: q∣6*t-1:= ⟨d,by rw [hq]; ring⟩
        have hqres: q % 6=1 ∨ q % 6=5:= by
          have hmod2: q % 2=1:= by
            by_contra hcon
            have h2: 2 ∣ q:=by omega
            obtain ⟨u,hu⟩:=dvd_trans h2 hqdvd
            omega
          have hmod3: q % 3 ≠ 0:= by
            intro hcon
            have h3: 3 ∣ q:=Nat.dvd_of_mod_eq_zero hcon
            obtain ⟨u,hu⟩:=dvd_trans h3 hqdvd
            omega
          omega
        rw [hdiv]
        exact ⟨hqdvd,hqle,hqres⟩
      have hle:=Finset.card_le_card_of_injOn (fun d=>((6*t-1)/d)/3) (s:=D.filter (fun d=>¬ d ≤ r)) (t:=Finset.Icc 0 (r/3)) ?_ ?_
      · rw [Nat.card_Icc] at hle
        omega
      · intro d hd
        have hq:=hqprop d hd
        rw [Finset.mem_coe,Finset.mem_Icc]
        show 0≤((6*t-1)/d)/3∧((6*t-1)/d)/3 ≤ r/3
        exact ⟨Nat.zero_le _,Nat.div_le_div_right hq.2.1⟩
      · intro p hp q hq hpq
        have hpq2:= hqprop p hp
        have hqq2:= hqprop q hq
        change ((6*t-1)/p)/3=((6*t-1)/q)/3 at hpq
        have hquot: (6*t-1)/p=(6*t-1)/q:=by omega
        obtain ⟨qp,hqp⟩:=(hDp p (Finset.mem_filter.mp hp).1).2.1
        obtain ⟨qq,hqq⟩:=(hDp q (Finset.mem_filter.mp hq).1).2.1
        have hppos: 0 < p:=by
          have:=(hDp p (Finset.mem_filter.mp hp).1).1
          omega
        have hqpos2: 0 < q:=by
          have:=(hDp q (Finset.mem_filter.mp hq).1).1
          omega
        have hqppos: 0 < qp:=by
          by_contra hcon
          push_neg at hcon
          interval_cases qp
          simp at hqp
          omega
        have hdivp: (6*t-1)/p = qp:=by
          rw [hqp]
          exact Nat.mul_div_cancel_left qp hppos
        have hdivq: (6*t-1)/q = qq:=by
          rw [hqq]
          exact Nat.mul_div_cancel_left qq hqpos2
        rw [hdivp,hdivq] at hquot
        have heq: p*qp = q*qp:=by
          calc p*qp=6*t-1:= hqp.symm
            _ = q*qq:=hqq
            _ = q*qp:=by rw [hquot]
        exact Nat.mul_right_cancel hqppos heq
    omega
  have zq20: D.card≤2*(Nat.sqrt ((8*B+11)/5)/3)+1:= by
    have hnle: 6*t-1≤(8*B+11)/5:= by
      rw [Nat.le_div_iff_mul_le (by norm_num: 0<5)]
      omega
    have hsqrt: Nat.sqrt (6*t-1) ≤ Nat.sqrt ((8*B+11)/5):= by
      apply Nat.le_sqrt.mpr
      have h:=Nat.sqrt_le (6*t-1)
      omega
    have hdiv: Nat.sqrt (6*t-1)/3 ≤ Nat.sqrt ((8*B+11)/5)/3:= Nat.div_le_div_right hsqrt
    omega
  exact ⟨zq43,zq20⟩
theorem Conjectures.ArxivProblems.EvenBandBlockingSetTripleThresholdCapTradeoffBound : (∀ t B : ℕ, ∀ L : Finset ℕ, 0 < t → 2 ^ (6 * t) ≤ 2 * 3 ^ (B + 1) + 1 → L = (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1) → (∀ ℓ ∈ L, 43 ≤ ℓ ∧ (ℓ % 24 = 1 ∨ ℓ % 24 = 11 ∨ ℓ % 24 = 17 ∨ ℓ % 24 = 19) ∧ ∃ d : ℕ, 7 ≤ d ∧ d ∣ 6 * t - 1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ ∣ 2 ^ d + 1 ∧ 2 * d ∣ ℓ - 1 ∧ 2 * d + 1 ≤ ℓ) ∧ 6 * t - 1 ≤ 2 * B + 2 ∧ 5 * (6 * t - 1) ≤ 8 * B + 11 ∧ (∏ ℓ ∈ L, ℓ) ≤ 3 ^ B ∧ ∀ Y : ℕ, ∃ D : Finset ℕ, ∃ f : ℕ → ℕ, D = (6 * t - 1).divisors.filter (fun d => 7 ≤ d ∧ ¬ 3 ∣ d ∧ Odd d) ∧ (∀ ℓ ∈ L, f ℓ ∈ D ∧ ℓ ∣ 2 ^ (f ℓ) + 1 ∧ 2 * f ℓ ∣ ℓ - 1) ∧ (∀ d ∈ D, 10 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ^ 2 ≤ Y) ∧ (Y + 1) ^ (L.filter (fun ℓ => Y < ℓ)).card ≤ 3 ^ B ∧ D.card ≤ 2 * (Nat.sqrt (6 * t - 1) / 3) + 1 ∧ (D.card + 1) ^ 4 * 50 ≤ 663 * ((8 * B + 11) / 5) ∧ (D.card + 1) ^ 5 * 10 ≤ 17343 * ((8 * B + 11) / 5) ∧ (D.card + 1) ^ 9 ≤ 10600 * ((8 * B + 11) / 5) ^ 2 ∧ (D.card + 1) ^ 17 ≤ 1170320 * ((8 * B + 11) / 5) ^ 4 ∧ (D.card + 1) ^ 39 ≤ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8 ∧ (∀ d ∈ D, 7 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ d + 6) ∧ (∀ d ∈ D, 15 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 17) ∧ (∀ d ∈ D, 8 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ d + 13) ∧ (∀ d ∈ D, 483 ≤ d → 29 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 1031 ≤ d → 33 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 2184 ≤ d → 37 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 4599 ≤ d → 41 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 9636 ≤ d → 45 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 20109 ≤ d → 49 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 41828 ≤ d → 53 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 86755 ≤ d → 57 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 179495 ≤ d → 61 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ (∀ d ∈ D, 370574 ≤ d → 65 * ((L.filter (fun ℓ => ℓ ≤ Y)).filter (fun ℓ => f ℓ = d)).card ≤ 2 * d + 1) ∧ ((L.filter (fun ℓ => ℓ ≤ Y)).card ≤ ∑ d ∈ D, min (min (Y / (2 * d)) (Nat.sqrt (Y / 10))) (min ((d + 6) / 7) (min ((2 * d + 17) / 15) (min ((d + 13) / 8) (min (max ((2 * d + 1) / 29) 61) (min (max ((2 * d + 1) / 33) 71) (min (max ((2 * d + 1) / 37) 132) (min (max ((2 * d + 1) / 41) 248) (min (max ((2 * d + 1) / 45) 470) (min (max ((2 * d + 1) / 49) 893) (min (max ((2 * d + 1) / 53) 1707) (min (max ((2 * d + 1) / 57) 3273) (min (max ((2 * d + 1) / 61) 6298) (max ((2 * d + 1) / 65) 12149)))))))))))))) ∧ (∀ w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ, ∀ F : ℕ → ℕ, (∀ s : ℕ, F s = (w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (max ((2*(5*s)+1)/65) 12149))))))))))) (min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (max ((2*(7*s)+1)/65) 12149))))))))))) (min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (max ((2*(10*s)+1)/65) 12149))))))))))) (min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))+min w ((8*B+11)/(150*s)+1)*(min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))) → 663 * ((8 * B + 11) / 5) < 50 * (w + 2) ^ 4 ∨ 17343 * ((8 * B + 11) / 5) < 10 * (w + 2) ^ 5 ∨ 10600 * ((8 * B + 11) / 5) ^ 2 < (w + 2) ^ 9 ∨ 1170320 * ((8 * B + 11) / 5) ^ 4 < (w + 2) ^ 17 ∨ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8 < (w + 2) ^ 39 → s1 ≤ s2 → s2 ≤ s3 → s3 ≤ s4 → s4 ≤ s5 → s5 ≤ s6 → s6 ≤ s7 → s7 ≤ s8 → k0 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → k4 ≤ k5 → k5 ≤ k6 → k6 ≤ k7 → k7 ≤ k8 → 3 ^ k0 ≤ 43 ^ m → 3 ^ k1 ≤ (10 * s1 ^ 2 + 1) ^ m → 3 ^ k2 ≤ (10 * s2 ^ 2 + 1) ^ m → 3 ^ k3 ≤ (10 * s3 ^ 2 + 1) ^ m → 3 ^ k4 ≤ (10 * s4 ^ 2 + 1) ^ m → 3 ^ k5 ≤ (10 * s5 ^ 2 + 1) ^ m → 3 ^ k6 ≤ (10 * s6 ^ 2 + 1) ^ m → 3 ^ k7 ≤ (10 * s7 ^ 2 + 1) ^ m → 3 ^ k8 ≤ (10 * s8 ^ 2 + 1) ^ m → (∑ ℓ ∈ L, if ℓ ≤ 10 * s1 ^ 2 then k0 else if ℓ ≤ 10 * s2 ^ 2 then k1 else if ℓ ≤ 10 * s3 ^ 2 then k2 else if ℓ ≤ 10 * s4 ^ 2 then k3 else if ℓ ≤ 10 * s5 ^ 2 then k4 else if ℓ ≤ 10 * s6 ^ 2 then k5 else if ℓ ≤ 10 * s7 ^ 2 then k6 else if ℓ ≤ 10 * s8 ^ 2 then k7 else k8) ≤ m * B ∧ k8 * L.card ≤ m * B + (k1 - k0) * F s1 + (k2 - k1) * F s2 + (k3 - k2) * F s3 + (k4 - k3) * F s4 + (k5 - k4) * F s5 + (k6 - k5) * F s6 + (k7 - k6) * F s7 + (k8 - k7) * F s8)) := by
  intro t B L ht hmax hL
  have hmem: ∀ ℓ ∈ L,Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ∣2^(6*t-1)+1:= by
    intro ℓ hℓ
    rw [hL] at hℓ
    have h:=Finset.mem_filter.mp hℓ
    have hdvd:=(Nat.mem_divisors.mp h.1).1
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,hdvd⟩
  have zq37: (∏ ℓ ∈ L,ℓ)∣2^(6*t-1)+1:= Finset.prod_primes_dvd (2^(6*t-1)+1) (fun ℓ hℓ=>(hmem ℓ hℓ).1.prime) (fun ℓ hℓ=>(hmem ℓ hℓ).2.2.2)
  have hNle: 2^(6*t-1)+1≤3^(B+1)+1:= by
    have h2: 2^(6*t-1)*2=2^(6*t):= by
      rw [← pow_succ]
      congr 1
      omega
    omega
  have zq17: ∀ s: Finset ℕ,∀ c: ℕ,(∀ ℓ ∈ s,c ≤ ℓ) → c^s.card ≤ ∏ ℓ ∈ s,ℓ:=by
    intro s
    induction s using Finset.induction with
    | empty=>intro c _; simp
    | insert a s ha ih =>
        intro c hc
        rw [Finset.card_insert_of_notMem ha,pow_succ',Finset.prod_insert ha]
        exact Nat.mul_le_mul (hc a (Finset.mem_insert_self a s)) (ih c (fun ℓ hℓ=>hc ℓ (Finset.mem_insert_of_mem hℓ)))
  have hst: ∀ ℓ ∈ L,43 ≤ ℓ∧(ℓ % 24=1 ∨ ℓ % 24=11 ∨ ℓ % 24=17 ∨ ℓ % 24=19) ∧ ∃ d: ℕ,7 ≤ d ∧ d∣6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ∣2^d+1∧2*d ∣ ℓ-1∧2*d+1 ≤ ℓ:=EBSt t L ht hmem
  have hgroup: ∀ d: ℕ,∀ S: Finset ℕ,0 < d → Odd d → ¬ 3 ∣ d → S ⊆ L→(∀ ℓ ∈ S,ℓ∣2^d+1∧2*d ∣ ℓ-1)→(∏ ℓ ∈ S,ℓ)∣2^d+1∧43^S.card≤2^d+1∧(2*d+1)^S.card≤2^d+1∧(d≤10 → S.card≤1)∧(d≤16 → S.card≤2)∧(d≤21 → S.card≤3)∧(d≤27 → S.card≤4)∧(∀ Y: ℕ,(∀ ℓ ∈ S,ℓ ≤ Y) → S.card ≤ Y/(2*d))∧(529*d^2*S.card^2)^S.card≤81*2^(2*d+7*S.card+2):= EBGp t L hmem hst
  have hex: ∀ ℓ: ℕ,∃ d: ℕ,ℓ ∈ L→7 ≤ d ∧ d∣6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d ∧ ℓ∣2^d+1∧2*d ∣ ℓ-1:= by
    intro ℓ
    by_cases hℓ: ℓ ∈ L
    · obtain ⟨-,-,d,hd7,hdvd,hd3,hdodd,hℓd,h2d,-⟩:=hst ℓ hℓ
      exact ⟨d,fun _=>⟨hd7,hdvd,hd3,hdodd,hℓd,h2d⟩⟩
    · exact ⟨7,fun h=>(hℓ h).elim⟩
  choose f hf using hex
  set D: Finset ℕ:=(6*t-1).divisors.filter (fun d=>7 ≤ d ∧ ¬ 3 ∣ d ∧ Odd d) with hD
  have hfD: ∀ ℓ ∈ L,f ℓ ∈ D ∧ ℓ∣2^(f ℓ)+1∧2*f ℓ ∣ ℓ-1:= by
    intro ℓ hℓ
    obtain ⟨hd7,hdvd,hd3,hdodd,hℓd,h2d⟩:=hf ℓ hℓ
    refine ⟨?_,hℓd,h2d⟩
    rw [hD,Finset.mem_filter]
    exact ⟨Nat.mem_divisors.mpr ⟨hdvd,by omega⟩,hd7,hd3,hdodd⟩
  have hDp: ∀ d ∈ D,7 ≤ d ∧ d∣6*t-1 ∧ ¬ 3 ∣ d ∧ Odd d:=by
    intro d hd
    rw [hD,Finset.mem_filter] at hd
    exact ⟨hd.2.1,(Nat.mem_divisors.mp hd.1).1,hd.2.2.1,hd.2.2.2⟩
  have hfb: ∀ Y: ℕ,∀ d ∈ D,10*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card^2 ≤ Y∧((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ min (Y/(2*d)) (Nat.sqrt (Y/10))∧27*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤5*d+4∧65*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤12*d+11∧7*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ d+6∧15*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+17∧8*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card ≤ d+13∧(483 ≤ d→29*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(1031 ≤ d→33*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(2184 ≤ d→37*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(4599 ≤ d→41*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(9636 ≤ d→45*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(20109 ≤ d→49*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(41828 ≤ d→53*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(86755 ≤ d→57*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(179495 ≤ d→61*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1)∧(370574 ≤ d→65*((L.filter (fun ℓ=>ℓ ≤ Y)).filter (fun ℓ=>f ℓ = d)).card≤2*d+1):= EBFb L D f hgroup hfD (fun d hd=>(hDp d hd).1) (fun d hd=>by
        obtain ⟨-,-,hd3,hdodd⟩:=hDp d hd
        have hmod2: d % 2=1:= Nat.odd_iff.mp hdodd
        have hmod3: d % 3 ≠ 0:= by
          intro hcon
          exact hd3 (Nat.dvd_of_mod_eq_zero hcon)
        omega)
  have hlarge: ∀ Y: ℕ,(Y+1)^(L.filter (fun ℓ=>Y < ℓ)).card≤3^B:=EBLg t B L ht hmem zq37 hNle zq17
  have h6t: 6*t-1≤2*B+2:= by
    by_contra hcon
    push_neg at hcon
    have hle: 2^(2*B+4)≤2^(6*t):= Nat.pow_le_pow_right (by norm_num) (by omega)
    have h16: 2^(2*B+4)=16*4^B:=by
      calc 2^(2*B+4)=2^4*2^(2*B):= by
            rw [show 2*B+4=4+2*B by ring,pow_add]
        _ = 16*4^B:=by
            rw [pow_mul]
            norm_num
    have h34: 3^B≤4^B:=Nat.pow_le_pow_left (by norm_num) B
    have hR: 2*3^(B+1)+1=6*3^B+1:= by
      rw [pow_succ]
      ring
    have h3pos: 1≤3^B:=Nat.one_le_pow B 3 (by norm_num)
    omega
  have h6t5: 5*(6*t-1)≤8*B+11:= by
    have h23: 2^(6*t)≤3^(B+2):= by
      have h1: 1≤3^(B+1):= Nat.one_le_pow (B+1) 3 (by norm_num)
      have h2: 3^(B+2)=3*3^(B+1):= by
        rw [show B+2=(B+1)+1 by ring,pow_succ]
        ring
      omega
    have h30: 30*t≤8*(B+2):= by
      by_contra hcon
      push_neg at hcon
      have hpow5: (2^(6*t))^5≤(3^(B+2))^5:= Nat.pow_le_pow_left h23 5
      have he1: (2^(6*t))^5=2^(30*t):= by
        rw [← pow_mul]
        congr 1
        ring
      have he2: (3^(B+2))^5=3^(5*(B+2)):= by
        rw [← pow_mul]
        congr 1
        ring
      have hgt: 3^(5*(B+2))<2^(30*t):= by
        calc 3^(5*(B+2))=243^(B+2):= by
              rw [show (243: ℕ)=3^5 by norm_num,← pow_mul]
          _<256^(B+2):= Nat.pow_lt_pow_left (by norm_num) (by omega)
          _ = 2^(8*(B+2)):= by
              rw [show (256: ℕ)=2^8 by norm_num,← pow_mul]
          _<2^(30*t):= Nat.pow_lt_pow_right (by norm_num) hcon
      omega
    omega
  have zq27: ∀ d ∈ D,d % 6=1 ∨ d % 6=5:= by
    intro d hd
    obtain ⟨-,-,hd3,hdodd⟩:=hDp d hd
    have hmod2: d % 2=1:= Nat.odd_iff.mp hdodd
    have hmod3: d % 3 ≠ 0:= by
      intro hcon
      exact hd3 (Nat.dvd_of_mod_eq_zero hcon)
    omega
  have hcounts:=EBCt D (fun d hd=>(hDp d hd).1) zq27
  have zq1:= hcounts.2
  have zq23:= EBDT t B D ht hDp zq1 h6t5
  have zq43: D.card≤2*(Nat.sqrt (6*t-1)/3)+1:= zq23.1
  have zq13:= EBMS L D f hfD (fun Y d hd=>⟨(hfb Y d hd).2.1,(hfb Y d hd).2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
  have hnle: 6*t-1≤(8*B+11)/5:= by
    rw [Nat.le_div_iff_mul_le (by norm_num: 0<5)]
    omega
  have hnot2: ¬ 2∣6*t-1:= by
    rintro ⟨q,hq⟩
    omega
  have hnot3: ¬ 3∣6*t-1:= by
    rintro ⟨q,hq⟩
    omega
  have zq67: D.card+1≤(6*t-1).divisors.card:=by
    have hsub: D ⊆ (6*t-1).divisors:=by
      rw [hD]
      exact Finset.filter_subset _ _
    have h1mem: 1 ∈ (6*t-1).divisors:=Nat.one_mem_divisors.mpr (by omega)
    have h1not: 1 ∉ D:=by
      intro h
      have h7:= (hDp 1 h).1
      omega
    have hle:=Finset.card_le_card (Finset.insert_subset h1mem hsub)
    rwa [Finset.card_insert_of_notMem h1not] at hle
  have zqpack:= EBTDC B t D.card ht zq67 hnot2 hnot3 h6t5
  have zq34:= zqpack.1
  have zq35:= zqpack.2.1
  have zq36:= zqpack.2.2.1
  have zq38:= zqpack.2.2.2.1
  have zq39:= zqpack.2.2.2.2
  have zq52:= fun w hw=>EBWB B w D.card zq34 zq35 zq36 zq38 zq39 hw
  have h3dvd: 3∣2^(6*t-1)+1:= by
    have hexp: 6*t-1=2*(3*t-1)+1:= by omega
    have hpow: 2^(6*t-1)=2*4^(3*t-1):= by
      rw [hexp,pow_succ,pow_mul]
      ring
    have hmod: 4^(3*t-1) % 3=1:= by
      rw [Nat.pow_mod]
      norm_num
    rw [hpow]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hcop: Nat.Coprime 3 (∏ ℓ ∈ L,ℓ):= by
    rw [Nat.coprime_prod_right_iff]
    intro ℓ hℓ
    have hprime: Nat.Prime ℓ:=(hmem ℓ hℓ).1
    have hne: ℓ ≠ 3:= (hmem ℓ hℓ).2.1
    rw [Nat.Prime.coprime_iff_not_dvd (by norm_num: Nat.Prime 3)]
    intro hdvd
    rcases hprime.eq_one_or_self_of_dvd 3 hdvd with h | h
    · omega
    · exact hne h.symm
  have h3prod: 3*(∏ ℓ ∈ L,ℓ)∣2^(6*t-1)+1:= Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3dvd zq37
  have hpl: (∏ ℓ ∈ L,ℓ)≤3^B:=by
    have hle: 3*(∏ ℓ ∈ L,ℓ)≤3^(B+1)+1:= le_trans (Nat.le_of_dvd (by positivity) h3prod) hNle
    have h3pow: 3^(B+1)=3*3^B:=by
      rw [pow_succ]
      ring
    omega
  have hlg: ∀ a: ℕ,0 < a→∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ a*s)).card≤(8*B+11)/(15*a*s)+1:= by
    intro a ha s hs
    have h1:= EBDl t D (a*s) ht (Nat.mul_pos ha hs) hDp
    have h2: (6*t-1)/(a*s)/3≤(8*B+11)/(15*a*s):= by
      have hdiv: (6*t-1)/(a*s)/3=(6*t-1)/(3*(a*s)):= by
        rw [Nat.div_div_eq_div_mul]
        congr 1
        ring
      rw [hdiv,Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by norm_num) ha) hs)]
      calc (6*t-1)/(3*(a*s))*(15*a*s)=5*((6*t-1)/(3*(a*s))*(3*(a*s))):= by ring
        _ ≤5*(6*t-1):= Nat.mul_le_mul_left 5 (Nat.div_mul_le_self (6*t-1) (3*(a*s)))
        _ ≤8*B+11:= h6t5
    omega
  have hd5: ∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 5*s)).card≤(8*B+11)/(75*s)+1:= hlg 5 (by norm_num)
  have hd7: ∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 7*s)).card≤(8*B+11)/(105*s)+1:= hlg 7 (by norm_num)
  have hd10: ∀ s: ℕ,0 < s→(D.filter (fun d=>¬ d ≤ 10*s)).card≤(8*B+11)/(150*s)+1:= hlg 10 (by norm_num)
  have zq25:= EBSP B L D zq13 zq52 hd5 hd7 hd10 hpl (fun ℓ hℓ=>(hst ℓ hℓ).1)
  have zq3: (∀ w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ, ∀ F : ℕ → ℕ, (∀ s : ℕ, F s = (w-min w ((8*B+11)/(75*s)+1))*min (min ((5*s+6)/7) (min (max ((2*(5*s)+1)/29) 61) (min (max ((2*(5*s)+1)/33) 71) (min (max ((2*(5*s)+1)/37) 132) (min (max ((2*(5*s)+1)/41) 248) (min (max ((2*(5*s)+1)/45) 470) (min (max ((2*(5*s)+1)/49) 893) (min (max ((2*(5*s)+1)/53) 1707) (min (max ((2*(5*s)+1)/57) 3273) (min (max ((2*(5*s)+1)/61) 6298) (max ((2*(5*s)+1)/65) 12149))))))))))) (min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (min ((7*s+6)/7) (min (max ((2*(7*s)+1)/29) 61) (min (max ((2*(7*s)+1)/33) 71) (min (max ((2*(7*s)+1)/37) 132) (min (max ((2*(7*s)+1)/41) 248) (min (max ((2*(7*s)+1)/45) 470) (min (max ((2*(7*s)+1)/49) 893) (min (max ((2*(7*s)+1)/53) 1707) (min (max ((2*(7*s)+1)/57) 3273) (min (max ((2*(7*s)+1)/61) 6298) (max ((2*(7*s)+1)/65) 12149))))))))))) (min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (min ((10*s+6)/7) (min (max ((2*(10*s)+1)/29) 61) (min (max ((2*(10*s)+1)/33) 71) (min (max ((2*(10*s)+1)/37) 132) (min (max ((2*(10*s)+1)/41) 248) (min (max ((2*(10*s)+1)/45) 470) (min (max ((2*(10*s)+1)/49) 893) (min (max ((2*(10*s)+1)/53) 1707) (min (max ((2*(10*s)+1)/57) 3273) (min (max ((2*(10*s)+1)/61) 6298) (max ((2*(10*s)+1)/65) 12149))))))))))) (min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))+min w ((8*B+11)/(150*s)+1)*(min (Nat.sqrt (5*s^2/8)+2) (min (max 61 (Nat.sqrt (10*s^2/29)+1)) (min (max 71 (Nat.sqrt (10*s^2/33)+1)) (min (max 132 (Nat.sqrt (10*s^2/37)+1)) (min (max 248 (Nat.sqrt (10*s^2/41)+1)) (min (max 470 (Nat.sqrt (10*s^2/45)+1)) (min (max 893 (Nat.sqrt (10*s^2/49)+1)) (min (max 1707 (Nat.sqrt (10*s^2/53)+1)) (min (max 3273 (Nat.sqrt (10*s^2/57)+1)) (min (max 6298 (Nat.sqrt (10*s^2/61)+1)) (max 12149 (Nat.sqrt (10*s^2/65)+1))))))))))))) → 663 * ((8 * B + 11) / 5) < 50 * (w + 2) ^ 4 ∨ 17343 * ((8 * B + 11) / 5) < 10 * (w + 2) ^ 5 ∨ 10600 * ((8 * B + 11) / 5) ^ 2 < (w + 2) ^ 9 ∨ 1170320 * ((8 * B + 11) / 5) ^ 4 < (w + 2) ^ 17 ∨ 110172446671147734642461 * ((8 * B + 11) / 5) ^ 8 < (w + 2) ^ 39 → s1 ≤ s2 → s2 ≤ s3 → s3 ≤ s4 → s4 ≤ s5 → s5 ≤ s6 → s6 ≤ s7 → s7 ≤ s8 → k0 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → k4 ≤ k5 → k5 ≤ k6 → k6 ≤ k7 → k7 ≤ k8 → 3 ^ k0 ≤ 43 ^ m → 3 ^ k1 ≤ (10 * s1 ^ 2 + 1) ^ m → 3 ^ k2 ≤ (10 * s2 ^ 2 + 1) ^ m → 3 ^ k3 ≤ (10 * s3 ^ 2 + 1) ^ m → 3 ^ k4 ≤ (10 * s4 ^ 2 + 1) ^ m → 3 ^ k5 ≤ (10 * s5 ^ 2 + 1) ^ m → 3 ^ k6 ≤ (10 * s6 ^ 2 + 1) ^ m → 3 ^ k7 ≤ (10 * s7 ^ 2 + 1) ^ m → 3 ^ k8 ≤ (10 * s8 ^ 2 + 1) ^ m → (∑ ℓ ∈ L, if ℓ ≤ 10 * s1 ^ 2 then k0 else if ℓ ≤ 10 * s2 ^ 2 then k1 else if ℓ ≤ 10 * s3 ^ 2 then k2 else if ℓ ≤ 10 * s4 ^ 2 then k3 else if ℓ ≤ 10 * s5 ^ 2 then k4 else if ℓ ≤ 10 * s6 ^ 2 then k5 else if ℓ ≤ 10 * s7 ^ 2 then k6 else if ℓ ≤ 10 * s8 ^ 2 then k7 else k8) ≤ m * B ∧ k8 * L.card ≤ m * B + (k1 - k0) * F s1 + (k2 - k1) * F s2 + (k3 - k2) * F s3 + (k4 - k3) * F s4 + (k5 - k4) * F s5 + (k6 - k5) * F s6 + (k7 - k6) * F s7 + (k8 - k7) * F s8):= by
    intro w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF hw hs12 hs23 hs34 hs45 hs56 hs67 hs78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
    have h:= zq25 w m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 hw hs12 hs23 hs34 hs45 hs56 hs67 hs78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
    have hE:= EBCapEq B w
    rw [hE s1,hE s2,hE s3,hE s4,hE s5,hE s6,hE s7,hE s8] at h
    rw [← hF s1,← hF s2,← hF s3,← hF s4,← hF s5,← hF s6,← hF s7,← hF s8] at h
    exact h
  refine ⟨hst,h6t,h6t5,hpl,fun Y=>⟨D,f,rfl,hfD,fun d hd=>(hfb Y d hd).1,hlarge Y,zq43,zq34,zq35,zq36,zq38,zq39,fun d hd=>(hfb Y d hd).2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,fun d hd=>(hfb Y d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,zq13 Y,zq3⟩⟩
