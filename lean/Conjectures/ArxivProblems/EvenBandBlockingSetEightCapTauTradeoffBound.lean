import Mathlib
import Conjectures.ArxivProblems.EvenBandBlockingSetModFiveSevenCapTradeoffBound
open Finset Nat
def capX (s sn sd rn rd C:ℕ):ℕ:=Nat.min (Nat.sqrt (sn*s^2/sd)+C) (Nat.min (Nat.max 61 (Nat.sqrt (rn*s^2/(rd*29))+C)) (Nat.min (Nat.max 71 (Nat.sqrt (rn*s^2/(rd*33))+C)) (Nat.min (Nat.max 132 (Nat.sqrt (rn*s^2/(rd*37))+C)) (Nat.min (Nat.max 248 (Nat.sqrt (rn*s^2/(rd*41))+C)) (Nat.min (Nat.max 470 (Nat.sqrt (rn*s^2/(rd*45))+C)) (Nat.min (Nat.max 893 (Nat.sqrt (rn*s^2/(rd*49))+C)) (Nat.min (Nat.max 1707 (Nat.sqrt (rn*s^2/(rd*53))+C)) (Nat.min (Nat.max 3273 (Nat.sqrt (rn*s^2/(rd*57))+C)) (Nat.min (Nat.max 6298 (Nat.sqrt (rn*s^2/(rd*61))+C)) (Nat.min (Nat.max 12149 (Nat.sqrt (rn*s^2/(rd*65))+C)) (Nat.min (Nat.max 23495 (Nat.sqrt (rn*s^2/(rd*69))+C)) (Nat.min (Nat.max 45532 (Nat.sqrt (rn*s^2/(rd*73))+C)) (Nat.max 181337 (Nat.sqrt (rn*s^2/(rd*81))+C))))))))))))))
def smallX (s a:ℕ):ℕ:=min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (min (max ((2*(a*s)+1)/65) 12149) (min (max ((2*(a*s)+1)/69) 23495) (min (max ((2*(a*s)+1)/73) 45532) (max ((2*(a*s)+1)/81) 181337)))))))))))))
def RC5711 (s:ℕ):ℕ:=capX s 80 539 160 77 5
def RC711 (s:ℕ):ℕ:=capX s 100 539 200 77 3
def RC511 (s:ℕ):ℕ:=capX s 40 231 80 33 3
def RC11 (s:ℕ):ℕ:=capX s 50 231 100 33 3
def TD8 (s d:ℕ):ℕ:=min (TD57 s d) (if 11∣d then TD57 s d else if 5∣d then (if 7∣d then min (5*(10*s^2)/(33*d)+3) (Nat.sqrt (5*(10*s^2)/231)+3) else min (10*(10*s^2)/(77*d)+4) (Nat.sqrt (10*(10*s^2)/539)+3)) else if 7∣d then min (4*(10*s^2)/(33*d)+4) (Nat.sqrt (4*(10*s^2)/231)+3) else min (8*(10*s^2)/(77*d)+6) (Nat.sqrt (8*(10*s^2)/539)+5))
def RP8 (B w w5 w7 w11 w35 w55 w77 w385 s:ℕ):ℕ:=(w-min w ((8*B+11)/(75*s)+1))*min (SM 5 s) (RC5711 s)+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (SM 7 s) (RC5711 s)+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (SM 10 s) (RC5711 s)+min w ((8*B+11)/(150*s)+1)*(RC5711 s)+w5*(RC711 s-RC5711 s)+w7*(RC511 s-RC5711 s)+w11*(RC57 s-RC5711 s)+w35*(RC11 s+RC5711 s-RC711 s-RC511 s)+w55*(RC7S s+RC5711 s-RC711 s-RC57 s)+w77*(RC5S s+RC5711 s-RC511 s-RC57 s)+w385*(RC s-RC5S s-RC7S s-RC11 s+RC57 s+RC511 s+RC711 s-RC5711 s)
theorem capEq57:∀s:ℕ,RC57 s=capX s 8 49 16 7 3:=by intro s;unfold RC57 capX;repeat congr 1
theorem capEq7S:∀s:ℕ,RC7S s=capX s 10 49 20 7 2:=by intro s;unfold RC7S capX;repeat congr 1
theorem capEq5S:∀s:ℕ,RC5S s=capX s 4 21 8 3 2:=by intro s;unfold RC5S capX;repeat congr 1
theorem capEqE:∀s:ℕ,RC s=capX s 5 21 10 3 5:=by intro s;unfold RC capX;repeat congr 1
theorem smallEq5:∀s:ℕ,SM 5 s=smallX s 5:=by intro s;unfold SM smallX;congr <;> norm_num
theorem smallEq7:∀s:ℕ,SM 7 s=smallX s 7:=by intro s;unfold SM smallX;congr <;> norm_num
theorem smallEq10:∀s:ℕ,SM 10 s=smallX s 10:=by intro s;unfold SM smallX;congr <;> norm_num
theorem dvdMulX:∀a b d:ℕ,a*b∣d→a∣d:=fun a b d h=>dvd_trans ⟨b,rfl⟩ h
theorem mulDvdX:∀a b d:ℕ,Nat.Coprime a b→a∣d→b∣d→a*b∣d:=fun a b d hc ha hb=>hc.mul_dvd_of_dvd_of_dvd ha hb
theorem TD8leTD57:∀s d:ℕ,TD8 s d≤TD57 s d:=fun s d=>min_le_left _ _
theorem Rung5711:∀(s d u q c:ℕ),1≤q→8≤c →
   u≤ 8*(10*s^2)/(77*d)+6 →
   u≤ max ((2*d+1)/q) c→u≤ max c (Nat.sqrt (160*s^2/(77*q))+5):=by
 intro s d u q c hq hc hsp hr
 by_cases hcu:u≤c
 · exact le_max_of_le_left hcu
 have hqd:u≤(2*d+1)/q:=by
   rcases le_max_iff.mp hr with h|h
   · exact h
   · omega
 obtain ⟨n,hn⟩:∃n,u=5+n:=⟨u-5,by omega⟩
 subst hn
 have hdpos:0< d:=by
   by_contra h
   interval_cases d
   simp at hsp
   omega
 have h1:(n-1)*(77*d)≤ 80*s^2:=by
   have hle:n-1≤ 8*(10*s^2)/(77*d):=by omega
   have e:8*(10*s^2)=80*s^2:=by ring
   rw [e] at hle
   exact (Nat.le_div_iff_mul_le (by omega:0< 77*d)).mp hle
 have hqd2:(5+n)*q≤ 2*d+1:=
   (Nat.le_div_iff_mul_le (by omega:0< q)).mp hqd
 have hqd3:(n+4)*q≤ 2*d:=by
   have e:(5+n)*q=(n+4)*q+q:=by ring
   omega
 have h3:=Nat.mul_le_mul_left ((n-1)*77) hqd3
 obtain ⟨m,hm⟩:∃m,n=m+2:=⟨n-2,by omega⟩
 subst hm
 have hkey:77*q*((m+2)*(m+2))≤ 160*s^2:=by
   rw [show m+2-1=m+1 from rfl] at h1 h3
   have hqm:m≤q*m:=Nat.le_mul_of_pos_left m hq
   ring_nf at h1 h3 ⊢
   nlinarith [h1,h3,hq,hqm]
 have h8:(m+2)*(m+2)≤ 160*s^2/(77*q):=by
   rw [Nat.le_div_iff_mul_le (by omega:0< 77*q)]
   nlinarith [hkey]
 have h9:m+2≤Nat.sqrt (160*s^2/(77*q)):=by
   rw [Nat.le_sqrt]
   exact h8
 exact le_max_of_le_right (by omega)
theorem Rung711:∀(s d u q c:ℕ),1≤q→8≤c →
   u≤ 10*(10*s^2)/(77*d)+4 →
   u≤ max ((2*d+1)/q) c→u≤ max c (Nat.sqrt (200*s^2/(77*q))+3):=by
 intro s d u q c hq hc hsp hr
 by_cases hcu:u≤c
 · exact le_max_of_le_left hcu
 have hqd:u≤(2*d+1)/q:=by
   rcases le_max_iff.mp hr with h|h
   · exact h
   · omega
 obtain ⟨n,hn⟩:∃n,u=3+n:=⟨u-3,by omega⟩
 subst hn
 have hdpos:0< d:=by
   by_contra h
   interval_cases d
   simp at hsp
   omega
 have h1:(n-1)*(77*d)≤ 100*s^2:=by
   have hle:n-1≤ 10*(10*s^2)/(77*d):=by omega
   have e:10*(10*s^2)=100*s^2:=by ring
   rw [e] at hle
   exact (Nat.le_div_iff_mul_le (by omega:0< 77*d)).mp hle
 have hqd2:(3+n)*q≤ 2*d+1:=
   (Nat.le_div_iff_mul_le (by omega:0< q)).mp hqd
 have hqd3:(n+2)*q≤ 2*d:=by
   have e:(3+n)*q=(n+2)*q+q:=by ring
   omega
 have h3:=Nat.mul_le_mul_left ((n-1)*77) hqd3
 obtain ⟨m,hm⟩:∃m,n=m+2:=⟨n-2,by omega⟩
 subst hm
 have hkey:77*q*((m+2)*(m+2))≤ 200*s^2:=by
   rw [show m+2-1=m+1 from rfl] at h1 h3
   have hqm:m≤q*m:=Nat.le_mul_of_pos_left m hq
   ring_nf at h1 h3 ⊢
   nlinarith [h1,h3,hq,hqm]
 have h8:(m+2)*(m+2)≤ 200*s^2/(77*q):=by
   rw [Nat.le_div_iff_mul_le (by omega:0< 77*q)]
   nlinarith [hkey]
 have h9:m+2≤Nat.sqrt (200*s^2/(77*q)):=by
   rw [Nat.le_sqrt]
   exact h8
 exact le_max_of_le_right (by omega)
theorem Rung511:∀(s d u q c:ℕ),1≤q→8≤c →
   u≤ 4*(10*s^2)/(33*d)+4 →
   u≤ max ((2*d+1)/q) c→u≤ max c (Nat.sqrt (80*s^2/(33*q))+3):=by
 intro s d u q c hq hc hsp hr
 by_cases hcu:u≤c
 · exact le_max_of_le_left hcu
 have hqd:u≤(2*d+1)/q:=by
   rcases le_max_iff.mp hr with h|h
   · exact h
   · omega
 obtain ⟨n,hn⟩:∃n,u=3+n:=⟨u-3,by omega⟩
 subst hn
 have hdpos:0< d:=by
   by_contra h
   interval_cases d
   simp at hsp
   omega
 have h1:(n-1)*(33*d)≤ 40*s^2:=by
   have hle:n-1≤ 4*(10*s^2)/(33*d):=by omega
   have e:4*(10*s^2)=40*s^2:=by ring
   rw [e] at hle
   exact (Nat.le_div_iff_mul_le (by omega:0< 33*d)).mp hle
 have hqd2:(3+n)*q≤ 2*d+1:=
   (Nat.le_div_iff_mul_le (by omega:0< q)).mp hqd
 have hqd3:(n+2)*q≤ 2*d:=by
   have e:(3+n)*q=(n+2)*q+q:=by ring
   omega
 have h3:=Nat.mul_le_mul_left ((n-1)*33) hqd3
 obtain ⟨m,hm⟩:∃m,n=m+2:=⟨n-2,by omega⟩
 subst hm
 have hkey:33*q*((m+2)*(m+2))≤ 80*s^2:=by
   rw [show m+2-1=m+1 from rfl] at h1 h3
   have hqm:m≤q*m:=Nat.le_mul_of_pos_left m hq
   ring_nf at h1 h3 ⊢
   nlinarith [h1,h3,hq,hqm]
 have h8:(m+2)*(m+2)≤ 80*s^2/(33*q):=by
   rw [Nat.le_div_iff_mul_le (by omega:0< 33*q)]
   nlinarith [hkey]
 have h9:m+2≤Nat.sqrt (80*s^2/(33*q)):=by
   rw [Nat.le_sqrt]
   exact h8
 exact le_max_of_le_right (by omega)
theorem Rung11:∀(s d u q c:ℕ),1≤q→8≤c →
   u≤ 5*(10*s^2)/(33*d)+3 →
   u≤ max ((2*d+1)/q) c→u≤ max c (Nat.sqrt (100*s^2/(33*q))+3):=by
 intro s d u q c hq hc hsp hr
 by_cases hcu:u≤c
 · exact le_max_of_le_left hcu
 have hqd:u≤(2*d+1)/q:=by
   rcases le_max_iff.mp hr with h|h
   · exact h
   · omega
 obtain ⟨n,hn⟩:∃n,u=3+n:=⟨u-3,by omega⟩
 subst hn
 have hdpos:0< d:=by
   by_contra h
   interval_cases d
   simp at hsp
   omega
 have h1:n*(33*d)≤ 50*s^2:=by
   have hle:n≤ 5*(10*s^2)/(33*d):=by omega
   have e:5*(10*s^2)=50*s^2:=by ring
   rw [e] at hle
   exact (Nat.le_div_iff_mul_le (by omega:0< 33*d)).mp hle
 have hqd2:(3+n)*q≤ 2*d+1:=
   (Nat.le_div_iff_mul_le (by omega:0< q)).mp hqd
 have h3:=Nat.mul_le_mul_left (n*33) (show (3+n)*q-1≤ 2*d by omega)
 have hkey:33*q*(n*n)≤ 100*s^2:=by
   nlinarith [h1,h3,hq,hc]
 have h8:n*n≤ 100*s^2/(33*q):=by
   rw [Nat.le_div_iff_mul_le (by omega:0< 33*q)]
   nlinarith [hkey]
 have h9:n≤Nat.sqrt (100*s^2/(33*q)):=by
   rw [Nat.le_sqrt]
   exact h8
 exact le_max_of_le_right (by omega)
theorem RTC5711:∀s d u:ℕ,u≤ 8*(10*s^2)/(77*d)+6 →
   u≤Nat.sqrt (80*s^2/539)+5→u≤ max ((2*d+1)/29) 61→u≤ max ((2*d+1)/33) 71→u≤ max ((2*d+1)/37) 132→u≤ max ((2*d+1)/41) 248→u≤ max ((2*d+1)/45) 470→u≤ max ((2*d+1)/49) 893→u≤ max ((2*d+1)/53) 1707→u≤ max ((2*d+1)/57) 3273→u≤ max ((2*d+1)/61) 6298→u≤ max ((2*d+1)/65) 12149→u≤ max ((2*d+1)/69) 23495→u≤ max ((2*d+1)/73) 45532→u≤ max ((2*d+1)/81) 181337 →
   u≤RC5711 s:=by
 intro s d u hsp hslope h29 h33 h37 h41 h45 h49 h53 h57 h61 h65 h69 h73 h81
 unfold RC5711 capX
 exact le_min hslope (le_min (Rung5711 s d u 29 61 (by norm_num) (by norm_num) hsp h29) (le_min (Rung5711 s d u 33 71 (by norm_num) (by norm_num) hsp h33) (le_min (Rung5711 s d u 37 132 (by norm_num) (by norm_num) hsp h37) (le_min (Rung5711 s d u 41 248 (by norm_num) (by norm_num) hsp h41) (le_min (Rung5711 s d u 45 470 (by norm_num) (by norm_num) hsp h45) (le_min (Rung5711 s d u 49 893 (by norm_num) (by norm_num) hsp h49) (le_min (Rung5711 s d u 53 1707 (by norm_num) (by norm_num) hsp h53) (le_min (Rung5711 s d u 57 3273 (by norm_num) (by norm_num) hsp h57) (le_min (Rung5711 s d u 61 6298 (by norm_num) (by norm_num) hsp h61) (le_min (Rung5711 s d u 65 12149 (by norm_num) (by norm_num) hsp h65) (le_min (Rung5711 s d u 69 23495 (by norm_num) (by norm_num) hsp h69) (le_min (Rung5711 s d u 73 45532 (by norm_num) (by norm_num) hsp h73) (Rung5711 s d u 81 181337 (by norm_num) (by norm_num) hsp h81)))))))))))))
theorem RTC711:∀s d u:ℕ,u≤ 10*(10*s^2)/(77*d)+4 →
   u≤Nat.sqrt (100*s^2/539)+3→u≤ max ((2*d+1)/29) 61→u≤ max ((2*d+1)/33) 71→u≤ max ((2*d+1)/37) 132→u≤ max ((2*d+1)/41) 248→u≤ max ((2*d+1)/45) 470→u≤ max ((2*d+1)/49) 893→u≤ max ((2*d+1)/53) 1707→u≤ max ((2*d+1)/57) 3273→u≤ max ((2*d+1)/61) 6298→u≤ max ((2*d+1)/65) 12149→u≤ max ((2*d+1)/69) 23495→u≤ max ((2*d+1)/73) 45532→u≤ max ((2*d+1)/81) 181337 →
   u≤RC711 s:=by
 intro s d u hsp hslope h29 h33 h37 h41 h45 h49 h53 h57 h61 h65 h69 h73 h81
 unfold RC711 capX
 exact le_min hslope (le_min (Rung711 s d u 29 61 (by norm_num) (by norm_num) hsp h29) (le_min (Rung711 s d u 33 71 (by norm_num) (by norm_num) hsp h33) (le_min (Rung711 s d u 37 132 (by norm_num) (by norm_num) hsp h37) (le_min (Rung711 s d u 41 248 (by norm_num) (by norm_num) hsp h41) (le_min (Rung711 s d u 45 470 (by norm_num) (by norm_num) hsp h45) (le_min (Rung711 s d u 49 893 (by norm_num) (by norm_num) hsp h49) (le_min (Rung711 s d u 53 1707 (by norm_num) (by norm_num) hsp h53) (le_min (Rung711 s d u 57 3273 (by norm_num) (by norm_num) hsp h57) (le_min (Rung711 s d u 61 6298 (by norm_num) (by norm_num) hsp h61) (le_min (Rung711 s d u 65 12149 (by norm_num) (by norm_num) hsp h65) (le_min (Rung711 s d u 69 23495 (by norm_num) (by norm_num) hsp h69) (le_min (Rung711 s d u 73 45532 (by norm_num) (by norm_num) hsp h73) (Rung711 s d u 81 181337 (by norm_num) (by norm_num) hsp h81)))))))))))))
theorem RTC511:∀s d u:ℕ,u≤ 4*(10*s^2)/(33*d)+4 →
   u≤Nat.sqrt (40*s^2/231)+3→u≤ max ((2*d+1)/29) 61→u≤ max ((2*d+1)/33) 71→u≤ max ((2*d+1)/37) 132→u≤ max ((2*d+1)/41) 248→u≤ max ((2*d+1)/45) 470→u≤ max ((2*d+1)/49) 893→u≤ max ((2*d+1)/53) 1707→u≤ max ((2*d+1)/57) 3273→u≤ max ((2*d+1)/61) 6298→u≤ max ((2*d+1)/65) 12149→u≤ max ((2*d+1)/69) 23495→u≤ max ((2*d+1)/73) 45532→u≤ max ((2*d+1)/81) 181337 →
   u≤RC511 s:=by
 intro s d u hsp hslope h29 h33 h37 h41 h45 h49 h53 h57 h61 h65 h69 h73 h81
 unfold RC511 capX
 exact le_min hslope (le_min (Rung511 s d u 29 61 (by norm_num) (by norm_num) hsp h29) (le_min (Rung511 s d u 33 71 (by norm_num) (by norm_num) hsp h33) (le_min (Rung511 s d u 37 132 (by norm_num) (by norm_num) hsp h37) (le_min (Rung511 s d u 41 248 (by norm_num) (by norm_num) hsp h41) (le_min (Rung511 s d u 45 470 (by norm_num) (by norm_num) hsp h45) (le_min (Rung511 s d u 49 893 (by norm_num) (by norm_num) hsp h49) (le_min (Rung511 s d u 53 1707 (by norm_num) (by norm_num) hsp h53) (le_min (Rung511 s d u 57 3273 (by norm_num) (by norm_num) hsp h57) (le_min (Rung511 s d u 61 6298 (by norm_num) (by norm_num) hsp h61) (le_min (Rung511 s d u 65 12149 (by norm_num) (by norm_num) hsp h65) (le_min (Rung511 s d u 69 23495 (by norm_num) (by norm_num) hsp h69) (le_min (Rung511 s d u 73 45532 (by norm_num) (by norm_num) hsp h73) (Rung511 s d u 81 181337 (by norm_num) (by norm_num) hsp h81)))))))))))))
theorem RTC11:∀s d u:ℕ,u≤ 5*(10*s^2)/(33*d)+3 →
   u≤Nat.sqrt (50*s^2/231)+3→u≤ max ((2*d+1)/29) 61→u≤ max ((2*d+1)/33) 71→u≤ max ((2*d+1)/37) 132→u≤ max ((2*d+1)/41) 248→u≤ max ((2*d+1)/45) 470→u≤ max ((2*d+1)/49) 893→u≤ max ((2*d+1)/53) 1707→u≤ max ((2*d+1)/57) 3273→u≤ max ((2*d+1)/61) 6298→u≤ max ((2*d+1)/65) 12149→u≤ max ((2*d+1)/69) 23495→u≤ max ((2*d+1)/73) 45532→u≤ max ((2*d+1)/81) 181337 →
   u≤RC11 s:=by
 intro s d u hsp hslope h29 h33 h37 h41 h45 h49 h53 h57 h61 h65 h69 h73 h81
 unfold RC11 capX
 exact le_min hslope (le_min (Rung11 s d u 29 61 (by norm_num) (by norm_num) hsp h29) (le_min (Rung11 s d u 33 71 (by norm_num) (by norm_num) hsp h33) (le_min (Rung11 s d u 37 132 (by norm_num) (by norm_num) hsp h37) (le_min (Rung11 s d u 41 248 (by norm_num) (by norm_num) hsp h41) (le_min (Rung11 s d u 45 470 (by norm_num) (by norm_num) hsp h45) (le_min (Rung11 s d u 49 893 (by norm_num) (by norm_num) hsp h49) (le_min (Rung11 s d u 53 1707 (by norm_num) (by norm_num) hsp h53) (le_min (Rung11 s d u 57 3273 (by norm_num) (by norm_num) hsp h57) (le_min (Rung11 s d u 61 6298 (by norm_num) (by norm_num) hsp h61) (le_min (Rung11 s d u 65 12149 (by norm_num) (by norm_num) hsp h65) (le_min (Rung11 s d u 69 23495 (by norm_num) (by norm_num) hsp h69) (le_min (Rung11 s d u 73 45532 (by norm_num) (by norm_num) hsp h73) (Rung11 s d u 81 181337 (by norm_num) (by norm_num) hsp h81)))))))))))))
theorem RTrungs:∀s d:ℕ,RT s d≤ max ((2*d+1)/29) 61∧RT s d≤ max ((2*d+1)/33) 71∧RT s d≤ max ((2*d+1)/37) 132∧RT s d≤ max ((2*d+1)/41) 248∧RT s d≤ max ((2*d+1)/45) 470∧RT s d≤ max ((2*d+1)/49) 893∧RT s d≤ max ((2*d+1)/53) 1707∧RT s d≤ max ((2*d+1)/57) 3273∧RT s d≤ max ((2*d+1)/61) 6298∧RT s d≤ max ((2*d+1)/65) 12149∧RT s d≤ max ((2*d+1)/69) 23495∧RT s d≤ max ((2*d+1)/73) 45532∧RT s d≤ max ((2*d+1)/81) 181337:=by
 intro s d
 have hRT:RT s d=min (min (10*s^2/(6*d)+4) (Nat.sqrt (10*s^2/42)+5)) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))):=rfl
 rw [hRT]
 exact ⟨(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))))))))))))⟩
theorem RT5Srungs:∀s d:ℕ,RT5S s d≤ max ((2*d+1)/29) 61∧RT5S s d≤ max ((2*d+1)/33) 71∧RT5S s d≤ max ((2*d+1)/37) 132∧RT5S s d≤ max ((2*d+1)/41) 248∧RT5S s d≤ max ((2*d+1)/45) 470∧RT5S s d≤ max ((2*d+1)/49) 893∧RT5S s d≤ max ((2*d+1)/53) 1707∧RT5S s d≤ max ((2*d+1)/57) 3273∧RT5S s d≤ max ((2*d+1)/61) 6298∧RT5S s d≤ max ((2*d+1)/65) 12149∧RT5S s d≤ max ((2*d+1)/69) 23495∧RT5S s d≤ max ((2*d+1)/73) 45532∧RT5S s d≤ max ((2*d+1)/81) 181337:=by
 intro s d
 have hRT5:RT5S s d=min (min (10*s^2/(6*d)+4) (min (Nat.sqrt (10*s^2/42)+5) (min (2*(10*s^2)/(15*d)+2) (Nat.sqrt (2*(10*s^2)/105)+2)))) (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8) (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71) (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248) (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893) (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273) (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149) (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532) (max ((2*d+1)/81) 181337)))))))))))))))):=rfl
 rw [hRT5]
 exact ⟨(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))))))))))),(le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))))))))))))⟩
theorem TD57rungs:∀s d:ℕ,TD57 s d≤ max ((2*d+1)/29) 61∧TD57 s d≤ max ((2*d+1)/33) 71∧TD57 s d≤ max ((2*d+1)/37) 132∧TD57 s d≤ max ((2*d+1)/41) 248∧TD57 s d≤ max ((2*d+1)/45) 470∧TD57 s d≤ max ((2*d+1)/49) 893∧TD57 s d≤ max ((2*d+1)/53) 1707∧TD57 s d≤ max ((2*d+1)/57) 3273∧TD57 s d≤ max ((2*d+1)/61) 6298∧TD57 s d≤ max ((2*d+1)/65) 12149∧TD57 s d≤ max ((2*d+1)/69) 23495∧TD57 s d≤ max ((2*d+1)/73) 45532∧TD57 s d≤ max ((2*d+1)/81) 181337:=by
 intro s d
 by_cases h5:5∣d
 · by_cases h7:7∣d
   · have h:TD57 s d=RT s d:=by rw [TD57,if_pos h5,if_pos h7]
     rw [h];exact RTrungs s d
   · have hle:TD57 s d≤RT s d:=by
       rw [TD57,if_pos h5,if_neg h7]
       show RT7S s d≤RT s d
       exact min_le_left _ _
     exact ⟨le_trans hle (RTrungs s d).1,le_trans hle (RTrungs s d).2.1,le_trans hle (RTrungs s d).2.2.1,le_trans hle (RTrungs s d).2.2.2.1,le_trans hle (RTrungs s d).2.2.2.2.1,le_trans hle (RTrungs s d).2.2.2.2.2.1,le_trans hle (RTrungs s d).2.2.2.2.2.2.1,le_trans hle (RTrungs s d).2.2.2.2.2.2.2.1,le_trans hle (RTrungs s d).2.2.2.2.2.2.2.2.1,le_trans hle (RTrungs s d).2.2.2.2.2.2.2.2.2.1,le_trans hle (RTrungs s d).2.2.2.2.2.2.2.2.2.2.1,le_trans hle (RTrungs s d).2.2.2.2.2.2.2.2.2.2.2.1,le_trans hle (RTrungs s d).2.2.2.2.2.2.2.2.2.2.2.2⟩
 · by_cases h7:7∣d
   · have h:TD57 s d=RT5S s d:=by rw [TD57,if_neg h5,if_pos h7]
     rw [h];exact RT5Srungs s d
   · have hle:TD57 s d≤RT5S s d:=by
       rw [TD57,if_neg h5,if_neg h7]
       show RT57S s d≤RT5S s d
       exact min_le_left _ _
     exact ⟨le_trans hle (RT5Srungs s d).1,le_trans hle (RT5Srungs s d).2.1,le_trans hle (RT5Srungs s d).2.2.1,le_trans hle (RT5Srungs s d).2.2.2.1,le_trans hle (RT5Srungs s d).2.2.2.2.1,le_trans hle (RT5Srungs s d).2.2.2.2.2.1,le_trans hle (RT5Srungs s d).2.2.2.2.2.2.1,le_trans hle (RT5Srungs s d).2.2.2.2.2.2.2.1,le_trans hle (RT5Srungs s d).2.2.2.2.2.2.2.2.1,le_trans hle (RT5Srungs s d).2.2.2.2.2.2.2.2.2.1,le_trans hle (RT5Srungs s d).2.2.2.2.2.2.2.2.2.2.1,le_trans hle (RT5Srungs s d).2.2.2.2.2.2.2.2.2.2.2.1,le_trans hle (RT5Srungs s d).2.2.2.2.2.2.2.2.2.2.2.2⟩
theorem TD8le5711:∀s d:ℕ,¬ 5∣d→¬ 7∣d→¬ 11∣d→TD8 s d≤RC5711 s:=by
 intro s d h5 h7 h11
 unfold TD8
 rw [if_neg h11,if_neg h5,if_neg h7]
 apply RTC5711 s d _
 · exact le_trans (min_le_right (TD57 s d) _) (min_le_left _ _)
 · have h:min (TD57 s d) (min (8*(10*s^2)/(77*d)+6) (Nat.sqrt (8*(10*s^2)/539)+5))≤Nat.sqrt (8*(10*s^2)/539)+5:=
     le_trans (min_le_right (TD57 s d) _) (min_le_right _ _)
   have heq:Nat.sqrt (8*(10*s^2)/539)+5=Nat.sqrt (80*s^2/539)+5:=by rw [show 8*(10*s^2)=80*s^2 from by ring]
   exact le_trans h (le_of_eq heq)
 · exact le_trans (min_le_left _ _) (TD57rungs s d).1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.2.2
theorem TD8le711:∀s d:ℕ,5∣d→¬ 7∣d→¬ 11∣d→TD8 s d≤RC711 s:=by
 intro s d h5 h7 h11
 unfold TD8
 rw [if_neg h11,if_pos h5,if_neg h7]
 apply RTC711 s d _
 · exact le_trans (min_le_right (TD57 s d) _) (min_le_left _ _)
 · have h:min (TD57 s d) (min (10*(10*s^2)/(77*d)+4) (Nat.sqrt (10*(10*s^2)/539)+3))≤Nat.sqrt (10*(10*s^2)/539)+3:=
     le_trans (min_le_right (TD57 s d) _) (min_le_right _ _)
   have heq:Nat.sqrt (10*(10*s^2)/539)+3=Nat.sqrt (100*s^2/539)+3:=by rw [show 10*(10*s^2)=100*s^2 from by ring]
   exact le_trans h (le_of_eq heq)
 · exact le_trans (min_le_left _ _) (TD57rungs s d).1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.2.2
theorem TD8le511:∀s d:ℕ,¬ 5∣d→7∣d→¬ 11∣d→TD8 s d≤RC511 s:=by
 intro s d h5 h7 h11
 unfold TD8
 rw [if_neg h11,if_neg h5,if_pos h7]
 apply RTC511 s d _
 · exact le_trans (min_le_right (TD57 s d) _) (min_le_left _ _)
 · have h:min (TD57 s d) (min (4*(10*s^2)/(33*d)+4) (Nat.sqrt (4*(10*s^2)/231)+3))≤Nat.sqrt (4*(10*s^2)/231)+3:=
     le_trans (min_le_right (TD57 s d) _) (min_le_right _ _)
   have heq:Nat.sqrt (4*(10*s^2)/231)+3=Nat.sqrt (40*s^2/231)+3:=by rw [show 4*(10*s^2)=40*s^2 from by ring]
   exact le_trans h (le_of_eq heq)
 · exact le_trans (min_le_left _ _) (TD57rungs s d).1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.2.2
theorem TD8le11:∀s d:ℕ,5∣d→7∣d→¬ 11∣d→TD8 s d≤RC11 s:=by
 intro s d h5 h7 h11
 unfold TD8
 rw [if_neg h11,if_pos h5,if_pos h7]
 apply RTC11 s d _
 · exact le_trans (min_le_right (TD57 s d) _) (min_le_left _ _)
 · have h:min (TD57 s d) (min (5*(10*s^2)/(33*d)+3) (Nat.sqrt (5*(10*s^2)/231)+3))≤Nat.sqrt (5*(10*s^2)/231)+3:=
     le_trans (min_le_right (TD57 s d) _) (min_le_right _ _)
   have heq:Nat.sqrt (5*(10*s^2)/231)+3=Nat.sqrt (50*s^2/231)+3:=by rw [show 5*(10*s^2)=50*s^2 from by ring]
   exact le_trans h (le_of_eq heq)
 · exact le_trans (min_le_left _ _) (TD57rungs s d).1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.2.1
 · exact le_trans (min_le_left _ _) (TD57rungs s d).2.2.2.2.2.2.2.2.2.2.2.2
def hX (p q d k:ℕ):Bool:=
 let x:=2*d*k+1
 let m:=x % 24
 ((m==1)||(m==11)||(m==17)||(m==19)) &&
   !(x % p==0)&&!(x % q==0)
def uX (p q d:ℕ):Bool:=
 (d % 2==1)&&!(d % 3==0)&&!(d % p==0)&&!(d % q==0)
def bsX (p q e:ℕ):ℕ→ℕ→List ℕ→List ℕ
 | 0,_,cs => cs
 | n+1,k,cs => bsX p q e n (k+1)
     (if hX p q e (k+1)
       then cs.set ((k+1) % 11) (cs.getD ((k+1) % 11) 0+1)
       else cs)
def wsX (p q num den e aq:ℕ):ℕ→ℕ→ℕ→ℤ→ℤ
 | 0,_,_,w => w
 | n+1,t,c,w =>
     let c':=if hX p q e (t+1)&&!((t+1) % 11==aq)
       then c+1 else c
     wsX p q num den e aq n (t+1) c'
       (max w ((den:ℤ)*(c':ℤ)-(num:ℤ)*((t+1:ℕ):ℤ)))
def miX (B:List ℕ) (P0 F0 num den a:ℕ) :
   ℕ→ℕ→ℕ→List ℤ→List ℤ
 | 0,_,_,M => M
 | fuel+1,q,bad,M =>
     let aq:=(a+(11-P0 % 11)*q) % 11
     let eb:ℤ:=(den:ℤ)*((F0*q:ℕ):ℤ) -
       (den:ℤ)*(bad:ℤ)-(num:ℤ)*(P0:ℤ)*(q:ℤ)
     miX B P0 F0 num den a fuel (q+1) (bad+B.getD aq 0)
       (M.set aq (max (M.getD aq (-1000000)) eb))
def moX (B:List ℕ) (P0 F0 num den:ℕ) :
   ℕ→ℕ→List ℤ→List ℤ
 | 0,_,M => M
 | fuel+1,a,M => moX B P0 F0 num den fuel (a+1)
     (miX B P0 F0 num den a 11 0 0 M)
def ckX (p q P0 F0 num den limit e:ℕ):Bool:=
 if uX p q e then
   let B:=bsX p q e P0 0 (List.replicate 11 0)
   let M:=moX B P0 F0 num den 10 1 (List.replicate 11 (-1000000))
   (B.sum==F0) &&
     (List.range 11).all (fun aq =>
       decide (M.getD aq (-1000000) +
         wsX p q num den e aq P0 0 0 (-1000000)≤(limit:ℤ)))
 else true
def sgX (p q P0 F0 num den limit:ℕ):ℕ→ℕ→Bool
 | 0,_ => true
 | n+1,lo => ckX p q P0 F0 num den limit (lo+n) &&
     sgX p q P0 F0 num den limit n lo
def cntG (P:ℕ→Bool) (s:ℕ):ℕ→ℕ
 | 0 => 0
 | r+1 => cntG P s r+(if P (s+r+1) then 1 else 0)
abbrev cX (p q e a:ℕ):ℕ→ℕ→ℕ:=
 cntG (fun k => hX p q e k&&!(k % 11==a))
abbrev cbX (p q e a:ℕ):ℕ→ℕ→ℕ:=
 cntG (fun k => hX p q e k&&(k % 11==a))
abbrev baX (p q e:ℕ):ℕ→ℕ→ℕ:=
 cntG (fun k => hX p q e k)
def aqX (P0 a q:ℕ):ℕ:=(a+(11-P0 % 11)*q) % 11
def bdX (B:List ℕ) (P0 a:ℕ):ℕ→ℕ
 | 0 => 0
 | q+1 => bdX B P0 a q+B.getD (aqX P0 a q) 0
theorem gdSX {α:Type} (l:List α) (i:ℕ) (v d:α)
   (h:i< l.length):(l.set i v).getD i d=v:=by
 induction l generalizing i with
 | nil => simp at h
 | cons x xs ih =>
   cases i with
   | zero => rfl
   | succ i =>
     have h':i< xs.length:=by
       simpa using h
     exact ih i h'
theorem gdNX {α:Type} (l:List α) (i j:ℕ) (v d:α)
   (h:i≠j):(l.set i v).getD j d=l.getD j d:=by
 induction l generalizing i j with
 | nil => rfl
 | cons x xs ih =>
   cases i with
   | zero =>
     cases j with
     | zero => exact absurd rfl h
     | succ j => rfl
   | succ i =>
     cases j with
     | zero => rfl
     | succ j =>
       exact ih i j (fun hh => h (by rw [hh]))
theorem lsX {α:Type} (l:List α) (i:ℕ) (v:α) :
   (l.set i v).length=l.length:=List.length_set
theorem cgAX (P:ℕ→Bool) (s r1 r2:ℕ) :
   cntG P s (r1+r2)=cntG P s r1+cntG P (s+r1) r2:=by
 induction r2 with
 | zero => simp [cntG]
 | succ r2 ih =>
   have e1:r1+(r2+1)=(r1+r2)+1:=by omega
   rw [e1]
   show cntG P s (r1+r2)+(if P (s+(r1+r2)+1) then 1 else 0)
    =cntG P s r1+(cntG P (s+r1) r2
      +(if P (s+r1+r2+1) then 1 else 0))
   rw [ih]
   have e2:s+(r1+r2)+1=s+r1+r2+1:=by omega
   rw [e2]
   omega
theorem cgOX (P:ℕ→Bool) (s:ℕ) :
   cntG P s 1=(if P (s+1) then 1 else 0):=by
 show cntG P s 0+(if P (s+0+1) then 1 else 0)
  =(if P (s+1) then 1 else 0)
 simp [cntG]
theorem cgSX (P Q:ℕ→Bool) (s P0 r:ℕ)
   (h:∀j:ℕ,1≤j→j≤r→P (s+P0+j)=Q (s+j)) :
   cntG P (s+P0) r=cntG Q s r:=by
 induction r with
 | zero => rfl
 | succ r ih =>
   show cntG P (s+P0) r+(if P (s+P0+r+1) then 1 else 0)
    =cntG Q s r+(if Q (s+r+1) then 1 else 0)
   rw [ih (fun j hj1 hj2 => h j hj1 (by omega))]
   have e:=h (r+1) (by omega) (by omega)
   have e2:s+P0+r+1=s+P0+(r+1):=by omega
   rw [e2,e,show s+(r+1)=s+r+1 from by omega]
theorem cgUX (P Q R:ℕ→Bool) (s r:ℕ)
   (h:∀k:ℕ,(if P k then 1 else 0)+(if Q k then 1 else 0)
    =(if R k then 1 else 0)) :
   cntG P s r+cntG Q s r=cntG R s r:=by
 induction r with
 | zero => rfl
 | succ r ih =>
   show (cntG P s r+(if P (s+r+1) then 1 else 0))
    +(cntG Q s r+(if Q (s+r+1) then 1 else 0))
    =cntG R s r+(if R (s+r+1) then 1 else 0)
   have e:=h (s+r+1)
   omega
theorem fcX (P:ℕ→Bool) (r:ℕ) :
   ((Icc 1 r).filter (fun k => P k=true)).card
    =cntG P 0 r:=by
 induction r with
 | zero => simp [cntG]
 | succ r ih =>
   have hIcc:Icc 1 (r+1)
      =insert (r+1) (Icc 1 r):=by
     ext k
     simp only [mem_Icc,mem_insert]
     omega
   rw [hIcc,filter_insert]
   by_cases hP:P (r+1)=true
   · rw [if_pos hP]
     have hnot:r+1 ∉ (Icc 1 r).filter
         (fun k => P k=true):=by
       intro hm
       have:=(mem_filter.mp hm).1
       rw [mem_Icc] at this
       omega
     rw [card_insert_of_notMem hnot,ih]
     show cntG P 0 r+1
      =cntG P 0 r+(if P (0+r+1) then 1 else 0)
     rw [if_pos (by simpa using hP)]
   · rw [if_neg hP,ih]
     show cntG P 0 r
      =cntG P 0 r+(if P (0+r+1) then 1 else 0)
     rw [if_neg (by simpa using hP)]
     simp
theorem clX (P:ℕ→Bool) (S:Finset ℕ) (r:ℕ)
   (hS:∀k∈S,1≤k∧k≤r∧P k=true) :
   S.card≤cntG P 0 r:=by
 rw [← fcX P r]
 apply card_le_card
 intro k hk
 obtain ⟨h1,h2,h3⟩:=hS k hk
 exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,h3⟩
theorem cAX (p q e a s r1 r2:ℕ) :
   cX p q e a s (r1+r2)
    =cX p q e a s r1+cX p q e a (s+r1) r2:=
 cgAX _ _ _ _
theorem cbAX (p q e a s r1 r2:ℕ) :
   cbX p q e a s (r1+r2)
    =cbX p q e a s r1+cbX p q e a (s+r1) r2:=
 cgAX _ _ _ _
theorem baAX (p q e s r1 r2:ℕ) :
   baX p q e s (r1+r2)
    =baX p q e s r1+baX p q e (s+r1) r2:=
 cgAX _ _ _ _
theorem cOX (p q e a s:ℕ) :
   cX p q e a s 1
    =(if hX p q e (s+1)&&!((s+1) % 11==a) then 1 else 0):=
 cgOX _ _
theorem cbOX (p q e a s:ℕ) :
   cbX p q e a s 1
    =(if hX p q e (s+1)&&((s+1) % 11==a) then 1 else 0):=
 cgOX _ _
theorem baOX (p q e s:ℕ) :
   baX p q e s 1=(if hX p q e (s+1) then 1 else 0):=
 cgOX _ _
theorem zAX (n:ℕ):0+n=n:=by omega
theorem aZX (n:ℕ):n+0=n:=by omega
theorem bsLX (p q e n k:ℕ) (cs:List ℕ) :
   (bsX p q e n k cs).length=cs.length:=by
 induction n generalizing k cs with
 | zero => rfl
 | succ n ih =>
   show (bsX p q e n (k+1) _).length=cs.length
   rw [ih]
   by_cases h:hX p q e (k+1)=true
   · rw [if_pos h,lsX]
   · rw [if_neg h]
theorem bsGX (p q e n k:ℕ) (cs:List ℕ) (j:ℕ)
   (hlen:cs.length=11) (hj:j< 11) :
   (bsX p q e n k cs).getD j 0
    =cs.getD j 0+cbX p q e j k n:=by
 induction n generalizing k cs with
 | zero => simp [bsX,cbX,cntG]
 | succ n ih =>
   have hcnt:cbX p q e j k (n+1)
      =(if hX p q e (k+1)&&((k+1) % 11==j) then 1 else 0)
        +cbX p q e j (k+1) n:=by
     have e1:n+1=1+n:=by omega
     rw [e1,cbAX,cbOX]
   rw [hcnt]
   show (bsX p q e n (k+1) _).getD j 0=_
   by_cases h:hX p q e (k+1)=true
   · rw [if_pos h,ih _ _ (by rw [lsX,hlen])]
     by_cases hjk:(k+1) % 11=j
     · have hget:(cs.set ((k+1) % 11)
           (cs.getD ((k+1) % 11) 0+1)).getD j 0
          =cs.getD j 0+1:=by
         rw [← hjk]
         exact gdSX cs ((k+1) % 11) _ 0 (by
           rw [hlen]
           exact Nat.mod_lt _ (by norm_num))
       rw [hget]
       have hcond:(hX p q e (k+1)&&((k+1) % 11==j))
          =true:=by
         simp [h,hjk]
       rw [if_pos hcond]
       omega
     · have hget:(cs.set ((k+1) % 11)
           (cs.getD ((k+1) % 11) 0+1)).getD j 0
          =cs.getD j 0:=
         gdNX cs ((k+1) % 11) j _ 0 hjk
       rw [hget]
       have hcond:¬ (hX p q e (k+1)&&((k+1) % 11==j))
          =true:=by
         simp [hjk]
       rw [if_neg hcond]
       omega
   · rw [if_neg h,ih _ _ hlen]
     have hcond:¬ (hX p q e (k+1)&&((k+1) % 11==j))
        =true:=by
       simp [h]
     rw [if_neg hcond]
     omega
theorem ssX (l:List ℕ) (i:ℕ) (h:i< l.length) :
   (l.set i (l.getD i 0+1)).sum=l.sum+1:=by
 induction l generalizing i with
 | nil => simp at h
 | cons x xs ih =>
   cases i with
   | zero => show x+1+xs.sum=x+xs.sum+1;omega
   | succ i =>
     have h':i< xs.length:=by simpa using h
     show (x ::xs.set i (xs.getD i 0+1)).sum=(x ::xs).sum+1
     rw [List.sum_cons,List.sum_cons,ih i h']
     omega
theorem bsSX (p q e n k:ℕ) (cs:List ℕ)
   (hlen:cs.length=11) :
   (bsX p q e n k cs).sum=cs.sum+baX p q e k n:=by
 induction n generalizing k cs with
 | zero => simp [bsX,baX,cntG]
 | succ n ih =>
   have hcnt:baX p q e k (n+1)
      =(if hX p q e (k+1) then 1 else 0)
        +baX p q e (k+1) n:=by
     have e1:n+1=1+n:=by omega
     rw [e1,baAX,baOX]
   rw [hcnt]
   show (bsX p q e n (k+1) _).sum=_
   by_cases h:hX p q e (k+1)=true
   · rw [if_pos h,ih _ _ (by rw [lsX,hlen]),
       ssX cs ((k+1) % 11) (by
         rw [hlen]
         exact Nat.mod_lt _ (by norm_num)),if_pos h]
     omega
   · rw [if_neg h,ih _ _ hlen,if_neg h]
     omega
theorem wsGX (p q num den e aq n t c:ℕ) (w:ℤ) :
   w≤wsX p q num den e aq n t c w:=by
 induction n generalizing t c w with
 | zero => exact le_rfl
 | succ n ih =>
   show w≤wsX p q num den e aq n (t+1) _ _
   exact le_trans (le_max_left _ _) (ih _ _ _)
theorem wsPX (p q num den e aq n t c:ℕ) (w:ℤ) (t':ℕ)
   (h1:t< t') (h2:t'≤t+n) :
   (den:ℤ)*((c+cX p q e aq t (t'-t):ℕ):ℤ)
    -(num:ℤ)*(t':ℤ)
    ≤wsX p q num den e aq n t c w:=by
 induction n generalizing t c w with
 | zero => omega
 | succ n ih =>
   by_cases ht:t'=t+1
   · subst ht
     have hcnt:cX p q e aq t (t+1-t)
        =(if hX p q e (t+1)&&!((t+1) % 11==aq)
             then 1 else 0):=by
       have e1:t+1-t=1:=by omega
       rw [e1]
       show cntG _ t 1=_
       rw [cgOX]
     rw [hcnt]
     show _≤wsX p q num den e aq n (t+1) _ _
     refine le_trans ?_ (wsGX p q num den e aq n (t+1) _ _)
     by_cases hcond:(hX p q e (t+1)
        &&!((t+1) % 11==aq))=true
     · rw [if_pos hcond,if_pos hcond]
       have e:(den:ℤ)*((c+1:ℕ):ℤ)
          -(num:ℤ)*((t+1:ℕ):ℤ)
          =(den:ℤ)*((c+1:ℕ):ℤ)
            -(num:ℤ)*((t+1:ℕ):ℤ):=rfl
       exact le_max_right _ _
     · rw [if_neg hcond,if_neg hcond]
       simp only [aZX]
       exact le_max_right _ _
   · have hcnt:cX p q e aq t (t'-t)
        =(if hX p q e (t+1)&&!((t+1) % 11==aq)
             then 1 else 0)
          +cX p q e aq (t+1) (t'-(t+1)):=by
       have e1:t'-t=1+(t'-(t+1)):=by omega
       rw [e1,cAX,cOX]
     rw [hcnt]
     show _≤wsX p q num den e aq n (t+1) _ _
     by_cases hcond:(hX p q e (t+1)
        &&!((t+1) % 11==aq))=true
     · rw [if_pos hcond,if_pos hcond]
       have h:=ih (t+1) (c+1)
         (max w ((den:ℤ)*((c+1:ℕ):ℤ)
          -(num:ℤ)*((t+1:ℕ):ℤ))) (by omega) (by omega)
       have e:c+(1+cX p q e aq (t+1) (t'-(t+1)))
          =(c+1)+cX p q e aq (t+1) (t'-(t+1)):=by
         omega
       rw [e]
       exact h
     · rw [if_neg hcond,if_neg hcond]
       have h:=ih (t+1) c
         (max w ((den:ℤ)*(c:ℤ)
          -(num:ℤ)*((t+1:ℕ):ℤ))) (by omega) (by omega)
       simp only [zAX] at h ⊢
       exact h
theorem miLX (B:List ℕ) (P0 F0 num den a fuel q bad:ℕ)
   (M:List ℤ) :
   (miX B P0 F0 num den a fuel q bad M).length=M.length:=by
 induction fuel generalizing q bad M with
 | zero => rfl
 | succ fuel ih =>
   show (miX B P0 F0 num den a fuel _ _ _).length=M.length
   rw [ih,lsX]
theorem miGX (B:List ℕ) (P0 F0 num den a fuel q bad:ℕ)
   (M:List ℤ) (j:ℕ) (hlen:M.length=11) (hj:j< 11) :
   M.getD j (-1000000)
    ≤(miX B P0 F0 num den a fuel q bad M).getD j (-1000000):=by
 induction fuel generalizing q bad M with
 | zero => exact le_rfl
 | succ fuel ih =>
   show M.getD j (-1000000)
    ≤(miX B P0 F0 num den a fuel _ _ _).getD j (-1000000)
   refine le_trans ?_ (ih _ _ _ (by rw [lsX,hlen]))
   by_cases hjj:(a+(11-P0 % 11)*q) % 11=j
   · have hget:(M.set ((a+(11-P0 % 11)*q) % 11)
         (max (M.getD ((a+(11-P0 % 11)*q) % 11) (-1000000))
           ((den:ℤ)*((F0*q:ℕ):ℤ)
            -(den:ℤ)*(bad:ℤ)
            -(num:ℤ)*(P0:ℤ)*(q:ℤ)))).getD j (-1000000)
        =max (M.getD j (-1000000))
           ((den:ℤ)*((F0*q:ℕ):ℤ)
            -(den:ℤ)*(bad:ℤ)
            -(num:ℤ)*(P0:ℤ)*(q:ℤ)):=by
       rw [← hjj]
       exact gdSX M _ _ _ (by
         rw [hlen]
         exact Nat.mod_lt _ (by norm_num))
     rw [hget]
     exact le_max_left _ _
   · rw [gdNX M _ j _ _ hjj]
theorem moLX (B:List ℕ) (P0 F0 num den fuel a:ℕ)
   (M:List ℤ) :
   (moX B P0 F0 num den fuel a M).length=M.length:=by
 induction fuel generalizing a M with
 | zero => rfl
 | succ fuel ih =>
   show (moX B P0 F0 num den fuel _ _).length=M.length
   rw [ih,miLX]
theorem moGX (B:List ℕ) (P0 F0 num den fuel a:ℕ)
   (M:List ℤ) (j:ℕ) (hlen:M.length=11) (hj:j< 11) :
   M.getD j (-1000000)
    ≤(moX B P0 F0 num den fuel a M).getD j (-1000000):=by
 induction fuel generalizing a M with
 | zero => exact le_rfl
 | succ fuel ih =>
   show M.getD j (-1000000)
    ≤(moX B P0 F0 num den fuel _ _).getD j (-1000000)
   exact le_trans (miGX B P0 F0 num den a 11 0 0 M j hlen hj)
     (ih _ _ (by rw [miLX,hlen]))
theorem miPX (B:List ℕ) (P0 F0 num den a fuel q:ℕ)
   (M:List ℤ) (hlen:M.length=11) (q':ℕ)
   (h1:q≤q') (h2:q'< q+fuel) :
   (den:ℤ)*((F0*q':ℕ):ℤ)
    -(den:ℤ)*(bdX B P0 a q':ℤ)
    -(num:ℤ)*(P0:ℤ)*(q':ℤ)
    ≤(miX B P0 F0 num den a fuel q (bdX B P0 a q) M).getD
       (aqX P0 a q') (-1000000):=by
 induction fuel generalizing q M with
 | zero => omega
 | succ fuel ih =>
   by_cases hq:q'=q
   · have hq2:q=q':=hq.symm
     subst hq2
     show _≤(miX B P0 F0 num den a fuel _ _ _).getD _ _
     refine le_trans ?_ (miGX B P0 F0 num den a fuel _ _
       _ _ (by rw [lsX,hlen])
       (Nat.mod_lt _ (by norm_num)))
     have hget:(M.set ((a+(11-P0 % 11)*q) % 11)
         (max (M.getD ((a+(11-P0 % 11)*q) % 11) (-1000000))
           ((den:ℤ)*((F0*q:ℕ):ℤ)
            -(den:ℤ)*(bdX B P0 a q:ℤ)
            -(num:ℤ)*(P0:ℤ)*(q:ℤ)))).getD
         (aqX P0 a q) (-1000000)
        =max (M.getD (aqX P0 a q) (-1000000))
           ((den:ℤ)*((F0*q:ℕ):ℤ)
            -(den:ℤ)*(bdX B P0 a q:ℤ)
            -(num:ℤ)*(P0:ℤ)*(q:ℤ)):=by
       show (M.set (aqX P0 a q) _).getD (aqX P0 a q) _=_
       exact gdSX M _ _ _ (by
         rw [hlen]
         exact Nat.mod_lt _ (by norm_num))
     rw [hget]
     exact le_max_right _ _
   · have hbad:bdX B P0 a q+B.getD (aqX P0 a q) 0
        =bdX B P0 a (q+1):=rfl
     show _≤(miX B P0 F0 num den a fuel (q+1)
       (bdX B P0 a q+B.getD ((a+(11-P0 % 11)*q) % 11) 0)
       _).getD _ _
     have e:(a+(11-P0 % 11)*q) % 11=aqX P0 a q:=rfl
     rw [e,hbad]
     exact ih (q+1) _ (by rw [lsX,hlen]) (by omega)
       (by omega)
theorem moPX (B:List ℕ) (P0 F0 num den fuel a:ℕ)
   (M:List ℤ) (hlen:M.length=11) (a' q:ℕ)
   (h1:a≤a') (h2:a'< a+fuel) (hq:q≤ 10) :
   (den:ℤ)*((F0*q:ℕ):ℤ)
    -(den:ℤ)*(bdX B P0 a' q:ℤ)
    -(num:ℤ)*(P0:ℤ)*(q:ℤ)
    ≤(moX B P0 F0 num den fuel a M).getD
       (aqX P0 a' q) (-1000000):=by
 induction fuel generalizing a M with
 | zero => omega
 | succ fuel ih =>
   by_cases ha:a'=a
   · have ha2:a=a':=ha.symm
     subst ha2
     show _≤(moX B P0 F0 num den fuel _ _).getD _ _
     refine le_trans ?_ (moGX B P0 F0 num den fuel _ _
       _ (by rw [miLX,hlen])
       (Nat.mod_lt _ (by norm_num)))
     have h:=miPX B P0 F0 num den a 11 0 M hlen q
       (by omega) (by omega)
     simpa [bdX] using h
   · show _≤(moX B P0 F0 num den fuel _ _).getD _ _
     exact ih (a+1) _ (by rw [miLX,hlen]) (by omega)
       (by omega)
theorem ckPX (p q P0 F0 num den limit e:ℕ)
   (hunit:uX p q e=true)
   (hcheck:ckX p q P0 F0 num den limit e=true) :
   (bsX p q e P0 0 (List.replicate 11 0)).sum=F0 ∧
   ∀aq:ℕ,aq< 11 →
     (moX (bsX p q e P0 0 (List.replicate 11 0))
       P0 F0 num den 10 1 (List.replicate 11 (-1000000))).getD
       aq (-1000000)
    +wsX p q num den e aq P0 0 0 (-1000000)≤(limit:ℤ):=by
 unfold ckX at hcheck
 rw [if_pos hunit] at hcheck
 obtain ⟨hsum,hall⟩:=Bool.and_eq_true_iff.mp hcheck
 constructor
 · exact of_decide_eq_true (by simpa using hsum)
 · intro aq haq
   have h:=(List.all_eq_true.mp hall) aq
     (List.mem_range.mpr haq)
   exact of_decide_eq_true h
theorem sgPX (p q P0 F0 num den limit n lo e:ℕ)
   (hseg:sgX p q P0 F0 num den limit n lo=true)
   (h1:lo≤e) (h2:e< lo+n) :
   ckX p q P0 F0 num den limit e=true:=by
 induction n generalizing lo with
 | zero => omega
 | succ n ih =>
   have h:ckX p q P0 F0 num den limit (lo+n)=true ∧
       sgX p q P0 F0 num den limit n lo=true:=
     Bool.and_eq_true_iff.mp hseg
   by_cases he:e=lo+n
   · rw [he]
     exact h.1
   · exact ih lo h.2 h1 (by omega)
theorem medX (x c n:ℕ) (h:n∣c) :
   (x+c) % n=x % n:=by
 obtain ⟨t,ht⟩:=h
 rw [ht,Nat.add_mod,Nat.mul_mod_right]
 simp
theorem ceqX (p x c:ℕ) (h:p=0∨p∣c) (hx:0< x) :
   (!((x+c) % p==0))=(!(x % p==0)):=by
 rcases h with rfl | h
 · simp [Nat.mod_zero,show x+c≠0 by omega,show x≠0 by omega]
 · rw [medX x c p h]
theorem hskX (p q e k P0:ℕ)
   (hp:p=0∨p∣P0) (hq:q=0∨q∣P0) (h12:12∣P0) :
   hX p q e (k+P0)=hX p q e k:=by
 have e1:2*e*(k+P0)+1=(2*e*k+1)+2*e*P0:=by
   ring
 have h24:(24:ℕ)∣2*e*P0:=by
   obtain ⟨t,ht⟩:=h12
   use e*t
   rw [ht]
   ring
 have hp':p=0∨p∣2*e*P0:=by
   rcases hp with h | h
   · exact Or.inl h
   · exact Or.inr (Dvd.dvd.mul_left h (2*e))
 have hq':q=0∨q∣2*e*P0:=by
   rcases hq with h | h
   · exact Or.inl h
   · exact Or.inr (Dvd.dvd.mul_left h (2*e))
 show ((((2*e*(k+P0)+1) % 24==1)
    ||((2*e*(k+P0)+1) % 24==11)
    ||((2*e*(k+P0)+1) % 24==17)
    ||((2*e*(k+P0)+1) % 24==19))
  &&!((2*e*(k+P0)+1) % p==0)
  &&!((2*e*(k+P0)+1) % q==0))
  =((((2*e*k+1) % 24==1)
    ||((2*e*k+1) % 24==11)
    ||((2*e*k+1) % 24==17)
    ||((2*e*k+1) % 24==19))
  &&!((2*e*k+1) % p==0)
  &&!((2*e*k+1) % q==0))
 rw [e1,medX _ _ 24 h24,
   ceqX p _ _ hp' (by omega),ceqX q _ _ hq' (by omega)]
theorem hsdX (p q e c k P0:ℕ)
   (hp:p=0∨p∣P0) (hq:q=0∨q∣P0) (h12:12∣P0) :
   hX p q (e+P0*c) k=hX p q e k:=by
 have e1:2*(e+P0*c)*k+1
    =(2*e*k+1)+2*P0*c*k:=by ring
 have h24:(24:ℕ)∣2*P0*c*k:=by
   obtain ⟨t,ht⟩:=h12
   use t*c*k
   rw [ht]
   ring
 have hp':p=0∨p∣2*P0*c*k:=by
   rcases hp with h | h
   · exact Or.inl h
   · exact Or.inr (by
       obtain ⟨t,ht⟩:=h
       use 2*t*c*k
       rw [ht]
       ring)
 have hq':q=0∨q∣2*P0*c*k:=by
   rcases hq with h | h
   · exact Or.inl h
   · exact Or.inr (by
       obtain ⟨t,ht⟩:=h
       use 2*t*c*k
       rw [ht]
       ring)
 show ((((2*(e+P0*c)*k+1) % 24==1)
    ||((2*(e+P0*c)*k+1) % 24==11)
    ||((2*(e+P0*c)*k+1) % 24==17)
    ||((2*(e+P0*c)*k+1) % 24==19))
  &&!((2*(e+P0*c)*k+1) % p==0)
  &&!((2*(e+P0*c)*k+1) % q==0))
  =((((2*e*k+1) % 24==1)
    ||((2*e*k+1) % 24==11)
    ||((2*e*k+1) % 24==17)
    ||((2*e*k+1) % 24==19))
  &&!((2*e*k+1) % p==0)
  &&!((2*e*k+1) % q==0))
 rw [e1,medX _ _ 24 h24,
   ceqX p _ _ hp' (by omega),ceqX q _ _ hq' (by omega)]
theorem rsX (a s P0 j:ℕ) (ha:a< 11) :
   ((s+P0+j) % 11==a)=((s+j) % 11==aqX P0 a 1):=by
 have hv:P0 % 11< 11:=Nat.mod_lt _ (by norm_num)
 by_cases h:(s+j) % 11=aqX P0 a 1
 · have h2:(s+P0+j) % 11=a:=by
     unfold aqX at h
     omega
   simp [h,h2]
 · have h2:(s+P0+j) % 11≠a:=by
     intro hh
     apply h
     unfold aqX
     omega
   simp [h,h2]
theorem csX (p q e a s r P0:ℕ) (ha:a< 11)
   (hp:p=0∨p∣P0) (hq:q=0∨q∣P0) (h12:12∣P0) :
   cX p q e a (s+P0) r=cX p q e (aqX P0 a 1) s r:=by
 show cntG _ (s+P0) r=cntG _ s r
 apply cgSX
 intro j _ _
 show (hX p q e (s+P0+j)&&!((s+P0+j) % 11==a))
  =(hX p q e (s+j)&&!((s+j) % 11==aqX P0 a 1))
 have hhit:hX p q e (s+P0+j)=hX p q e (s+j):=by
   have e1:s+P0+j=(s+j)+P0:=by omega
   rw [e1]
   exact hskX p q e (s+j) P0 hp hq h12
 rw [hhit,rsX a s P0 j ha]
theorem aqiX (P0 a q:ℕ) (ha:a< 11) :
   aqX P0 (aqX P0 a 1) q=aqX P0 a (q+1):=by
 have hv:P0 % 11< 11:=Nat.mod_lt _ (by norm_num)
 unfold aqX
 have hmod:∀x y:ℕ,(x % 11+y) % 11=(x+y) % 11:=
   fun x y => by omega
 rw [hmod]
 congr 1
 ring
theorem cbsX (p q e a r P0:ℕ) (ha:a< 11)
   (hp:p=0∨p∣P0) (hq:q=0∨q∣P0) (h12:12∣P0)
   (qq:ℕ) :
   cX p q e a (P0*qq) r=cX p q e (aqX P0 a qq) 0 r:=by
 induction qq generalizing a with
 | zero =>
   have e1:aqX P0 a 0=a:=by
     unfold aqX
     simp [Nat.mod_eq_of_lt ha]
   rw [e1]
   simp
 | succ qq ih =>
   have e1:P0*(qq+1)=P0*qq+P0:=by ring
   have e2:cX p q e a (P0*qq+P0) r
      =cX p q e (aqX P0 a 1) (P0*qq) r:=by
     have h:=csX p q e a (P0*qq) r P0 ha hp hq h12
     have e3:P0*qq+P0=P0*qq+P0:=rfl
     exact h
   rw [e1,e2,ih (aqX P0 a 1) (Nat.mod_lt _ (by norm_num)),
     aqiX P0 a qq ha]
theorem ccsX (p q e a s r P0:ℕ) (ha:a< 11)
   (hp:p=0∨p∣P0) (hq:q=0∨q∣P0) (h12:12∣P0)
   (Q:ℕ) :
   cX p q e a (s+11*P0*Q) r=cX p q e a s r:=by
 induction Q generalizing s with
 | zero => simp
 | succ Q ih =>
   have e1:s+11*P0*(Q+1)=(s+11*P0)+11*P0*Q:=by
     ring
   rw [e1,ih (s+11*P0)]
   have h:=csX p q e a s r (11*P0) ha
     (by rcases hp with h | h
         · exact Or.inl h
         · exact Or.inr (Dvd.dvd.mul_left h 11))
     (by rcases hq with h | h
         · exact Or.inl h
         · exact Or.inr (Dvd.dvd.mul_left h 11))
     (by obtain ⟨t,ht⟩:=h12
         use 11*t
         rw [ht]
         ring)
   have e2:aqX (11*P0) a 1=a:=by
     unfold aqX
     have hv:(11*P0) % 11=0:=by
       rw [Nat.mul_mod_right]
     rw [hv]
     simp [Nat.mod_eq_of_lt ha]
   rw [e2] at h
   exact h
theorem bctX (p q e P0 F0 a:ℕ) (ha:a< 11)
   (hsum:(bsX p q e P0 0 (List.replicate 11 0)).sum=F0) :
   cX p q e a 0 P0
    +(bsX p q e P0 0 (List.replicate 11 0)).getD a 0=F0:=by
 have hbad:(bsX p q e P0 0 (List.replicate 11 0)).getD a 0
    =cbX p q e a 0 P0:=by
   rw [bsGX p q e P0 0 (List.replicate 11 0) a
     (by simp) ha]
   have hrep:(List.replicate 11 0).getD a 0=0:=by
     interval_cases a <;> rfl
   rw [hrep]
   simp
 have hbase:baX p q e 0 P0=F0:=by
   have h:=bsSX p q e P0 0 (List.replicate 11 0) (by simp)
   rw [hsum] at h
   simpa using h.symm
 have hsum2:cX p q e a 0 P0+cbX p q e a 0 P0
    =baX p q e 0 P0:=by
   show cntG _ 0 P0+cntG _ 0 P0=cntG _ 0 P0
   apply cgUX
   intro k
   by_cases hh:hX p q e k=true
   · by_cases hr:k % 11=a
     · simp [hh,hr]
     · simp [hh,hr]
   · simp [hh]
 rw [hbad]
 omega
theorem bsrX (B:List ℕ) (P0 a n:ℕ) :
   bdX B P0 a n
    =∑ i∈range n,B.getD (aqX P0 a i) 0:=by
 induction n with
 | zero => simp [bdX]
 | succ n ih =>
   show bdX B P0 a n+B.getD (aqX P0 a n) 0=_
   rw [ih,sum_range_succ]
theorem sgdX (l:List ℕ) :
   l.sum=∑ i∈range l.length,l.getD i 0:=by
 induction l with
 | nil => simp
 | cons x xs ih =>
   rw [List.sum_cons,ih]
   have hlen:(x ::xs).length=xs.length+1:=rfl
   rw [hlen,sum_range_succ']
   have hsum:∑ i∈range xs.length,xs.getD i 0
      =∑ k∈range xs.length,(x ::xs).getD (k+1) 0:=
     sum_congr rfl (fun i _ => rfl)
   show x+∑ i∈range xs.length,xs.getD i 0
    =(∑ k∈range xs.length,(x ::xs).getD (k+1) 0)+x
   rw [hsum]
   omega
theorem bscX (B:List ℕ) (P0 a:ℕ)
   (hlen:B.length=11) (ha:a< 11)
   (hv:P0 % 11=1∨P0 % 11=2∨P0 % 11=5∨P0 % 11=7) :
   bdX B P0 a 11=B.sum:=by
 rw [bsrX,sgdX B,hlen]
 apply sum_bij (fun i _ => aqX P0 a i)
 · intro i _
   exact mem_range.mpr (Nat.mod_lt _ (by norm_num))
 · intro i hi i' hi' h
   have hi11:i< 11:=mem_range.mp hi
   have hi'11:i'< 11:=mem_range.mp hi'
   unfold aqX at h
   rcases hv with hv | hv | hv | hv <;> rw [hv] at h <;> omega
 · intro j hj
   have hj11:j< 11:=mem_range.mp hj
   rcases hv with hv | hv | hv | hv
   · refine ⟨((j+11-a)*10) % 11,mem_range.mpr
       (Nat.mod_lt _ (by norm_num)),?_⟩
     unfold aqX
     rw [hv]
     omega
   · refine ⟨((j+11-a)*5) % 11,mem_range.mpr
       (Nat.mod_lt _ (by norm_num)),?_⟩
     unfold aqX
     rw [hv]
     omega
   · refine ⟨((j+11-a)*2) % 11,mem_range.mpr
       (Nat.mod_lt _ (by norm_num)),?_⟩
     unfold aqX
     rw [hv]
     omega
   · refine ⟨((j+11-a)*3) % 11,mem_range.mpr
       (Nat.mod_lt _ (by norm_num)),?_⟩
     unfold aqX
     rw [hv]
     omega
 · intro i _
   rfl
theorem cbkX (p q e P0 F0 a qq:ℕ) (ha:a< 11)
   (hp:p=0∨p∣P0) (hq:q=0∨q∣P0) (h12:12∣P0)
   (hsum:(bsX p q e P0 0 (List.replicate 11 0)).sum=F0) :
   cX p q e a 0 (P0*qq)
    +bdX (bsX p q e P0 0 (List.replicate 11 0)) P0 a qq
    =qq*F0:=by
 induction qq with
 | zero => simp [cX,cntG,bdX]
 | succ qq ih =>
   have e1:P0*(qq+1)=P0*qq+P0:=by ring
   have hcnt:cX p q e a 0 (P0*(qq+1))
      =cX p q e a 0 (P0*qq)
        +cX p q e (aqX P0 a qq) 0 P0:=by
     rw [e1,cAX]
     have h:=cbsX p q e a P0 P0 ha hp hq h12 qq
     simp only [zAX] at ⊢
     rw [h]
   have hblock:=bctX p q e P0 F0 (aqX P0 a qq)
     (Nat.mod_lt _ (by norm_num)) hsum
   have hbad:bdX (bsX p q e P0 0 (List.replicate 11 0))
       P0 a (qq+1)
      =bdX (bsX p q e P0 0 (List.replicate 11 0)) P0 a qq
        +(bsX p q e P0 0 (List.replicate 11 0)).getD
           (aqX P0 a qq) 0:=rfl
   rw [hcnt,hbad]
   have e2:(qq+1)*F0=qq*F0+F0:=by ring
   rw [e2]
   omega
theorem meqX (d k:ℕ) :
   (2*d*k+1) % 11=(2*(d % 11)*(k % 11)+1) % 11:=by
 simp [Nat.add_mod,Nat.mul_mod]
theorem exResX (d:ℕ) (h11:¬ 11∣d) :
   ∃a:ℕ,1≤a∧a≤ 10∧(2*d*a+1) % 11=0 ∧
     ∀k:ℕ,(2*d*k+1) % 11≠0→k % 11≠a:=by
 have hd:d % 11< 11:=Nat.mod_lt _ (by norm_num)
 have hd0:d % 11≠0:=by
   intro h
   exact h11 (Nat.dvd_of_mod_eq_zero h)
 have hcases:d % 11=1∨d % 11=2∨d % 11=3∨d % 11=4
    ∨d % 11=5∨d % 11=6∨d % 11=7∨d % 11=8
    ∨d % 11=9∨d % 11=10:=by omega
 rcases hcases with h | hcases
 · refine ⟨5,by norm_num,by norm_num,?_,?_⟩
   · rw [meqX,h]
   · intro k hk hka
     apply hk
     rw [meqX,h,hka]
 rcases hcases with h | hcases
 · refine ⟨8,by norm_num,by norm_num,?_,?_⟩
   · rw [meqX,h]
   · intro k hk hka
     apply hk
     rw [meqX,h,hka]
 rcases hcases with h | hcases
 · refine ⟨9,by norm_num,by norm_num,?_,?_⟩
   · rw [meqX,h]
   · intro k hk hka
     apply hk
     rw [meqX,h,hka]
 rcases hcases with h | hcases
 · refine ⟨4,by norm_num,by norm_num,?_,?_⟩
   · rw [meqX,h]
   · intro k hk hka
     apply hk
     rw [meqX,h,hka]
 rcases hcases with h | hcases
 · refine ⟨1,by norm_num,by norm_num,?_,?_⟩
   · rw [meqX,h]
   · intro k hk hka
     apply hk
     rw [meqX,h,hka]
 rcases hcases with h | hcases
 · refine ⟨10,by norm_num,by norm_num,?_,?_⟩
   · rw [meqX,h]
   · intro k hk hka
     apply hk
     rw [meqX,h,hka]
 rcases hcases with h | hcases
 · refine ⟨7,by norm_num,by norm_num,?_,?_⟩
   · rw [meqX,h]
   · intro k hk hka
     apply hk
     rw [meqX,h,hka]
 rcases hcases with h | hcases
 · refine ⟨2,by norm_num,by norm_num,?_,?_⟩
   · rw [meqX,h]
   · intro k hk hka
     apply hk
     rw [meqX,h,hka]
 rcases hcases with h | hcases
 · refine ⟨3,by norm_num,by norm_num,?_,?_⟩
   · rw [meqX,h]
   · intro k hk hka
     apply hk
     rw [meqX,h,hka]
 have h:d % 11=10:=hcases
 · refine ⟨6,by norm_num,by norm_num,?_,?_⟩
   · rw [meqX,h]
   · intro k hk hka
     apply hk
     rw [meqX,h,hka]
theorem spX (p q P0 F0 num den limit:ℕ)
   (hP0pos:0< P0) (h12:12∣P0) (h3P:3∣P0)
   (hpP:p=0∨p∣P0) (hqP:q=0∨q∣P0)
   (hv:P0 % 11=1∨P0 % 11=2∨P0 % 11=5∨P0 % 11=7)
   (hdens:den*(10*F0)=num*(11*P0))
   (hcheck:∀e:ℕ,e< P0→uX p q e=true →
     ckX p q P0 F0 num den limit e=true)
   (d:ℕ) (S:Finset ℕ) (K:ℕ)
   (hodd:Odd d) (h3:¬ 3∣d)
   (hp:p=0∨¬ p∣d) (hq:q=0∨¬ q∣d)
   (h11:¬ 11∣d)
   (hS:∀k∈S,1≤k∧k≤K∧hX p q d k=true ∧
     (2*d*k+1) % 11≠0) :
   den*S.card≤num*K+limit:=by
 obtain ⟨a,ha1,ha10,_,hauniq⟩:=exResX d h11
 have ha11:a< 11:=by omega
 set e:=d % P0 with he
 have heP:e< P0:=Nat.mod_lt _ hP0pos
 have hd2:d % 2=1:=by
   obtain ⟨t,ht⟩:=hodd
   omega
 have he2:e % 2=1:=by
   have h:(d % P0) % 2=d % 2:=
     Nat.mod_mod_of_dvd d (by
       obtain ⟨t,ht⟩:=h12
       use 6*t
       rw [ht]
       ring)
   rw [he]
   omega
 have he3:e % 3≠0:=by
   have h:(d % P0) % 3=d % 3:=Nat.mod_mod_of_dvd d h3P
   intro hh
   apply h3
   apply Nat.dvd_of_mod_eq_zero
   omega
 have hep:e % p≠0:=by
   rcases hp with rfl | hp'
   · simp [Nat.mod_zero]
     omega
   · rcases hpP with rfl | h
     · simp [Nat.mod_zero]
       omega
     · have hmod:(d % P0) % p=d % p:=Nat.mod_mod_of_dvd d h
       intro hh
       apply hp'
       apply Nat.dvd_of_mod_eq_zero
       rw [he] at hh
       omega
 have heq:e % q≠0:=by
   rcases hq with rfl | hq'
   · simp [Nat.mod_zero]
     omega
   · rcases hqP with rfl | h
     · simp [Nat.mod_zero]
       omega
     · have hmod:(d % P0) % q=d % q:=Nat.mod_mod_of_dvd d h
       intro hh
       apply hq'
       apply Nat.dvd_of_mod_eq_zero
       rw [he] at hh
       omega
 have hunit:uX p q e=true:=by
   unfold uX
   simp [he2,he3,hep,heq]
 obtain ⟨hsum,hMW⟩:=ckPX p q P0 F0 num den limit e hunit
   (hcheck e heP hunit)
 have hcard:S.card≤cX p q e a 0 K:=by
   show S.card≤cntG _ 0 K
   apply clX
   intro k hk
   obtain ⟨hk1,hkK,hkhit,hk11⟩:=hS k hk
   refine ⟨hk1,hkK,?_⟩
   have hhit:hX p q e k=true:=by
     have hd_eq:d=e+P0*(d/P0):=by
       have h:=Nat.mod_add_div d P0
       omega
     rw [hd_eq] at hkhit
     rwa [hsdX p q e (d/P0) k P0 hpP hqP h12] at hkhit
   have hres:k % 11≠a:=hauniq k hk11
   simp [hhit,hres]
 obtain ⟨Q,r,hK,hr⟩:∃Q r:ℕ,K=11*P0*Q+r ∧
     r< 11*P0:=
   ⟨K/(11*P0),K % (11*P0),by
     have h:=Nat.mod_add_div K (11*P0)
     omega,Nat.mod_lt _ (by omega)⟩
 have hcycle:cX p q e a 0 (11*P0)=10*F0:=by
   have hblocks:=cbkX p q e P0 F0 a 11 ha11 hpP hqP h12 hsum
   have hbad:bdX (bsX p q e P0 0 (List.replicate 11 0))
       P0 a 11=F0:=by
     rw [bscX _ P0 a (by
       rw [bsLX]
       simp) ha11 hv,hsum]
   have e1:P0*11=11*P0:=by ring
   rw [e1] at hblocks
   omega
 have hcntQ:cX p q e a 0 (11*P0*Q)=Q*(10*F0):=by
   clear hK
   induction Q with
   | zero => simp [cX,cntG]
   | succ Q ih =>
     have e1:11*P0*(Q+1)=11*P0*Q+11*P0:=by ring
     rw [e1,cAX]
     have hshift:cX p q e a (0+11*P0*Q) (11*P0)
        =cX p q e a 0 (11*P0):=by
       have h:=ccsX p q e a 0 (11*P0) P0 ha11
         hpP hqP h12 Q
       simpa using h
     simp only [zAX] at hshift ⊢
     rw [hshift,hcycle,ih]
     ring
 by_cases hr0:r=0
 · subst hr0
   simp only [aZX] at hK
   rw [hK,hcntQ] at hcard
   have h:=Nat.mul_le_mul_left den hcard
   have e1:den*(Q*(10*F0))=Q*(num*(11*P0)):=by
     have hmul:=congrArg (fun x:ℕ => Q*x) hdens
     ring_nf at hmul ⊢
     omega
   have e2:num*K=Q*(num*(11*P0)):=by
     rw [hK]
     ring
   omega
 · obtain ⟨qq,t,hr_eq,hqq,ht1,htP⟩ :
       ∃qq t:ℕ,r=P0*qq+t∧qq≤ 10∧1≤t∧t≤P0:=by
     by_cases ht0:r % P0=0
     · refine ⟨r/P0-1,P0,?_,?_,by omega,le_rfl⟩
       · have h1:=Nat.div_add_mod r P0
         have h2:0< r/P0:=by
           by_contra hh
           simp at hh
           have hmod:r % P0=r:=Nat.mod_eq_of_lt (hh hP0pos)
           omega
         obtain ⟨k,hk⟩:∃k:ℕ,r/P0=k+1:=
           ⟨r/P0-1,by omega⟩
         have e:P0*(r/P0-1)+P0=P0*(r/P0):=by
           rw [hk]
           show P0*k+P0=P0*(k+1)
           ring
         rw [e]
         omega
       · have h1:¬ 11≤r/P0:=by
           intro hh
           have h2:=(Nat.le_div_iff_mul_le hP0pos).mp hh
           exact absurd hr (not_lt.mpr h2)
         omega
     · refine ⟨r/P0,r % P0,?_,?_,?_,
         le_of_lt (Nat.mod_lt _ hP0pos)⟩
       · exact (Nat.div_add_mod r P0).symm
       · have h1:¬ 11≤r/P0:=by
           intro hh
           have h2:=(Nat.le_div_iff_mul_le hP0pos).mp hh
           exact absurd hr (not_lt.mpr h2)
         omega
       · omega
   have hcnt:cX p q e a 0 K
      =Q*(10*F0)+cX p q e a 0 (P0*qq)
        +cX p q e (aqX P0 a qq) 0 t:=by
     rw [hK,hr_eq]
     have e1:11*P0*Q+(P0*qq+t)
        =11*P0*Q+(P0*qq+t):=rfl
     rw [cAX]
     have hshift:cX p q e a (0+11*P0*Q) (P0*qq+t)
        =cX p q e a 0 (P0*qq+t):=by
       have h:=ccsX p q e a 0 (P0*qq+t) P0 ha11
         hpP hqP h12 Q
       simpa using h
     simp only [zAX] at hshift ⊢
     rw [hshift]
     have hsplit:cX p q e a 0 (P0*qq+t)
        =cX p q e a 0 (P0*qq)
          +cX p q e (aqX P0 a qq) 0 t:=by
       rw [cAX]
       have h:=cbsX p q e a t P0 ha11 hpP hqP h12 qq
       simp only [zAX] at ⊢
       rw [h]
     rw [hsplit,hcntQ]
     omega
   have hblocks:=cbkX p q e P0 F0 a qq ha11 hpP hqP h12 hsum
   have hEb:=moPX (bsX p q e P0 0 (List.replicate 11 0))
     P0 F0 num den 10 1 (List.replicate 11 (-1000000)) (by simp)
     a qq (by omega) (by omega) hqq
   have hEw:=wsPX p q num den e (aqX P0 a qq) P0 0 0
     (-1000000) t ht1 (by omega)
   simp only [zAX] at hEw
   have hMWaq:=hMW (aqX P0 a qq) (Nat.mod_lt _ (by norm_num))
   have hden:den*S.card≤den*cX p q e a 0 K:=
     Nat.mul_le_mul_left den hcard
   rw [hcnt] at hden
   have hInt:(den:ℤ)*(S.card:ℤ)
      ≤(num:ℤ)*(K:ℤ)+(limit:ℤ):=by
     have h1:(den:ℤ)*(S.card:ℤ)
        ≤(den:ℤ)*((Q*(10*F0)
          +cX p q e a 0 (P0*qq)
          +cX p q e (aqX P0 a qq) 0 t:ℕ):ℤ):=by
       exact_mod_cast hden
     have h2:(den:ℤ)*((Q*(10*F0):ℕ):ℤ)
        =(num:ℤ)*((11*P0*Q:ℕ):ℤ):=by
       have hd:(den:ℤ)*((10*F0:ℕ):ℤ)
          =(num:ℤ)*((11*P0:ℕ):ℤ):=by exact_mod_cast hdens
       calc (den:ℤ)*((Q*(10*F0):ℕ):ℤ)
          =(Q:ℤ)*((den:ℤ)*((10*F0:ℕ):ℤ)):=by
             push_cast
             ring
         _=(Q:ℤ)*((num:ℤ)*((11*P0:ℕ):ℤ)):=by
             rw [hd]
         _=(num:ℤ)*((11*P0*Q:ℕ):ℤ):=by
             push_cast
             ring
     have h3:(den:ℤ)*(cX p q e a 0 (P0*qq):ℤ)
        +(den:ℤ)*(bdX
             (bsX p q e P0 0 (List.replicate 11 0)) P0 a qq:ℤ)
        =(den:ℤ)*((F0*qq:ℕ):ℤ):=by
       have hb:cX p q e a 0 (P0*qq)
          +bdX (bsX p q e P0 0 (List.replicate 11 0))
             P0 a qq=F0*qq:=by
         have e1:qq*F0=F0*qq:=by ring
         omega
       have hnat:den*cX p q e a 0 (P0*qq)
          +den*bdX
             (bsX p q e P0 0 (List.replicate 11 0)) P0 a qq
          =den*(F0*qq):=by
         rw [← Nat.mul_add,hb]
       exact_mod_cast hnat
     have hK':(num:ℤ)*(K:ℤ)
        =(num:ℤ)*((11*P0*Q:ℕ):ℤ)
          +(num:ℤ)*(P0:ℤ)*(qq:ℤ)
          +(num:ℤ)*(t:ℤ):=by
       rw [hK,hr_eq]
       push_cast
       ring
     simp only [Nat.sub_zero] at hEw
     push_cast at h1 h2 h3 hEb hEw hK'
     simp only [List.replicate_succ,List.replicate_zero] at hMWaq
     linarith [h1,h2,h3,hEb,hEw,hMWaq,hK']
   exact_mod_cast hInt
theorem fspX (p q P0 F0 num den limit:ℕ)
   (hP0pos:0< P0) (h12:12∣P0) (h3P:3∣P0)
   (hpP:p=0∨p∣P0) (hqP:q=0∨q∣P0)
   (hv:P0 % 11=1∨P0 % 11=2∨P0 % 11=5∨P0 % 11=7)
   (hdens:den*(10*F0)=num*(11*P0))
   (hcheck:∀e:ℕ,e< P0→uX p q e=true →
     ckX p q P0 F0 num den limit e=true)
   (L:Finset ℕ) (f:ℕ→ℕ) (Y d:ℕ)
   (h43:∀ℓ∈L,43≤ℓ)
   (hmod:∀ℓ∈L,ℓ % 24=1∨ℓ % 24=11∨ℓ % 24=17
    ∨ℓ % 24=19)
   (hpℓ:p=0∨∀ℓ∈L,ℓ % p≠0)
   (hqℓ:q=0∨∀ℓ∈L,ℓ % q≠0)
   (h11ℓ:∀ℓ∈L,ℓ % 11≠0)
   (hdvd:∀ℓ∈L,f ℓ=d→2*d∣ℓ-1)
   (hodd:Odd d) (h3:¬ 3∣d)
   (hp:p=0∨¬ p∣d) (hq:q=0∨¬ q∣d)
   (h11:¬ 11∣d) :
   den*((L.filter (fun ℓ => ℓ≤Y)).filter
       (fun ℓ => f ℓ=d)).card
    ≤num*(Y/(2*d))+limit:=by
 have hdpos:0< d:=by
   obtain ⟨t,ht⟩:=hodd
   omega
 set S:=(L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)
   with hS
 set T:=S.image (fun ℓ => (ℓ-1)/(2*d)) with hT
 have hTcard:T.card=S.card:=by
   apply Finset.card_image_of_injOn
   intro ℓ hℓ ℓ' hℓ' heq
   have hℓL:ℓ∈L:=
     (mem_filter.mp (mem_filter.mp hℓ).1).1
   have hℓf:f ℓ=d:=(mem_filter.mp hℓ).2
   have hℓ'L:ℓ'∈L:=
     (mem_filter.mp (mem_filter.mp hℓ').1).1
   have hℓ'f:f ℓ'=d:=(mem_filter.mp hℓ').2
   obtain ⟨k,hk⟩:=hdvd ℓ hℓL hℓf
   obtain ⟨k',hk'⟩:=hdvd ℓ' hℓ'L hℓ'f
   have hℓ43:=h43 ℓ hℓL
   have hℓ'43:=h43 ℓ' hℓ'L
   have hkdiv:(ℓ-1)/(2*d)=k:=by
     rw [hk]
     exact Nat.mul_div_cancel_left k (by omega)
   have hk'div:(ℓ'-1)/(2*d)=k':=by
     rw [hk']
     exact Nat.mul_div_cancel_left k' (by omega)
   change (ℓ-1)/(2*d)=(ℓ'-1)/(2*d) at heq
   rw [hkdiv,hk'div] at heq
   have hℓeq:ℓ=2*d*k+1:=by omega
   have hℓ'eq:ℓ'=2*d*k'+1:=by omega
   rw [heq] at hℓeq
   omega
 have hTprop:∀k∈T,1≤k∧k≤Y/(2*d) ∧
     hX p q d k=true∧(2*d*k+1) % 11≠0:=by
   intro k hk
   obtain ⟨ℓ,hℓ,hkℓ⟩:=mem_image.mp hk
   have hℓL:ℓ∈L:=
     (mem_filter.mp (mem_filter.mp hℓ).1).1
   have hℓY:ℓ≤Y:=(mem_filter.mp (mem_filter.mp hℓ).1).2
   have hℓf:f ℓ=d:=(mem_filter.mp hℓ).2
   obtain ⟨k0,hk0⟩:=hdvd ℓ hℓL hℓf
   have hℓ43:=h43 ℓ hℓL
   have hkdiv:(ℓ-1)/(2*d)=k0:=by
     rw [hk0]
     exact Nat.mul_div_cancel_left k0 (by omega)
   have hkk:k=k0:=by
     change (ℓ-1)/(2*d)=k at hkℓ
     rw [← hkℓ,hkdiv]
   rw [hkk]
   have hℓeq:ℓ=2*d*k0+1:=by omega
   have hk0pos:1≤k0:=by
     by_contra h
     interval_cases k0
     simp at hℓeq
     omega
   refine ⟨hk0pos,?_,?_,?_⟩
   · rw [Nat.le_div_iff_mul_le (by omega:0< 2*d)]
     have e:k0*(2*d)=2*d*k0:=by ring
     omega
   · show hX p q d k0=true
     have e:2*d*k0+1=ℓ:=by omega
     unfold hX
     rw [e]
     have hp':!(ℓ % p==0)=true:=by
       rcases hpℓ with rfl | h
       · simp [Nat.mod_zero,show ℓ≠0 by omega]
       · simp [h ℓ hℓL]
     have hq':!(ℓ % q==0)=true:=by
       rcases hqℓ with rfl | h
       · simp [Nat.mod_zero,show ℓ≠0 by omega]
       · simp [h ℓ hℓL]
     have h24:((ℓ % 24==1)||(ℓ % 24==11)
        ||(ℓ % 24==17)||(ℓ % 24==19))=true:=by
       rcases hmod ℓ hℓL with h | h | h | h <;> simp [h]
     exact Bool.and_eq_true_iff.mpr
       ⟨Bool.and_eq_true_iff.mpr ⟨h24,hp'⟩,hq'⟩
   · have e:2*d*k0+1=ℓ:=by omega
     rw [e]
     exact h11ℓ ℓ hℓL
 have h:=spX p q P0 F0 num den limit hP0pos h12 h3P hpP hqP
   hv hdens hcheck d T (Y/(2*d)) hodd h3 hp hq h11 hTprop
 rw [hTcard] at h
 exact h
theorem g5711aX:sgX 5 7 420 96 16 77 462 60 0=true:=by
 decide +kernel
theorem g5711bX:sgX 5 7 420 96 16 77 462 60 60=true:=by
 decide +kernel
theorem g5711cX:sgX 5 7 420 96 16 77 462 60 120=true:=by
 decide +kernel
theorem g5711dX:sgX 5 7 420 96 16 77 462 60 180=true:=by
 decide +kernel
theorem g5711eX:sgX 5 7 420 96 16 77 462 60 240=true:=by
 decide +kernel
theorem g5711fX:sgX 5 7 420 96 16 77 462 60 300=true:=by
 decide +kernel
theorem g5711gX:sgX 5 7 420 96 16 77 462 60 360=true:=by
 decide +kernel
theorem g711X:sgX 7 0 84 24 20 77 308 84 0=true:=by
 decide +kernel
theorem g511X:sgX 5 0 60 16 8 33 132 60 0=true:=by
 decide +kernel
theorem g11X:sgX 0 0 12 4 10 33 99 12 0=true:=by
 decide +kernel
theorem c5711X:∀e:ℕ,e< 420→uX 5 7 e=true →
   ckX 5 7 420 96 16 77 462 e=true:=by
 intro e he _
 by_cases h1:e< 60
 · exact sgPX 5 7 420 96 16 77 462 60 0 e g5711aX
     (by omega) (by omega)
 by_cases h2:e< 120
 · exact sgPX 5 7 420 96 16 77 462 60 60 e g5711bX
     (by omega) (by omega)
 by_cases h3:e< 180
 · exact sgPX 5 7 420 96 16 77 462 60 120 e g5711cX
     (by omega) (by omega)
 by_cases h4:e< 240
 · exact sgPX 5 7 420 96 16 77 462 60 180 e g5711dX
     (by omega) (by omega)
 by_cases h5:e< 300
 · exact sgPX 5 7 420 96 16 77 462 60 240 e g5711eX
     (by omega) (by omega)
 by_cases h6:e< 360
 · exact sgPX 5 7 420 96 16 77 462 60 300 e g5711fX
     (by omega) (by omega)
 · exact sgPX 5 7 420 96 16 77 462 60 360 e g5711gX
     (by omega) (by omega)
theorem c711X:∀e:ℕ,e< 84→uX 7 0 e=true →
   ckX 7 0 84 24 20 77 308 e=true:=by
 intro e he _
 exact sgPX 7 0 84 24 20 77 308 84 0 e g711X (by omega)
   (by omega)
theorem c511X:∀e:ℕ,e< 60→uX 5 0 e=true →
   ckX 5 0 60 16 8 33 132 e=true:=by
 intro e he _
 exact sgPX 5 0 60 16 8 33 132 60 0 e g511X (by omega)
   (by omega)
theorem c11X:∀e:ℕ,e< 12→uX 0 0 e=true →
   ckX 0 0 12 4 10 33 99 e=true:=by
 intro e he _
 exact sgPX 0 0 12 4 10 33 99 12 0 e g11X (by omega)
   (by omega)
theorem f5711X (L:Finset ℕ) (f:ℕ→ℕ) (Y d:ℕ)
   (h43:∀ℓ∈L,43≤ℓ)
   (hmod:∀ℓ∈L,ℓ % 24=1∨ℓ % 24=11∨ℓ % 24=17
    ∨ℓ % 24=19)
   (hmod5:∀ℓ∈L,ℓ % 5≠0) (hmod7:∀ℓ∈L,ℓ % 7≠0)
   (hmod11:∀ℓ∈L,ℓ % 11≠0)
   (hdvd:∀ℓ∈L,f ℓ=d→2*d∣ℓ-1)
   (hodd:Odd d) (h3:¬ 3∣d) (h5:¬ 5∣d) (h7:¬ 7∣d)
   (h11:¬ 11∣d) :
   ((L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)).card
   ≤8*Y/(77*d)+6:=by
 have h:=fspX 5 7 420 96 16 77 462 (by norm_num)
   (by norm_num) (by norm_num) (Or.inr (by norm_num))
   (Or.inr (by norm_num)) (by norm_num) (by norm_num) c5711X
   L f Y d h43 hmod (Or.inr hmod5) (Or.inr hmod7) hmod11 hdvd
   hodd h3 (Or.inr h5) (Or.inr h7) h11
 have hdpos:0< d:=by
   obtain ⟨t,ht⟩:=hodd
   omega
 have h16:16*(Y/(2*d))≤ 8*Y/d:=by
   rw [Nat.le_div_iff_mul_le hdpos]
   have h1:(Y/(2*d))*(2*d)≤Y:=
     Nat.div_mul_le_self Y (2*d)
   nlinarith [h1]
 have e:8*Y/(77*d)=(8*Y/d)/77:=by
   rw [Nat.div_div_eq_div_mul]
   congr 1
   ring
 rw [e]
 omega
theorem f711X (L:Finset ℕ) (f:ℕ→ℕ) (Y d:ℕ)
   (h43:∀ℓ∈L,43≤ℓ)
   (hmod:∀ℓ∈L,ℓ % 24=1∨ℓ % 24=11∨ℓ % 24=17
    ∨ℓ % 24=19)
   (hmod7:∀ℓ∈L,ℓ % 7≠0) (hmod11:∀ℓ∈L,ℓ % 11≠0)
   (hdvd:∀ℓ∈L,f ℓ=d→2*d∣ℓ-1)
   (hodd:Odd d) (h3:¬ 3∣d) (h7:¬ 7∣d) (h11:¬ 11∣d) :
   ((L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)).card
   ≤10*Y/(77*d)+4:=by
 have h:=fspX 7 0 84 24 20 77 308 (by norm_num)
   (by norm_num) (by norm_num) (Or.inr (by norm_num))
   (Or.inl rfl) (by norm_num) (by norm_num) c711X
   L f Y d h43 hmod (Or.inr hmod7) (Or.inl rfl) hmod11 hdvd
   hodd h3 (Or.inr h7) (Or.inl rfl) h11
 have hdpos:0< d:=by
   obtain ⟨t,ht⟩:=hodd
   omega
 have h20:20*(Y/(2*d))≤ 10*Y/d:=by
   rw [Nat.le_div_iff_mul_le hdpos]
   have h1:(Y/(2*d))*(2*d)≤Y:=
     Nat.div_mul_le_self Y (2*d)
   nlinarith [h1]
 have e:10*Y/(77*d)=(10*Y/d)/77:=by
   rw [Nat.div_div_eq_div_mul]
   congr 1
   ring
 rw [e]
 omega
theorem f511X (L:Finset ℕ) (f:ℕ→ℕ) (Y d:ℕ)
   (h43:∀ℓ∈L,43≤ℓ)
   (hmod:∀ℓ∈L,ℓ % 24=1∨ℓ % 24=11∨ℓ % 24=17
    ∨ℓ % 24=19)
   (hmod5:∀ℓ∈L,ℓ % 5≠0) (hmod11:∀ℓ∈L,ℓ % 11≠0)
   (hdvd:∀ℓ∈L,f ℓ=d→2*d∣ℓ-1)
   (hodd:Odd d) (h3:¬ 3∣d) (h5:¬ 5∣d) (h11:¬ 11∣d) :
   ((L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)).card
   ≤4*Y/(33*d)+4:=by
 have h:=fspX 5 0 60 16 8 33 132 (by norm_num)
   (by norm_num) (by norm_num) (Or.inr (by norm_num))
   (Or.inl rfl) (by norm_num) (by norm_num) c511X
   L f Y d h43 hmod (Or.inr hmod5) (Or.inl rfl) hmod11 hdvd
   hodd h3 (Or.inr h5) (Or.inl rfl) h11
 have hdpos:0< d:=by
   obtain ⟨t,ht⟩:=hodd
   omega
 have h8:8*(Y/(2*d))≤ 4*Y/d:=by
   rw [Nat.le_div_iff_mul_le hdpos]
   have h1:(Y/(2*d))*(2*d)≤Y:=
     Nat.div_mul_le_self Y (2*d)
   nlinarith [h1]
 have e:4*Y/(33*d)=(4*Y/d)/33:=by
   rw [Nat.div_div_eq_div_mul]
   congr 1
   ring
 rw [e]
 omega
theorem f11X (L:Finset ℕ) (f:ℕ→ℕ) (Y d:ℕ)
   (h43:∀ℓ∈L,43≤ℓ)
   (hmod:∀ℓ∈L,ℓ % 24=1∨ℓ % 24=11∨ℓ % 24=17
    ∨ℓ % 24=19)
   (hmod11:∀ℓ∈L,ℓ % 11≠0)
   (hdvd:∀ℓ∈L,f ℓ=d→2*d∣ℓ-1)
   (hodd:Odd d) (h3:¬ 3∣d) (h11:¬ 11∣d) :
   ((L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)).card
   ≤5*Y/(33*d)+3:=by
 have h:=fspX 0 0 12 4 10 33 99 (by norm_num)
   (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl)
   (by norm_num) (by norm_num) c11X
   L f Y d h43 hmod (Or.inl rfl) (Or.inl rfl) hmod11 hdvd
   hodd h3 (Or.inl rfl) (Or.inl rfl) h11
 have hdpos:0< d:=by
   obtain ⟨t,ht⟩:=hodd
   omega
 have h10:10*(Y/(2*d))≤ 5*Y/d:=by
   rw [Nat.le_div_iff_mul_le hdpos]
   have h1:(Y/(2*d))*(2*d)≤Y:=
     Nat.div_mul_le_self Y (2*d)
   nlinarith [h1]
 have e:5*Y/(33*d)=(5*Y/d)/33:=by
   rw [Nat.div_div_eq_div_mul]
   congr 1
   ring
 rw [e]
 omega
theorem slX (A B C1 A2 B2 C2 Y d u:ℕ)
   (hsp:u≤A*Y/(B*d)+C1) (hsl:7*u≤d+6)
   (hB:B2=7*B) (hA:A2=A) (hC:C1≤C2+1)
   (hC':C2≤C1)
   (hC2:3≤C2) (hBpos:0< B)
   (hsmall:u=C2+1→1≤Nat.sqrt (A2*Y/B2)) :
   u≤Nat.sqrt (A2*Y/B2)+C2:=by
 by_cases hu:u≤C2
 · omega
 obtain ⟨n,hn⟩:∃n,u=C2+n:=⟨u-C2,by omega⟩
 subst hn
 by_cases hn1:n≤ 1
 · have h:=hsmall (by omega)
   omega
 · have hdpos:0< d:=by omega
   generalize hXdef:A*Y/(B*d)=X at hsp
   have hδ:n-(C1-C2)≤X:=by omega
   have h1:(n-(C1-C2))*(B*d)≤A*Y:=
     (Nat.le_div_iff_mul_le (Nat.mul_pos hBpos hdpos)).mp
       (by rw [hXdef];exact hδ)
   have h2:7*n+(7*C2-6)≤d:=by omega
   have h3:=Nat.mul_le_mul_left ((n-(C1-C2))*B) h2
   have hkey:B2*(n*n)≤A2*Y:=by
     rw [hB,hA]
     obtain ⟨δ,hδeq,hδ1⟩:∃δ:ℕ,C1-C2=δ∧δ≤ 1:=
       ⟨C1-C2,rfl,by omega⟩
     rw [hδeq] at h1 h3
     have h4:=Nat.mul_le_mul_left B
       (show 7*n*n≤(n-δ)*(7*n+(7*C2-6)) by
         obtain ⟨m,hm⟩:∃m:ℕ,n=m+2:=⟨n-2,by omega⟩
         have hmono:(m+1)*(7*n+15)
            ≤(n-δ)*(7*n+(7*C2-6)):=
           Nat.mul_le_mul (by omega) (by omega)
         rw [hm] at hmono ⊢
         ring_nf at hmono ⊢
         linarith [hmono])
     have h5:(n-δ)*B*(7*n+(7*C2-6))≤A*Y:=
       le_trans h3 (by
         rw [show (n-δ)*B*d=(n-δ)*(B*d) by ring]
         exact h1)
     have h6:B*(7*n*n)≤A*Y:=
       le_trans h4 (by
         rw [show B*((n-δ)*(7*n+(7*C2-6)))
          =(n-δ)*B*(7*n+(7*C2-6)) by ring]
         exact h5)
     rw [show 7*B*(n*n)=B*(7*n*n) by ring]
     exact h6
   have h8:n*n≤A2*Y/B2:=by
     rw [Nat.le_div_iff_mul_le (by omega:0< B2)]
     nlinarith [hkey]
   have h9:n≤Nat.sqrt (A2*Y/B2):=by
     rw [Nat.le_sqrt]
     exact h8
   omega
theorem s5711X (Y d u:ℕ) (hsp:u≤ 8*Y/(77*d)+6)
   (hsp5:u≤ 2*Y/(15*d)+2) (hsl:7*u≤d+6) :
   u≤Nat.sqrt (8*Y/539)+5:=by
 apply slX 8 77 6 8 539 5 Y d u hsp hsl (by norm_num) rfl
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 intro hu
 have hdpos:0< d:=by omega
 have h1:4≤ 2*Y/(15*d):=by omega
 have h2:4*(15*d)≤ 2*Y:=
   (Nat.le_div_iff_mul_le (by omega:0< 15*d)).mp h1
 rw [Nat.le_sqrt]
 omega
theorem s711X (Y d u:ℕ) (hsp:u≤ 10*Y/(77*d)+4)
   (hsp7:u≤Y/(7*d)+2) (hsl:7*u≤d+6) :
   u≤Nat.sqrt (10*Y/539)+3:=by
 apply slX 10 77 4 10 539 3 Y d u hsp hsl (by norm_num) rfl
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 intro hu
 have hdpos:0< d:=by omega
 have h1:2≤Y/(7*d):=by omega
 have h2:2*(7*d)≤Y:=
   (Nat.le_div_iff_mul_le (by omega:0< 7*d)).mp h1
 rw [Nat.le_sqrt]
 omega
theorem s511X (Y d u:ℕ) (hsp:u≤ 4*Y/(33*d)+4)
   (hsp5:u≤ 2*Y/(15*d)+2) (hsl:7*u≤d+6) :
   u≤Nat.sqrt (4*Y/231)+3:=by
 apply slX 4 33 4 4 231 3 Y d u hsp hsl (by norm_num) rfl
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 intro hu
 have hdpos:0< d:=by omega
 have h1:2≤ 2*Y/(15*d):=by omega
 have h2:2*(15*d)≤ 2*Y:=
   (Nat.le_div_iff_mul_le (by omega:0< 15*d)).mp h1
 rw [Nat.le_sqrt]
 omega
theorem s11X (Y d u:ℕ) (hsp:u≤ 5*Y/(33*d)+3)
   (hsl:7*u≤d+6) :
   u≤Nat.sqrt (5*Y/231)+3:=by
 apply slX 5 33 3 5 231 3 Y d u hsp hsl (by norm_num) rfl
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 intro hu
 have hdpos:0< d:=by omega
 have h1:0≤ 5*Y/(33*d):=by omega
 have h2:22≤d:=by omega
 have h3:1≤ 5*Y/(33*d):=by omega
 have h4:1*(33*d)≤ 5*Y:=
   (Nat.le_div_iff_mul_le (by omega:0< 33*d)).mp h3
 rw [Nat.le_sqrt]
 omega
theorem F5711P:∀(L:Finset ℕ) (Y:ℕ) (D:Finset ℕ) (f:ℕ→ℕ),
   (∀ℓ∈L,43≤ℓ) →
   (∀ℓ∈L,ℓ % 24=1∨ℓ % 24=11∨ℓ % 24=17∨ℓ % 24=19) →
   (∀ℓ∈L,ℓ % 5≠0)→(∀ℓ∈L,ℓ % 7≠0) →
   (∀ℓ∈L,ℓ % 11≠0) →
   (∀d∈D,¬ 3∣d∧Odd d) →
   (∀d:ℕ,∀ℓ∈L,f ℓ=d→2*d∣ℓ-1) →
   (∀d∈D,
     let m:=((L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)).card;
     m≤Y/(6*d)+4∧(¬ 5∣d→m≤ 2*Y/(15*d)+2)
    ∧(¬ 7∣d→m≤Y/(7*d)+2)
    ∧(¬ 5∣d→m≤Nat.sqrt (2*Y/105)+2)
    ∧(¬ 7∣d→m≤Nat.sqrt (Y/49)+2)∧7*m≤d+6∧15*m≤ 2*d+17
    ∧8*m≤d+13∧(483≤d→29*m≤ 2*d+1)∧(1031≤d→33*m≤ 2*d+1)
    ∧(2184≤d→37*m≤ 2*d+1)∧(4599≤d→41*m≤ 2*d+1)
    ∧(9636≤d→45*m≤ 2*d+1)∧(20109≤d→49*m≤ 2*d+1)
    ∧(41828≤d→53*m≤ 2*d+1)∧(86755≤d→57*m≤ 2*d+1)
    ∧(179495≤d→61*m≤ 2*d+1)∧(370574≤d→65*m≤ 2*d+1)
    ∧(763613≤d→69*m≤ 2*d+1)∧(1570869≤d→73*m≤ 2*d+1)
    ∧(6618827≤d→81*m≤ 2*d+1)) →
   ∀d∈D,
     let m:=((L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)).card;
     m≤Y/(6*d)+4∧(¬ 5∣d→m≤ 2*Y/(15*d)+2)
    ∧(¬ 7∣d→m≤Y/(7*d)+2)
    ∧(¬ 5∣d→¬ 7∣d→m≤ 4*Y/(35*d)+4)
    ∧(¬ 5∣d→¬ 7∣d→m≤Nat.sqrt (4*Y/245)+3)
    ∧7*m≤d+6∧15*m≤ 2*d+17∧8*m≤d+13
    ∧(¬ 11∣d→m≤ 5*Y/(33*d)+3)
    ∧(¬ 5∣d→¬ 11∣d→m≤ 4*Y/(33*d)+4)
    ∧(¬ 7∣d→¬ 11∣d→m≤ 10*Y/(77*d)+4)
    ∧(¬ 5∣d→¬ 7∣d→¬ 11∣d→m≤ 8*Y/(77*d)+6)
    ∧(¬ 11∣d→m≤Nat.sqrt (5*Y/231)+3)
    ∧(¬ 5∣d→¬ 11∣d→m≤Nat.sqrt (4*Y/231)+3)
    ∧(¬ 7∣d→¬ 11∣d→m≤Nat.sqrt (10*Y/539)+3)
    ∧(¬ 5∣d→¬ 7∣d→¬ 11∣d→m≤Nat.sqrt (8*Y/539)+5):=by
 intro L Y D f h43 hmod hmod5 hmod7 hmod11 hDp hdvd hfiber d hd
 have hold:=Fiber57Pack L Y D f h43 hmod hmod5 hmod7 hDp hdvd hfiber d hd
 have hdvd':∀ℓ∈L,f ℓ=d→2*d∣ℓ-1:=hdvd d
 have hodd:Odd d:=(hDp d hd).2
 have h3:¬ 3∣d:=(hDp d hd).1
 have hsp11:¬ 11∣d →
     ((L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)).card
     ≤5*Y/(33*d)+3:=
   fun h11 => f11X L f Y d h43 hmod hmod11 hdvd' hodd h3 h11
 have hsp511:¬ 5∣d→¬ 11∣d →
     ((L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)).card
     ≤4*Y/(33*d)+4:=
   fun h5 h11 => f511X L f Y d h43 hmod hmod5 hmod11 hdvd' hodd h3 h5 h11
 have hsp711:¬ 7∣d→¬ 11∣d →
     ((L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)).card
     ≤10*Y/(77*d)+4:=
   fun h7 h11 => f711X L f Y d h43 hmod hmod7 hmod11 hdvd' hodd h3 h7 h11
 have hsp5711:¬ 5∣d→¬ 7∣d→¬ 11∣d →
     ((L.filter (fun ℓ => ℓ≤Y)).filter (fun ℓ => f ℓ=d)).card
     ≤8*Y/(77*d)+6:=
   fun h5 h7 h11 => f5711X L f Y d h43 hmod hmod5 hmod7 hmod11 hdvd' hodd h3 h5 h7 h11
 exact ⟨hold.1,hold.2.1,hold.2.2.1,hold.2.2.2.1,hold.2.2.2.2.1,
   hold.2.2.2.2.2.1,hold.2.2.2.2.2.2.1,hold.2.2.2.2.2.2.2,
   hsp11,hsp511,hsp711,hsp5711,
   fun h11 => s11X Y d _ (hsp11 h11) hold.2.2.2.2.2.1,
   fun h5 h11 => s511X Y d _ (hsp511 h5 h11)
     ((hfiber d hd).2.1 h5) hold.2.2.2.2.2.1,
   fun h7 h11 => s711X Y d _ (hsp711 h7 h11)
     ((hfiber d hd).2.2.1 h7) hold.2.2.2.2.2.1,
   fun h5 h7 h11 => s5711X Y d _ (hsp5711 h5 h7 h11)
     ((hfiber d hd).2.1 h5) hold.2.2.2.2.2.1⟩
theorem RTermSum8:∀(L:Finset ℕ) (s:ℕ) (D':Finset ℕ) (f':ℕ→ℕ),
   (∀ℓ∈L,43≤ℓ) →
   (∀ℓ∈L,ℓ % 24=1∨ℓ % 24=11∨ℓ % 24=17∨ℓ % 24=19) →
   (∀ℓ∈L,ℓ % 5≠0) →
   (∀ℓ∈L,ℓ % 7≠0) →
   (∀ℓ∈L,ℓ % 11≠0) →
   (∀d∈D',7≤d∧¬ 3∣d∧Odd d) →
   (∀ℓ∈L,f' ℓ∈D'∧ℓ∣2^(f' ℓ)+1∧2*f' ℓ∣ℓ-1) →
     (∀d∈D',7*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤d+6) →
     (∀d∈D',15*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+17) →
     (∀d∈D',8*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤d+13) →
     (∀d∈D',483≤d→29*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',1031≤d→33*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',2184≤d→37*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',4599≤d→41*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',9636≤d→45*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',20109≤d→49*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',41828≤d→53*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',86755≤d→57*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',179495≤d→61*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',370574≤d→65*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',763613≤d→69*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',1570869≤d→73*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (∀d∈D',6618827≤d→81*((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤2*d+1) →
     (L.filter (fun ℓ=>ℓ≤ 10*s^2)).card≤∑ d∈D',TD8 s d:=by
 intro L s D' f' h43 hmod hmod5 hmod7 hmod11 hDp' hfD'
   g7 g15 g8 g29 g33 g37 g41 g45 g49 g53 g57 g61 g65 g69 g73 g81
 have hpart:(∑ d∈D',((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter
       (fun ℓ=>f' ℓ=d)).card)
    =(L.filter (fun ℓ=>ℓ≤ 10*s^2)).card:=
   (card_eq_sum_card_fiberwise (fun ℓ hℓ=>
     (hfD' ℓ (mem_filter.mp hℓ).1).1)).symm
 rw [← hpart]
 apply sum_le_sum
 intro d hd
 obtain ⟨hd7,hd3,hdodd⟩:=hDp' d hd
 have hdvd:∀ℓ∈L,f' ℓ=d→2*d∣ℓ-1:=
   fun ℓ hℓ hfeq => by
     have h:=(hfD' ℓ hℓ).2.2
     rw [hfeq] at h
     exact h
 have hsp:=RSpace L f' (10*s^2) d hmod hdvd hdodd hd3
 have hsqrt:=RSlope (10*s^2) d _ hsp (g7 d hd)
 have hcap:=RCap13 d _ (g7 d hd) (g15 d hd) (g8 d hd)
   (fun h=>g29 d hd h) (fun h=>g33 d hd h) (fun h=>g37 d hd h) (fun h=>g41 d hd h) (fun h=>g45 d hd h) (fun h=>g49 d hd h) (fun h=>g53 d hd h) (fun h=>g57 d hd h) (fun h=>g61 d hd h) (fun h=>g65 d hd h) (fun h=>g69 d hd h) (fun h=>g73 d hd h) (fun h=>g81 d hd h)
 have hRT:((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter
       (fun ℓ=>f' ℓ=d)).card≤RT s d:=by
   show _≤ min (min (10*s^2/(6*d)+4) (Nat.sqrt (10*s^2/42)+5))
     (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8)
       (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71)
       (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248)
       (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893)
       (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273)
       (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149)
       (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532)
       (max ((2*d+1)/81) 181337))))))))))))))))
   exact le_min (le_min hsp hsqrt) hcap
 have hTD57:((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter (fun ℓ=>f' ℓ=d)).card≤TD57 s d:=by
   by_cases h5:5∣d
   · by_cases h7:7∣d
     · rw [TD57,if_pos h5,if_pos h7]
       exact hRT
     · rw [TD57,if_pos h5,if_neg h7]
       show _≤RT7S s d
       have hsp7:=SharpSpace7 L f' (10*s^2) d h43 hmod hmod7 hdvd
         hdodd hd3 h7
       have hsqrt7:=M7SlopeS (10*s^2) d _ hsp7 (g7 d hd)
       exact le_min hRT (le_min hsp7 hsqrt7)
   · have hsp5:=SharpSpace5 L f' (10*s^2) d h43 hmod hmod5 hdvd
       hdodd hd3 h5
     have hsqrt5:=M5SlopeS (10*s^2) d _ hsp5 (g7 d hd)
     have hRT5:((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter
           (fun ℓ=>f' ℓ=d)).card≤RT5S s d:=by
       show _≤ min (min (10*s^2/(6*d)+4)
           (min (Nat.sqrt (10*s^2/42)+5)
             (min (2*(10*s^2)/(15*d)+2) (Nat.sqrt (2*(10*s^2)/105)+2))))
         (min ((d+6)/7) (min ((2*d+17)/15) (min ((d+13)/8)
           (min (max ((2*d+1)/29) 61) (min (max ((2*d+1)/33) 71)
           (min (max ((2*d+1)/37) 132) (min (max ((2*d+1)/41) 248)
           (min (max ((2*d+1)/45) 470) (min (max ((2*d+1)/49) 893)
           (min (max ((2*d+1)/53) 1707) (min (max ((2*d+1)/57) 3273)
           (min (max ((2*d+1)/61) 6298) (min (max ((2*d+1)/65) 12149)
           (min (max ((2*d+1)/69) 23495) (min (max ((2*d+1)/73) 45532)
           (max ((2*d+1)/81) 181337))))))))))))))))
       exact le_min (le_min hsp (le_min hsqrt (le_min hsp5 hsqrt5))) hcap
     by_cases h7:7∣d
     · rw [TD57,if_neg h5,if_pos h7]
       exact hRT5
     · rw [TD57,if_neg h5,if_neg h7]
       show _≤RT57S s d
       have hsp7:=SharpSpace7 L f' (10*s^2) d h43 hmod hmod7 hdvd
         hdodd hd3 h7
       have hsqrt7:=M7SlopeS (10*s^2) d _ hsp7 (g7 d hd)
       have hsp57:=SharpSpace57 L f' (10*s^2) d h43 hmod hmod5 hmod7
         hdvd hdodd hd3 h5 h7
       have hsqrt57:((L.filter (fun ℓ=>ℓ≤ 10*s^2)).filter
             (fun ℓ=>f' ℓ=d)).card
          ≤Nat.sqrt (4*(10*s^2)/245)+4:=by
         have h:=M57Slope (10*s^2) d _ hsp57 hsp5 (g7 d hd)
         omega
       exact le_min hRT5 (le_min hsp7 (le_min hsqrt7
         (le_min hsp57 hsqrt57)))
 by_cases h11:11∣d
 · unfold TD8
   rw [if_pos h11]
   exact le_min hTD57 hTD57
 · unfold TD8
   rw [if_neg h11]
   apply le_min hTD57
   by_cases h5:5∣d
   · by_cases h7:7∣d
     · rw [if_pos h5,if_pos h7]
       have hsp:=f11X L f' (10*s^2) d h43 hmod hmod11 hdvd hdodd hd3 h11
       exact le_min hsp (s11X (10*s^2) d _ hsp (g7 d hd))
     · rw [if_pos h5,if_neg h7]
       have hsp:=f711X L f' (10*s^2) d h43 hmod hmod7 hmod11 hdvd hdodd hd3 h7 h11
       have hsp7:=SharpSpace7 L f' (10*s^2) d h43 hmod hmod7 hdvd hdodd hd3 h7
       exact le_min hsp (s711X (10*s^2) d _ hsp hsp7 (g7 d hd))
   · have hsp5:=SharpSpace5 L f' (10*s^2) d h43 hmod hmod5 hdvd hdodd hd3 h5
     by_cases h7:7∣d
     · rw [if_neg h5,if_pos h7]
       have hsp:=f511X L f' (10*s^2) d h43 hmod hmod5 hmod11 hdvd hdodd hd3 h5 h11
       exact le_min hsp (s511X (10*s^2) d _ hsp hsp5 (g7 d hd))
     · rw [if_neg h5,if_neg h7]
       have hsp:=f5711X L f' (10*s^2) d h43 hmod hmod5 hmod7 hmod11 hdvd hdodd hd3 h5 h7 h11
       exact le_min hsp (s5711X (10*s^2) d _ hsp hsp5 (g7 d hd))
theorem hTA:∀x a b c d e f g h:ℕ,
   (x≤h→x≤ min x a+(b-a)+(c-a)+(e-a)+(d+a-b-c)+(f+a-b-e)+(g+a-c-e)+(h-g-f-d+e+c+b-a))
   ∧(x≤d→x≤ min x a+(b-a)+(c-a)+(d+a-b-c))
   ∧(x≤f→x≤ min x a+(b-a)+(e-a)+(f+a-b-e))
   ∧(x≤b→x≤ min x a+(b-a))
   ∧(x≤g→x≤ min x a+(c-a)+(e-a)+(g+a-c-e))
   ∧(x≤c→x≤ min x a+(c-a))
   ∧(x≤e→x≤ min x a+(e-a))
   ∧(x≤a→x≤ min x a):=by
 intros
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro h1 <;> omega
theorem hSA:∀S M a b c d e f g h w5 w7 w11 w35 w55 w77 w385
   n5 n7 n11 n35 n55 n77 n385:ℕ,
   S≤M+n5*(b-a)+n7*(c-a)+n11*(e-a)+n35*(d+a-b-c)+n55*(f+a-b-e)
     +n77*(g+a-c-e)+n385*(h-g-f-d+e+c+b-a)
   →n5*(b-a)≤w5*(b-a)→n7*(c-a)≤w7*(c-a)→n11*(e-a)≤w11*(e-a)
   →n35*(d+a-b-c)≤w35*(d+a-b-c)→n55*(f+a-b-e)≤w55*(f+a-b-e)
   →n77*(g+a-c-e)≤w77*(g+a-c-e)
   →n385*(h-g-f-d+e+c+b-a)≤w385*(h-g-f-d+e+c+b-a)
   →S≤M+w5*(b-a)+w7*(c-a)+w11*(e-a)+w35*(d+a-b-c)+w55*(f+a-b-e)
     +w77*(g+a-c-e)+w385*(h-g-f-d+e+c+b-a):=by
 intros
 omega
theorem hFA:∀card S M a b c d e f g h x5 x7 x10
   w w5 w7 w11 w35 w55 w77 w385 L1 L2 L3:ℕ,
   card≤S
   →S≤M+w5*(b-a)+w7*(c-a)+w11*(e-a)+w35*(d+a-b-c)+w55*(f+a-b-e)
     +w77*(g+a-c-e)+w385*(h-g-f-d+e+c+b-a)
   →M≤(w-min w L1)*min x5 a+(min w L1-min w L2)*min x7 a
     +(min w L2-min w L3)*min x10 a+min w L3*a
   →card≤(w-min w L1)*min x5 a+(min w L1-min w L2)*min x7 a
     +(min w L2-min w L3)*min x10 a+min w L3*a
     +w5*(b-a)+w7*(c-a)+w11*(e-a)+w35*(d+a-b-c)+w55*(f+a-b-e)
     +w77*(g+a-c-e)+w385*(h-g-f-d+e+c+b-a):=by
 intro card S M a b c d e f g h x5 x7 x10 w w5 w7 w11 w35 w55 w77 w385 L1 L2 L3 hg hsum hgen
 exact le_trans hg (le_trans hsum (by gcongr))
theorem RCS8:∀(B:ℕ) (L D:Finset ℕ) (w w5 w7 w11 w35 w55 w77 w385 s:ℕ),
   (L.filter (fun ℓ=>ℓ≤10*s^2)).card≤∑ d∈D,TD8 s d →
   (D.filter (fun d=>5∣d)).card≤w5 →
   (D.filter (fun d=>7∣d)).card≤w7 →
   (D.filter (fun d=>11∣d)).card≤w11 →
   (D.filter (fun d=>35∣d)).card≤w35 →
   (D.filter (fun d=>55∣d)).card≤w55 →
   (D.filter (fun d=>77∣d)).card≤w77 →
   (D.filter (fun d=>385∣d)).card≤w385 →
   D.card≤w→(D.filter (fun d=>¬ d≤ 5*s)).card≤(8*B+11)/(75*s)+1→
   (D.filter (fun d=>¬ d≤ 7*s)).card≤(8*B+11)/(105*s)+1→
   (D.filter (fun d=>¬ d≤ 10*s)).card≤(8*B+11)/(150*s)+1→0< s→
   (L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RP8 B w w5 w7 w11 w35 w55 w77 w385 s:=by
 intro B L D w w5 w7 w11 w35 w55 w77 w385 s hg hw5 hw7 hw11 hw35 hw55 hw77 hw385 hwD hl5 hl7 hl10 hs
 have hterm:∀d:ℕ,TD8 s d≤ min (TD8 s d) (RC5711 s)
    +(if 5∣d then RC711 s-RC5711 s else 0)
    +(if 7∣d then RC511 s-RC5711 s else 0)
    +(if 11∣d then RC57 s-RC5711 s else 0)
    +(if 35∣d then RC11 s+RC5711 s-RC711 s-RC511 s else 0)
    +(if 55∣d then RC7S s+RC5711 s-RC711 s-RC57 s else 0)
    +(if 77∣d then RC5S s+RC5711 s-RC511 s-RC57 s else 0)
    +(if 385∣d then RC s-RC5S s-RC7S s-RC11 s+RC57 s+RC511 s+RC711 s-RC5711 s else 0):=by
   intro d
   by_cases h5:5∣d <;> by_cases h7:7∣d <;> by_cases h11:11∣d
   · have h35:35∣d:=mulDvdX 5 7 d (by norm_num) h5 h7
     have h55:55∣d:=mulDvdX 5 11 d (by norm_num) h5 h11
     have h77:77∣d:=mulDvdX 7 11 d (by norm_num) h7 h11
     have h385:385∣d:=mulDvdX 35 11 d (by norm_num) h35 h11
     rw [if_pos h5,if_pos h7,if_pos h11,if_pos h35,if_pos h55,if_pos h77,if_pos h385]
     have h1:=le_trans (TD8leTD57 s d) (TD57leRC s d h5 h7)
     exact (hTA (TD8 s d) (RC5711 s) (RC711 s) (RC511 s) (RC11 s) (RC57 s) (RC7S s) (RC5S s) (RC s)).1 h1
   · have h35:35∣d:=mulDvdX 5 7 d (by norm_num) h5 h7
     have h55:¬ 55∣d:=fun h => h11 (dvdMulX 11 5 d h)
     have h77:¬ 77∣d:=fun h => h11 (dvdMulX 11 7 d h)
     have h385:¬ 385∣d:=fun h => h11 (dvdMulX 11 35 d h)
     rw [if_pos h5,if_pos h7,if_neg h11,if_pos h35,if_neg h55,if_neg h77,if_neg h385]
     have h1:=TD8le11 s d h5 h7 h11
     exact (hTA (TD8 s d) (RC5711 s) (RC711 s) (RC511 s) (RC11 s) (RC57 s) (RC7S s) (RC5S s) (RC s)).2.1 h1
   · have h35:¬ 35∣d:=fun h => h7 (dvdMulX 7 5 d h)
     have h55:55∣d:=mulDvdX 5 11 d (by norm_num) h5 h11
     have h77:¬ 77∣d:=fun h => h7 (dvdMulX 7 11 d h)
     have h385:¬ 385∣d:=fun h => h7 (dvdMulX 7 55 d h)
     rw [if_pos h5,if_neg h7,if_pos h11,if_neg h35,if_pos h55,if_neg h77,if_neg h385]
     have h1:=le_trans (TD8leTD57 s d) (TD57leRC7 s d h5 h7)
     exact (hTA (TD8 s d) (RC5711 s) (RC711 s) (RC511 s) (RC11 s) (RC57 s) (RC7S s) (RC5S s) (RC s)).2.2.1 h1
   · have h35:¬ 35∣d:=fun h => h7 (dvdMulX 7 5 d h)
     have h55:¬ 55∣d:=fun h => h11 (dvdMulX 11 5 d h)
     have h77:¬ 77∣d:=fun h => h7 (dvdMulX 7 11 d h)
     have h385:¬ 385∣d:=fun h => h7 (dvdMulX 7 55 d h)
     rw [if_pos h5,if_neg h7,if_neg h11,if_neg h35,if_neg h55,if_neg h77,if_neg h385]
     have h1:=TD8le711 s d h5 h7 h11
     exact (hTA (TD8 s d) (RC5711 s) (RC711 s) (RC511 s) (RC11 s) (RC57 s) (RC7S s) (RC5S s) (RC s)).2.2.2.1 h1
   · have h35:¬ 35∣d:=fun h => h5 (dvdMulX 5 7 d h)
     have h55:¬ 55∣d:=fun h => h5 (dvdMulX 5 11 d h)
     have h77:77∣d:=mulDvdX 7 11 d (by norm_num) h7 h11
     have h385:¬ 385∣d:=fun h => h5 (dvdMulX 5 77 d h)
     rw [if_neg h5,if_pos h7,if_pos h11,if_neg h35,if_neg h55,if_pos h77,if_neg h385]
     have h1:=le_trans (TD8leTD57 s d) (TD57leRC5 s d h5 h7)
     exact (hTA (TD8 s d) (RC5711 s) (RC711 s) (RC511 s) (RC11 s) (RC57 s) (RC7S s) (RC5S s) (RC s)).2.2.2.2.1 h1
   · have h35:¬ 35∣d:=fun h => h5 (dvdMulX 5 7 d h)
     have h55:¬ 55∣d:=fun h => h5 (dvdMulX 5 11 d h)
     have h77:¬ 77∣d:=fun h => h11 (dvdMulX 11 7 d h)
     have h385:¬ 385∣d:=fun h => h5 (dvdMulX 5 77 d h)
     rw [if_neg h5,if_pos h7,if_neg h11,if_neg h35,if_neg h55,if_neg h77,if_neg h385]
     have h1:=TD8le511 s d h5 h7 h11
     exact (hTA (TD8 s d) (RC5711 s) (RC711 s) (RC511 s) (RC11 s) (RC57 s) (RC7S s) (RC5S s) (RC s)).2.2.2.2.2.1 h1
   · have h35:¬ 35∣d:=fun h => h5 (dvdMulX 5 7 d h)
     have h55:¬ 55∣d:=fun h => h5 (dvdMulX 5 11 d h)
     have h77:¬ 77∣d:=fun h => h7 (dvdMulX 7 11 d h)
     have h385:¬ 385∣d:=fun h => h5 (dvdMulX 5 77 d h)
     rw [if_neg h5,if_neg h7,if_pos h11,if_neg h35,if_neg h55,if_neg h77,if_neg h385]
     have h1:=le_trans (TD8leTD57 s d) (TD57leRC57 s d h5 h7)
     exact (hTA (TD8 s d) (RC5711 s) (RC711 s) (RC511 s) (RC11 s) (RC57 s) (RC7S s) (RC5S s) (RC s)).2.2.2.2.2.2.1 h1
   · have h35:¬ 35∣d:=fun h => h5 (dvdMulX 5 7 d h)
     have h55:¬ 55∣d:=fun h => h5 (dvdMulX 5 11 d h)
     have h77:¬ 77∣d:=fun h => h7 (dvdMulX 7 11 d h)
     have h385:¬ 385∣d:=fun h => h5 (dvdMulX 5 77 d h)
     rw [if_neg h5,if_neg h7,if_neg h11,if_neg h35,if_neg h55,if_neg h77,if_neg h385]
     have h1:=TD8le5711 s d h5 h7 h11
     exact (hTA (TD8 s d) (RC5711 s) (RC711 s) (RC511 s) (RC11 s) (RC57 s) (RC7S s) (RC5S s) (RC s)).2.2.2.2.2.2.2 h1
 have hif:∀(P:ℕ→Prop) [DecidablePred P] (c:ℕ),
     (∑ d∈D,(if P d then c else 0))=(D.filter P).card*c:=by
   intro P _ c
   rw [← sum_filter]
   simp [sum_const,smul_eq_mul]
 have hsum:∑ d∈D,TD8 s d≤(∑ d∈D,min (TD8 s d) (RC5711 s))
    +w5*(RC711 s-RC5711 s)+w7*(RC511 s-RC5711 s)+w11*(RC57 s-RC5711 s)
    +w35*(RC11 s+RC5711 s-RC711 s-RC511 s)
    +w55*(RC7S s+RC5711 s-RC711 s-RC57 s)
    +w77*(RC5S s+RC5711 s-RC511 s-RC57 s)
    +w385*(RC s-RC5S s-RC7S s-RC11 s+RC57 s+RC511 s+RC711 s-RC5711 s):=by
   have h1:=sum_le_sum (s:=D) (fun d _=>hterm d)
   rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
     sum_add_distrib,sum_add_distrib,sum_add_distrib,
     sum_add_distrib,
     hif (fun d=>5∣d) _,hif (fun d=>7∣d) _,hif (fun d=>11∣d) _,
     hif (fun d=>35∣d) _,hif (fun d=>55∣d) _,hif (fun d=>77∣d) _,
     hif (fun d=>385∣d) _] at h1
   have ha:=Nat.mul_le_mul_right (RC711 s-RC5711 s) hw5
   have hb:=Nat.mul_le_mul_right (RC511 s-RC5711 s) hw7
   have hc:=Nat.mul_le_mul_right (RC57 s-RC5711 s) hw11
   have hd:=Nat.mul_le_mul_right (RC11 s+RC5711 s-RC711 s-RC511 s) hw35
   have he:=Nat.mul_le_mul_right (RC7S s+RC5711 s-RC711 s-RC57 s) hw55
   have hf:=Nat.mul_le_mul_right (RC5S s+RC5711 s-RC511 s-RC57 s) hw77
   have hgg:=Nat.mul_le_mul_right
     (RC s-RC5S s-RC7S s-RC11 s+RC57 s+RC511 s+RC711 s-RC5711 s) hw385
   exact hSA (∑ d∈D,TD8 s d) (∑ d∈D,min (TD8 s d) (RC5711 s))
     (RC5711 s) (RC711 s) (RC511 s) (RC11 s) (RC57 s) (RC7S s) (RC5S s) (RC s)
     w5 w7 w11 w35 w55 w77 w385
     (D.filter (fun d=>5∣d)).card (D.filter (fun d=>7∣d)).card
     (D.filter (fun d=>11∣d)).card (D.filter (fun d=>35∣d)).card
     (D.filter (fun d=>55∣d)).card (D.filter (fun d=>77∣d)).card
     (D.filter (fun d=>385∣d)).card h1 ha hb hc hd he hf hgg
 have hgen:=RCSgen B D w s (fun d=>min (TD8 s d) (RC5711 s)) (RC5711 s)
   (fun d=>min_le_right _ _)
   (fun a d hd=>le_min (le_trans (min_le_left _ _)
     (le_trans (TD8leTD57 s d) (TD57leSM a s d hd)))
     (min_le_right _ _))
   hwD hl5 hl7 hl10 hs
 show (L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RP8 B w w5 w7 w11 w35 w55 w77 w385 s
 unfold RP8
 exact hFA (L.filter (fun ℓ=>ℓ≤10*s^2)).card (∑ d∈D,TD8 s d)
     (∑ d∈D,min (TD8 s d) (RC5711 s))
     (RC5711 s) (RC711 s) (RC511 s) (RC11 s) (RC57 s) (RC7S s) (RC5S s) (RC s)
     (SM 5 s) (SM 7 s) (SM 10 s) w w5 w7 w11 w35 w55 w77 w385
     ((8*B+11)/(75*s)+1) ((8*B+11)/(105*s)+1) ((8*B+11)/(150*s)+1)
     hg hsum hgen
theorem RTL8:∀(B:ℕ) (L D:Finset ℕ)
   (w w5 w7 w11 w35 w55 w77 w385 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8:ℕ),
   (∏ ℓ∈L,ℓ)≤3^B→(∀ℓ∈L,43≤ℓ)→s1≤ s2→s2≤ s3→s3≤ s4 →
   s4≤ s5→s5≤ s6→s6≤ s7→s7≤ s8→k0≤k1→k1≤k2 →
   k2≤k3→k3≤k4→k4≤k5→k5≤k6→k6≤k7→k7≤k8→
   3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→
   3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→
   3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→
   (∀s:ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card≤RP8 B w w5 w7 w11 w35 w55 w77 w385 s)→
   (∑ ℓ∈ L,if ℓ≤10*s1^2 then k0 else if ℓ≤10*s2^2 then k1
     else if ℓ≤10*s3^2 then k2 else if ℓ≤10*s4^2 then k3
     else if ℓ≤10*s5^2 then k4 else if ℓ≤10*s6^2 then k5
     else if ℓ≤10*s7^2 then k6 else if ℓ≤10*s8^2 then k7 else k8)≤ m*B
  ∧k8*L.card≤ m*B+(k1-k0)*RP8 B w w5 w7 w11 w35 w55 w77 w385 s1
     +(k2-k1)*RP8 B w w5 w7 w11 w35 w55 w77 w385 s2+(k3-k2)*RP8 B w w5 w7 w11 w35 w55 w77 w385 s3
     +(k4-k3)*RP8 B w w5 w7 w11 w35 w55 w77 w385 s4+(k5-k4)*RP8 B w w5 w7 w11 w35 w55 w77 w385 s5
     +(k6-k5)*RP8 B w w5 w7 w11 w35 w55 w77 w385 s6+(k7-k6)*RP8 B w w5 w7 w11 w35 w55 w77 w385 s7
     +(k8-k7)*RP8 B w w5 w7 w11 w35 w55 w77 w385 s8:=by
 intro B L D w w5 w7 w11 w35 w55 w77 w385 m s1 s2 s3 s4 s5 s6 s7 s8
   k0 k1 k2 k3 k4 k5 k6 k7 k8 hprod h43 hs12 hs23 hs34 hs45 hs56 hs67 hs78
   hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
   hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hcard
 exact EBRationalEight L B m (10*s1^2) (10*s2^2) (10*s3^2) (10*s4^2)
   (10*s5^2) (10*s6^2) (10*s7^2) (10*s8^2) k0 k1 k2 k3 k4 k5 k6 k7 k8
   (RP8 B w w5 w7 w11 w35 w55 w77 w385 s1) (RP8 B w w5 w7 w11 w35 w55 w77 w385 s2)
   (RP8 B w w5 w7 w11 w35 w55 w77 w385 s3) (RP8 B w w5 w7 w11 w35 w55 w77 w385 s4)
   (RP8 B w w5 w7 w11 w35 w55 w77 w385 s5) (RP8 B w w5 w7 w11 w35 w55 w77 w385 s6)
   (RP8 B w w5 w7 w11 w35 w55 w77 w385 s7) (RP8 B w w5 w7 w11 w35 w55 w77 w385 s8) hprod h43
   (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs12 2))
   (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs23 2))
   (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs34 2))
   (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs45 2))
   (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs56 2))
   (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs67 2))
   (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hs78 2))
   hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
   hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
   (hcard s1) (hcard s2) (hcard s3) (hcard s4)
   (hcard s5) (hcard s6) (hcard s7) (hcard s8)
theorem RSP8:∀(B:ℕ) (L D:Finset ℕ),
   (∀s:ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card≤∑ d∈D,TD8 s d) →
   (∀w:ℕ,
     1170320*((8*B+11)/5)^4<(w+2)^17
     ∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39→D.card≤w) →
   (∀w5:ℕ,
     1170320*((8*B+11)/25)^4<(w5+2)^17
     ∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39 →
     (D.filter (fun d=>5∣d)).card≤w5) →
   (∀w7:ℕ,
     1170320*((8*B+11)/35)^4<(w7+1)^17
     ∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39 →
     (D.filter (fun d=>7∣d)).card≤w7) →
   (∀w35:ℕ,663*((8*B+11)/175)<50*(w35+1)^4
     ∨1170320*((8*B+11)/175)^4<(w35+1)^17
     ∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39 →
     (D.filter (fun d=>35∣d)).card≤w35) →
   (∀w11:ℕ,663*((8*B+11)/55)<50*(w11+1)^4
     ∨1170320*((8*B+11)/55)^4<(w11+1)^17
     ∨110172446671147734642461*((8*B+11)/55)^8<(w11+1)^39 →
     (D.filter (fun d=>11∣d)).card≤w11) →
   (∀w55:ℕ,663*((8*B+11)/275)<50*(w55+1)^4
     ∨1170320*((8*B+11)/275)^4<(w55+1)^17
     ∨110172446671147734642461*((8*B+11)/275)^8<(w55+1)^39 →
     (D.filter (fun d=>55∣d)).card≤w55) →
   (∀w77:ℕ,663*((8*B+11)/385)<50*(w77+1)^4
     ∨1170320*((8*B+11)/385)^4<(w77+1)^17
     ∨110172446671147734642461*((8*B+11)/385)^8<(w77+1)^39 →
     (D.filter (fun d=>77∣d)).card≤w77) →
   (∀w385:ℕ,663*((8*B+11)/1925)<50*(w385+1)^4
     ∨1170320*((8*B+11)/1925)^4<(w385+1)^17
     ∨110172446671147734642461*((8*B+11)/1925)^8<(w385+1)^39 →
     (D.filter (fun d=>385∣d)).card≤w385) →
   (∀s:ℕ,0< s→(D.filter (fun d=>¬ d≤ 5*s)).card≤(8*B+11)/(75*s)+1) →
   (∀s:ℕ,0< s→(D.filter (fun d=>¬ d≤ 7*s)).card≤(8*B+11)/(105*s)+1) →
   (∀s:ℕ,0< s→(D.filter (fun d=>¬ d≤ 10*s)).card≤(8*B+11)/(150*s)+1) →
   (∏ ℓ∈L,ℓ)≤3^B→(∀ℓ∈L,43≤ℓ) →
   ∀w w5 w7 w11 w35 w55 w77 w385 m s1 s2 s3 s4 s5 s6 s7 s8
     k0 k1 k2 k3 k4 k5 k6 k7 k8:ℕ,∀F:ℕ→ℕ,
   (∀s:ℕ,F s=RP8 B w w5 w7 w11 w35 w55 w77 w385 s) →
   1170320*((8*B+11)/5)^4<(w+2)^17
     ∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 →
   1170320*((8*B+11)/25)^4<(w5+2)^17
     ∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39 →
   1170320*((8*B+11)/35)^4<(w7+1)^17
     ∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39 →
   663*((8*B+11)/175)<50*(w35+1)^4
     ∨1170320*((8*B+11)/175)^4<(w35+1)^17
     ∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39 →
   663*((8*B+11)/55)<50*(w11+1)^4
     ∨1170320*((8*B+11)/55)^4<(w11+1)^17
     ∨110172446671147734642461*((8*B+11)/55)^8<(w11+1)^39 →
   663*((8*B+11)/275)<50*(w55+1)^4
     ∨1170320*((8*B+11)/275)^4<(w55+1)^17
     ∨110172446671147734642461*((8*B+11)/275)^8<(w55+1)^39 →
   663*((8*B+11)/385)<50*(w77+1)^4
     ∨1170320*((8*B+11)/385)^4<(w77+1)^17
     ∨110172446671147734642461*((8*B+11)/385)^8<(w77+1)^39 →
   663*((8*B+11)/1925)<50*(w385+1)^4
     ∨1170320*((8*B+11)/1925)^4<(w385+1)^17
     ∨110172446671147734642461*((8*B+11)/1925)^8<(w385+1)^39 →
   s1≤ s2→s2≤ s3→s3≤ s4→s4≤ s5→s5≤ s6→s6≤ s7→s7≤ s8→
   k0≤k1→k1≤k2→k2≤k3→k3≤k4→k4≤k5→k5≤k6→k6≤k7→k7≤k8→
   3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→
   3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→
   3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→
   (∑ ℓ∈ L,if ℓ≤10*s1^2 then k0 else if ℓ≤10*s2^2 then k1
     else if ℓ≤10*s3^2 then k2 else if ℓ≤10*s4^2 then k3
     else if ℓ≤10*s5^2 then k4 else if ℓ≤10*s6^2 then k5
     else if ℓ≤10*s7^2 then k6 else if ℓ≤10*s8^2 then k7 else k8)≤ m*B
  ∧k8*L.card≤ m*B+(k1-k0)*F s1+(k2-k1)*F s2+(k3-k2)*F s3
     +(k4-k3)*F s4+(k5-k4)*F s5+(k6-k5)*F s6+(k7-k6)*F s7
     +(k8-k7)*F s8:=by
 intro B L D hsumm hzq hzq5 hzq7 hzq35 hzq11 hzq55 hzq77 hzq385 hl5 hl7 hl10 hprod h43
   w w5 w7 w11 w35 w55 w77 w385 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF
   hw hw5 hw7 hw35 hw11 hw55 hw77 hw385 hs12 hs23 hs34 hs45 hs56 hs67 hs78
   hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
   hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
 have hcard:∀s:ℕ,(L.filter (fun ℓ=>ℓ≤10*s^2)).card
     ≤RP8 B w w5 w7 w11 w35 w55 w77 w385 s:=by
   intro s
   by_cases hs:0< s
   · exact RCS8 B L D w w5 w7 w11 w35 w55 w77 w385 s (hsumm s) (hzq5 w5 hw5)
       (hzq7 w7 hw7) (hzq11 w11 hw11) (hzq35 w35 hw35) (hzq55 w55 hw55)
       (hzq77 w77 hw77) (hzq385 w385 hw385) (hzq w hw)
       (hl5 s hs) (hl7 s hs) (hl10 s hs) hs
   · have hs0:s=0:=by omega
     subst hs0
     have hempty:(L.filter (fun ℓ=>ℓ≤10*0^2)).card=0:=by
       rw [Finset.card_eq_zero]
       apply eq_empty_of_forall_notMem
       intro ℓ hℓ
       have h1:=(mem_filter.mp hℓ).1
       have h2:=(mem_filter.mp hℓ).2
       have h3:=h43 ℓ h1
       omega
     rw [hempty]
     exact Nat.zero_le _
 have h:=RTL8 B L D w w5 w7 w11 w35 w55 w77 w385 m s1 s2 s3 s4 s5 s6 s7 s8
   k0 k1 k2 k3 k4 k5 k6 k7 k8 hprod h43 hs12 hs23 hs34 hs45 hs56 hs67 hs78
   hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
   hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hcard
 have hEF:∀s:ℕ,F s=RP8 B w w5 w7 w11 w35 w55 w77 w385 s:=hF
 rw [← hEF s1,← hEF s2,← hEF s3,← hEF s4,← hEF s5,← hEF s6,
   ← hEF s7,← hEF s8] at h
 exact h
theorem SummPack8:∀(L D:Finset ℕ),
   (∀ℓ∈L,43≤ℓ) →
   (∀ℓ∈L,ℓ % 24=1∨ℓ % 24=11∨ℓ % 24=17∨ℓ % 24=19) →
   (∀ℓ∈L,ℓ % 5≠0)→(∀ℓ∈L,ℓ % 7≠0)→(∀ℓ∈L,ℓ % 11≠0) →
   (∀s:ℕ,∃D':Finset ℕ,∃f':ℕ→ℕ,D'=D ∧
     (∀d∈D',7≤d∧¬ 3∣d∧Odd d) ∧
     (∀ℓ∈L,f' ℓ∈D'∧ℓ∣2^(f' ℓ)+1∧2*f' ℓ∣ℓ-1) ∧
     (∀d∈D',
       let m:=((L.filter (fun ℓ => ℓ≤ 10*s^2)).filter
         (fun ℓ => f' ℓ=d)).card;
       m≤ 10*s^2/(6*d)+4∧(¬ 5∣d→m≤ 2*(10*s^2)/(15*d)+2)
      ∧(¬ 7∣d→m≤ 10*s^2/(7*d)+2)
      ∧(¬ 5∣d→m≤Nat.sqrt (2*(10*s^2)/105)+2)
      ∧(¬ 7∣d→m≤Nat.sqrt (10*s^2/49)+2)
      ∧7*m≤d+6∧15*m≤ 2*d+17
      ∧8*m≤d+13∧(483≤d→29*m≤ 2*d+1)
      ∧(1031≤d→33*m≤ 2*d+1)∧(2184≤d→37*m≤ 2*d+1)
      ∧(4599≤d→41*m≤ 2*d+1)∧(9636≤d→45*m≤ 2*d+1)
      ∧(20109≤d→49*m≤ 2*d+1)∧(41828≤d→53*m≤ 2*d+1)
      ∧(86755≤d→57*m≤ 2*d+1)∧(179495≤d→61*m≤ 2*d+1)
      ∧(370574≤d→65*m≤ 2*d+1)∧(763613≤d→69*m≤ 2*d+1)
      ∧(1570869≤d→73*m≤ 2*d+1)
      ∧(6618827≤d→81*m≤ 2*d+1))) →
   ∀s:ℕ,(L.filter (fun ℓ => ℓ≤ 10*s^2)).card
    ≤∑ d∈D,TD8 s d:=by
 intro L D h43 hmod hmod5 hmod7 hmod11 hpack s
 obtain ⟨D',f',hDD,hDp',hfD',hfiber'⟩:=hpack s
 rw [← hDD]
 exact RTermSum8 L s D' f' h43 hmod hmod5 hmod7 hmod11 hDp' hfD'
   (fun d hd => (hfiber' d hd).2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun d hd => (hfiber' d hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
theorem TradeConv8:∀(B:ℕ) (F:ℕ→ℕ) (w w5 w7 w11 w35 w55 w77 w385:ℕ),
   (∀s:ℕ,F s=(let cap:=fun sn sd rn rd C=>Nat.min (Nat.sqrt (sn*s^2/sd)+C) (Nat.min (Nat.max 61 (Nat.sqrt (rn*s^2/(rd*29))+C)) (Nat.min (Nat.max 71 (Nat.sqrt (rn*s^2/(rd*33))+C)) (Nat.min (Nat.max 132 (Nat.sqrt (rn*s^2/(rd*37))+C)) (Nat.min (Nat.max 248 (Nat.sqrt (rn*s^2/(rd*41))+C)) (Nat.min (Nat.max 470 (Nat.sqrt (rn*s^2/(rd*45))+C)) (Nat.min (Nat.max 893 (Nat.sqrt (rn*s^2/(rd*49))+C)) (Nat.min (Nat.max 1707 (Nat.sqrt (rn*s^2/(rd*53))+C)) (Nat.min (Nat.max 3273 (Nat.sqrt (rn*s^2/(rd*57))+C)) (Nat.min (Nat.max 6298 (Nat.sqrt (rn*s^2/(rd*61))+C)) (Nat.min (Nat.max 12149 (Nat.sqrt (rn*s^2/(rd*65))+C)) (Nat.min (Nat.max 23495 (Nat.sqrt (rn*s^2/(rd*69))+C)) (Nat.min (Nat.max 45532 (Nat.sqrt (rn*s^2/(rd*73))+C)) (Nat.max 181337 (Nat.sqrt (rn*s^2/(rd*81))+C))))))))))))));let small:=fun a=>min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (min (max ((2*(a*s)+1)/65) 12149) (min (max ((2*(a*s)+1)/69) 23495) (min (max ((2*(a*s)+1)/73) 45532) (max ((2*(a*s)+1)/81) 181337)))))))))))));let c:=cap 80 539 160 77 5;let c711:=cap 100 539 200 77 3;let c511:=cap 40 231 80 33 3;let c11:=cap 50 231 100 33 3;let c57:=cap 8 49 16 7 3;let c5:=cap 4 21 8 3 2;let c7:=cap 10 49 20 7 2;let e:=cap 5 21 10 3 5;(w-min w ((8*B+11)/(75*s)+1))*min (small 5) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (small 7) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (small 10) c+min w ((8*B+11)/(150*s)+1)*c+w5*(c711-c)+w7*(c511-c)+w11*(c57-c)+w35*(c11+c-c711-c511)+w55*(c7+c-c711-c57)+w77*(c5+c-c511-c57)+w385*(e-c5-c7-c11+c57+c511+c711-c))) →
   ∀s:ℕ,F s=RP8 B w w5 w7 w11 w35 w55 w77 w385 s:=by
 intro B F w w5 w7 w11 w35 w55 w77 w385 hF s
 rw [hF s]
 unfold RP8 RC5711 RC711 RC511 RC11
 rw [capEq57,capEq7S,capEq5S,capEqE,smallEq5,smallEq7,smallEq10]
 rfl
theorem TradePack8:∀(t B:ℕ) (L D:Finset ℕ),0< t→(∏ ℓ∈L,ℓ)≤3^B→5*(6*t-1)≤8*B+11→(∀d∈D,7≤d∧d∣6*t-1∧¬ 3∣d∧Odd d)→(∀s:ℕ,(L.filter (fun ℓ => ℓ≤ 10*s^2)).card≤∑ d∈D,TD8 s d)→(D.card+1)^4*50≤663*((8*B+11)/5)→(D.card+1)^5*10≤17343*((8*B+11)/5)→(D.card+1)^9≤10600*((8*B+11)/5)^2→(D.card+1)^17≤1170320*((8*B+11)/5)^4→(D.card+1)^39≤110172446671147734642461*((8*B+11)/5)^8→(let n5:=(D.filter (fun d=>5∣d)).card;(n5+1)^4*50≤ 663*((8*B+11)/25)∧ (n5+1)^5*10≤ 17343*((8*B+11)/25)∧ (n5+1)^9≤ 10600*((8*B+11)/25)^2∧ (n5+1)^17≤ 1170320*((8*B+11)/25)^4∧ (n5+1)^39≤ 110172446671147734642461*((8*B+11)/25)^8)→(let n7:=(D.filter (fun d=>7∣d)).card;n7^4*50≤ 663*((8*B+11)/35)∧ n7^5*10≤ 17343*((8*B+11)/35)∧ n7^9≤ 10600*((8*B+11)/35)^2∧ n7^17≤ 1170320*((8*B+11)/35)^4∧ n7^39≤ 110172446671147734642461*((8*B+11)/35)^8)→(let n35:=(D.filter (fun d=>35∣d)).card;n35^4*50≤ 663*((8*B+11)/175)∧ n35^5*10≤ 17343*((8*B+11)/175)∧ n35^9≤ 10600*((8*B+11)/175)^2∧ n35^17≤ 1170320*((8*B+11)/175)^4∧ n35^39≤ 110172446671147734642461*((8*B+11)/175)^8)→(let n11:=(D.filter (fun d=>11∣d)).card;n11^4*50≤ 663*((8*B+11)/55)∧ n11^5*10≤ 17343*((8*B+11)/55)∧ n11^9≤ 10600*((8*B+11)/55)^2∧ n11^17≤ 1170320*((8*B+11)/55)^4∧ n11^39≤ 110172446671147734642461*((8*B+11)/55)^8)→(let n55:=(D.filter (fun d=>55∣d)).card;n55^4*50≤ 663*((8*B+11)/275)∧ n55^5*10≤ 17343*((8*B+11)/275)∧ n55^9≤ 10600*((8*B+11)/275)^2∧ n55^17≤ 1170320*((8*B+11)/275)^4∧ n55^39≤ 110172446671147734642461*((8*B+11)/275)^8)→(let n77:=(D.filter (fun d=>77∣d)).card;n77^4*50≤ 663*((8*B+11)/385)∧ n77^5*10≤ 17343*((8*B+11)/385)∧ n77^9≤ 10600*((8*B+11)/385)^2∧ n77^17≤ 1170320*((8*B+11)/385)^4∧ n77^39≤ 110172446671147734642461*((8*B+11)/385)^8)→(let n385:=(D.filter (fun d=>385∣d)).card;n385^4*50≤ 663*((8*B+11)/1925)∧ n385^5*10≤ 17343*((8*B+11)/1925)∧ n385^9≤ 10600*((8*B+11)/1925)^2∧ n385^17≤ 1170320*((8*B+11)/1925)^4∧ n385^39≤ 110172446671147734642461*((8*B+11)/1925)^8)→(∀ℓ∈L,43≤ℓ)→∀w w5 w7 w11 w35 w55 w77 w385 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8:ℕ,∀F:ℕ→ℕ,(∀s:ℕ,F s=RP8 B w w5 w7 w11 w35 w55 w77 w385 s)→1170320*((8*B+11)/5)^4<(w+2)^17∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39→1170320*((8*B+11)/25)^4<(w5+2)^17∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39→1170320*((8*B+11)/35)^4<(w7+1)^17∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39→663*((8*B+11)/175)<50*(w35+1)^4∨1170320*((8*B+11)/175)^4<(w35+1)^17∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39→663*((8*B+11)/55)<50*(w11+1)^4∨1170320*((8*B+11)/55)^4<(w11+1)^17∨110172446671147734642461*((8*B+11)/55)^8<(w11+1)^39→663*((8*B+11)/275)<50*(w55+1)^4∨1170320*((8*B+11)/275)^4<(w55+1)^17∨110172446671147734642461*((8*B+11)/275)^8<(w55+1)^39→663*((8*B+11)/385)<50*(w77+1)^4∨1170320*((8*B+11)/385)^4<(w77+1)^17∨110172446671147734642461*((8*B+11)/385)^8<(w77+1)^39→663*((8*B+11)/1925)<50*(w385+1)^4∨1170320*((8*B+11)/1925)^4<(w385+1)^17∨110172446671147734642461*((8*B+11)/1925)^8<(w385+1)^39→s1≤ s2→s2≤ s3→s3≤ s4→s4≤ s5→s5≤ s6→s6≤ s7→s7≤ s8→k0≤k1→k1≤k2→k2≤k3→k3≤k4→k4≤k5→k5≤k6→k6≤k7→k7≤k8→3^k0≤43^m→3^k1≤(10*s1^2+1)^m→3^k2≤(10*s2^2+1)^m→3^k3≤(10*s3^2+1)^m→3^k4≤(10*s4^2+1)^m→3^k5≤(10*s5^2+1)^m→3^k6≤(10*s6^2+1)^m→3^k7≤(10*s7^2+1)^m→3^k8≤(10*s8^2+1)^m→(∑ ℓ∈ L,if ℓ≤ 10*s1^2 then k0 else if ℓ≤ 10*s2^2 then k1 else if ℓ≤ 10*s3^2 then k2 else if ℓ≤ 10*s4^2 then k3 else if ℓ≤ 10*s5^2 then k4 else if ℓ≤ 10*s6^2 then k5 else if ℓ≤ 10*s7^2 then k6 else if ℓ≤ 10*s8^2 then k7 else k8)≤ m*B∧k8*L.card≤ m*B+(k1-k0)*F s1+(k2-k1)*F s2+(k3-k2)*F s3+(k4-k3)*F s4+(k5-k4)*F s5+(k6-k5)*F s6+(k7-k6)*F s7+(k8-k7)*F s8:=by
 intro t B L D ht hpl h6t5 hDp hsumm8 htau4 htau5 htau9 htau17 htau39 htau5b htau7 htau35 htau11 htau55 htau77 htau385 h43
 have hlg:∀a:ℕ,0< a→∀s:ℕ,0< s →
     (D.filter (fun d => ¬ d≤a*s)).card≤(8*B+11)/(15*a*s)+1:=by
   intro a ha s hs
   have h1:=EBDl t D (a*s) ht (Nat.mul_pos ha hs) hDp
   have h2:(6*t-1)/(a*s)/3≤(8*B+11)/(15*a*s):=by
     have hdiv:(6*t-1)/(a*s)/3=(6*t-1)/(3*(a*s)):=by
       rw [Nat.div_div_eq_div_mul]
       congr 1
       ring
     rw [hdiv,Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by norm_num) ha) hs)]
     calc (6*t-1)/(3*(a*s))*(15*a*s)
        =5*((6*t-1)/(3*(a*s))*(3*(a*s))):=by ring
       _≤ 5*(6*t-1):=
           Nat.mul_le_mul_left 5 (Nat.div_mul_le_self (6*t-1) (3*(a*s)))
       _≤ 8*B+11:=h6t5
   omega
 have hd5:∀s:ℕ,0< s →
     (D.filter (fun d => ¬ d≤ 5*s)).card≤(8*B+11)/(75*s)+1:=by
   intro s hs
   have h:=hlg 5 (by norm_num) s hs
   have e:15*5*s=75*s:=by ring
   rwa [e] at h
 have hd7:∀s:ℕ,0< s →
     (D.filter (fun d => ¬ d≤ 7*s)).card≤(8*B+11)/(105*s)+1:=by
   intro s hs
   have h:=hlg 7 (by norm_num) s hs
   have e:15*7*s=105*s:=by ring
   rwa [e] at h
 have hd10:∀s:ℕ,0< s →
     (D.filter (fun d => ¬ d≤ 10*s)).card≤(8*B+11)/(150*s)+1:=by
   intro s hs
   have h:=hlg 10 (by norm_num) s hs
   have e:15*10*s=150*s:=by ring
   rwa [e] at h
 have hzq:∀w:ℕ,1170320*((8*B+11)/5)^4<(w+2)^17
     ∨110172446671147734642461*((8*B+11)/5)^8<(w+2)^39 →
     D.card≤w:=by
   intro w hw
   apply EBWB B w D.card htau4 htau5 htau9 htau17 htau39
   rcases hw with h|h
   · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
 have hzq5:∀w5:ℕ,1170320*((8*B+11)/25)^4<(w5+2)^17
     ∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39 →
     (D.filter (fun d => 5∣d)).card≤w5:=by
   intro w5 hw
   apply WBgen ((8*B+11)/25) w5 (D.filter (fun d => 5∣d)).card
     htau5b.1 htau5b.2.1 htau5b.2.2.1 htau5b.2.2.2.1 htau5b.2.2.2.2
   rcases hw with h|h
   · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
 have hzq7:∀w7:ℕ,1170320*((8*B+11)/35)^4<(w7+1)^17
     ∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39 →
     (D.filter (fun d => 7∣d)).card≤w7:=
   fun w7 hw => WBn ((8*B+11)/35) w7 (D.filter (fun d => 7∣d)).card
     htau7.1 htau7.2.1 htau7.2.2.1 htau7.2.2.2.1 htau7.2.2.2.2 (Or.inr (Or.inr hw))
 have hzq35:∀w35:ℕ,663*((8*B+11)/175)<50*(w35+1)^4
     ∨1170320*((8*B+11)/175)^4<(w35+1)^17
     ∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39 →
     (D.filter (fun d => 35∣d)).card≤w35:=
   fun w35 hw => WBn ((8*B+11)/175) w35 (D.filter (fun d => 35∣d)).card
     htau35.1 htau35.2.1 htau35.2.2.1 htau35.2.2.2.1 htau35.2.2.2.2
     (by rcases hw with h|h|h
         · exact Or.inl h
         · exact Or.inr (Or.inr (Or.inl h))
         · exact Or.inr (Or.inr (Or.inr h)))
 have hzq11:∀w11:ℕ,663*((8*B+11)/55)<50*(w11+1)^4
     ∨1170320*((8*B+11)/55)^4<(w11+1)^17
     ∨110172446671147734642461*((8*B+11)/55)^8<(w11+1)^39 →
     (D.filter (fun d => 11∣d)).card≤w11:=
   fun w11 hw => WBn ((8*B+11)/55) w11 (D.filter (fun d => 11∣d)).card
     htau11.1 htau11.2.1 htau11.2.2.1 htau11.2.2.2.1 htau11.2.2.2.2
     (by rcases hw with h|h|h
         · exact Or.inl h
         · exact Or.inr (Or.inr (Or.inl h))
         · exact Or.inr (Or.inr (Or.inr h)))
 have hzq55:∀w55:ℕ,663*((8*B+11)/275)<50*(w55+1)^4
     ∨1170320*((8*B+11)/275)^4<(w55+1)^17
     ∨110172446671147734642461*((8*B+11)/275)^8<(w55+1)^39 →
     (D.filter (fun d => 55∣d)).card≤w55:=
   fun w55 hw => WBn ((8*B+11)/275) w55 (D.filter (fun d => 55∣d)).card
     htau55.1 htau55.2.1 htau55.2.2.1 htau55.2.2.2.1 htau55.2.2.2.2
     (by rcases hw with h|h|h
         · exact Or.inl h
         · exact Or.inr (Or.inr (Or.inl h))
         · exact Or.inr (Or.inr (Or.inr h)))
 have hzq77:∀w77:ℕ,663*((8*B+11)/385)<50*(w77+1)^4
     ∨1170320*((8*B+11)/385)^4<(w77+1)^17
     ∨110172446671147734642461*((8*B+11)/385)^8<(w77+1)^39 →
     (D.filter (fun d => 77∣d)).card≤w77:=
   fun w77 hw => WBn ((8*B+11)/385) w77 (D.filter (fun d => 77∣d)).card
     htau77.1 htau77.2.1 htau77.2.2.1 htau77.2.2.2.1 htau77.2.2.2.2
     (by rcases hw with h|h|h
         · exact Or.inl h
         · exact Or.inr (Or.inr (Or.inl h))
         · exact Or.inr (Or.inr (Or.inr h)))
 have hzq385:∀w385:ℕ,663*((8*B+11)/1925)<50*(w385+1)^4
     ∨1170320*((8*B+11)/1925)^4<(w385+1)^17
     ∨110172446671147734642461*((8*B+11)/1925)^8<(w385+1)^39 →
     (D.filter (fun d => 385∣d)).card≤w385:=
   fun w385 hw => WBn ((8*B+11)/1925) w385 (D.filter (fun d => 385∣d)).card
     htau385.1 htau385.2.1 htau385.2.2.1 htau385.2.2.2.1 htau385.2.2.2.2
     (by rcases hw with h|h|h
         · exact Or.inl h
         · exact Or.inr (Or.inr (Or.inl h))
         · exact Or.inr (Or.inr (Or.inr h)))
 exact RSP8 B L D hsumm8 hzq hzq5 hzq7 hzq35 hzq11 hzq55 hzq77 hzq385 hd5 hd7 hd10 hpl h43
theorem Conjectures.ArxivProblems.EvenBandBlockingSetEightCapTauTradeoffBound : (∀ t B: ℕ, ∀ L: Finset ℕ, 0 < t→ 2^(6*t)≤ 2*3^(B+1)+1→ L= (2^(6*t - 1)+1).divisors.filter (fun ℓ => Nat.Prime ℓ∧ ℓ ≠ 3∧ ℓ ≠ 11∧ ℓ≤ 2*3^B+1)→ (∀ ℓ∈ L, 43≤ ℓ∧ (ℓ % 24= 1 ∨ ℓ % 24= 11 ∨ ℓ % 24= 17 ∨ ℓ % 24= 19)∧ ∃ d: ℕ, 7≤ d∧ d ∣ 6*t - 1∧ ¬ 3 ∣ d∧ Odd d∧ ℓ ∣ 2^d+1∧ 2*d ∣ ℓ - 1∧ 2*d+1≤ ℓ)∧ 6*t - 1≤ 2*B+2∧ 5*(6*t - 1)≤ 8*B+11∧ (∏ ℓ∈ L, ℓ)≤ 3^B∧ ∀ Y: ℕ, ∃ D: Finset ℕ, ∃ f: ℕ→ ℕ, D= (6*t - 1).divisors.filter (fun d => 7≤ d∧ ¬ 3 ∣ d∧ Odd d)∧ (∀ ℓ∈ L, f ℓ∈ D∧ ℓ ∣ 2^(f ℓ)+1∧ 2*f ℓ ∣ ℓ - 1)∧ (∀ d∈ D, let m:=((L.filter (fun ℓ => ℓ≤ Y)).filter (fun ℓ => f ℓ= d)).card; m≤ Y/(6*d)+4∧ (¬ 5 ∣ d→ m≤ 2*Y/(15*d)+2)∧ (¬ 7 ∣ d→ m≤ Y/(7*d)+2)∧ (¬ 5 ∣ d→ ¬ 7 ∣ d→ m≤ 4*Y/(35*d)+4)∧ (¬ 5 ∣ d→ ¬ 7 ∣ d→ m≤ Nat.sqrt (4*Y/245)+3)∧ 7*m≤ d+6∧ 15*m≤ 2*d+17∧ 8*m≤ d+13∧ (¬ 11 ∣ d→ m≤ 5*Y/(33*d)+3)∧ (¬ 5 ∣ d→ ¬ 11 ∣ d→ m≤ 4*Y/(33*d)+4)∧ (¬ 7 ∣ d→ ¬ 11 ∣ d→ m≤ 10*Y/(77*d)+4)∧ (¬ 5 ∣ d→ ¬ 7 ∣ d→ ¬ 11 ∣ d→ m≤ 8*Y/(77*d)+6)∧ (¬ 11 ∣ d→ m≤ Nat.sqrt (5*Y/231)+3)∧ (¬ 5 ∣ d→ ¬ 11 ∣ d→ m≤ Nat.sqrt (4*Y/231)+3)∧ (¬ 7 ∣ d→ ¬ 11 ∣ d→ m≤ Nat.sqrt (10*Y/539)+3)∧ (¬ 5 ∣ d→ ¬ 7 ∣ d→ ¬ 11 ∣ d→ m≤ Nat.sqrt (8*Y/539)+5))∧ (Y+1)^(L.filter (fun ℓ => Y < ℓ)).card≤ 3^B∧ (∀ w w5 w7 w11 w35 w55 w77 w385 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ, ∀ F: ℕ→ ℕ, (∀ s: ℕ, F s= (let cap:=fun sn sd rn rd C=>Nat.min (Nat.sqrt (sn*s^2/sd)+C) (Nat.min (Nat.max 61 (Nat.sqrt (rn*s^2/(rd*29))+C)) (Nat.min (Nat.max 71 (Nat.sqrt (rn*s^2/(rd*33))+C)) (Nat.min (Nat.max 132 (Nat.sqrt (rn*s^2/(rd*37))+C)) (Nat.min (Nat.max 248 (Nat.sqrt (rn*s^2/(rd*41))+C)) (Nat.min (Nat.max 470 (Nat.sqrt (rn*s^2/(rd*45))+C)) (Nat.min (Nat.max 893 (Nat.sqrt (rn*s^2/(rd*49))+C)) (Nat.min (Nat.max 1707 (Nat.sqrt (rn*s^2/(rd*53))+C)) (Nat.min (Nat.max 3273 (Nat.sqrt (rn*s^2/(rd*57))+C)) (Nat.min (Nat.max 6298 (Nat.sqrt (rn*s^2/(rd*61))+C)) (Nat.min (Nat.max 12149 (Nat.sqrt (rn*s^2/(rd*65))+C)) (Nat.min (Nat.max 23495 (Nat.sqrt (rn*s^2/(rd*69))+C)) (Nat.min (Nat.max 45532 (Nat.sqrt (rn*s^2/(rd*73))+C)) (Nat.max 181337 (Nat.sqrt (rn*s^2/(rd*81))+C))))))))))))));let small:=fun a=>min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (min (max ((2*(a*s)+1)/65) 12149) (min (max ((2*(a*s)+1)/69) 23495) (min (max ((2*(a*s)+1)/73) 45532) (max ((2*(a*s)+1)/81) 181337)))))))))))));let c:=cap 80 539 160 77 5;let c711:=cap 100 539 200 77 3;let c511:=cap 40 231 80 33 3;let c11:=cap 50 231 100 33 3;let c57:=cap 8 49 16 7 3;let c5:=cap 4 21 8 3 2;let c7:=cap 10 49 20 7 2;let e:=cap 5 21 10 3 5;(w-min w ((8*B+11)/(75*s)+1))*min (small 5) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (small 7) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (small 10) c+min w ((8*B+11)/(150*s)+1)*c+w5*(c711-c)+w7*(c511-c)+w11*(c57-c)+w35*(c11+c-c711-c511)+w55*(c7+c-c711-c57)+w77*(c5+c-c511-c57)+w385*(e-c5-c7-c11+c57+c511+c711-c)))→ 1170320*((8*B+11) / 5)^4 < (w+2)^17 ∨ 110172446671147734642461*((8*B+11) / 5)^8 < (w+2)^39→ 1170320*((8*B+11)/25)^4<(w5+2)^17∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39→ 1170320*((8*B+11)/35)^4<(w7+1)^17∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39→ 663*((8*B+11)/175)<50*(w35+1)^4∨1170320*((8*B+11)/175)^4<(w35+1)^17∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39→ 663*((8*B+11)/55)<50*(w11+1)^4∨1170320*((8*B+11)/55)^4<(w11+1)^17∨110172446671147734642461*((8*B+11)/55)^8<(w11+1)^39→ 663*((8*B+11)/275)<50*(w55+1)^4∨1170320*((8*B+11)/275)^4<(w55+1)^17∨110172446671147734642461*((8*B+11)/275)^8<(w55+1)^39→ 663*((8*B+11)/385)<50*(w77+1)^4∨1170320*((8*B+11)/385)^4<(w77+1)^17∨110172446671147734642461*((8*B+11)/385)^8<(w77+1)^39→ 663*((8*B+11)/1925)<50*(w385+1)^4∨1170320*((8*B+11)/1925)^4<(w385+1)^17∨110172446671147734642461*((8*B+11)/1925)^8<(w385+1)^39→ s1≤ s2→ s2≤ s3→ s3≤ s4→ s4≤ s5→ s5≤ s6→ s6≤ s7→ s7≤ s8→ k0≤ k1→ k1≤ k2→ k2≤ k3→ k3≤ k4→ k4≤ k5→ k5≤ k6→ k6≤ k7→ k7≤ k8→ 3^k0≤ 43^m→ 3^k1≤ (10*s1^2+1)^m→ 3^k2≤ (10*s2^2+1)^m→ 3^k3≤ (10*s3^2+1)^m→ 3^k4≤ (10*s4^2+1)^m→ 3^k5≤ (10*s5^2+1)^m→ 3^k6≤ (10*s6^2+1)^m→ 3^k7≤ (10*s7^2+1)^m→ 3^k8≤ (10*s8^2+1)^m→ (∑ ℓ∈ L, if ℓ≤ 10*s1^2 then k0 else if ℓ≤ 10*s2^2 then k1 else if ℓ≤ 10*s3^2 then k2 else if ℓ≤ 10*s4^2 then k3 else if ℓ≤ 10*s5^2 then k4 else if ℓ≤ 10*s6^2 then k5 else if ℓ≤ 10*s7^2 then k6 else if ℓ≤ 10*s8^2 then k7 else k8)≤ m*B∧ k8*L.card≤ m*B+(k1 - k0)*F s1+(k2 - k1)*F s2+(k3 - k2)*F s3+(k4 - k3)*F s4+(k5 - k4)*F s5+(k6 - k5)*F s6+(k7 - k6)*F s7+(k8 - k7)*F s8)) := by
 intro t B L ht hmax hL
 obtain ⟨hst,h6t,h6t5,hpl,hY⟩:=
   Conjectures.ArxivProblems.EvenBandBlockingSetSharpSevenTauCapTradeoffBound
     t B L ht hmax hL
 have h43:∀ℓ∈L,43≤ℓ:=fun ℓ hℓ => (hst ℓ hℓ).1
 have hmod:∀ℓ∈L,ℓ % 24=1∨ℓ % 24=11∨ℓ % 24=17
    ∨ℓ % 24=19:=fun ℓ hℓ => (hst ℓ hℓ).2.1
 have hmem:∀ℓ∈L,Nat.Prime ℓ∧ℓ≠3∧ℓ≠11:=by
   intro ℓ hℓ
   rw [hL] at hℓ
   have h2:=mem_filter.mp hℓ
   exact ⟨h2.2.1,h2.2.2.1,h2.2.2.2.1⟩
 have hmod5:∀ℓ∈L,ℓ % 5≠0:=by
   intro ℓ hℓ h0
   have hprime:=(hmem ℓ hℓ).1
   have h5dvd:5∣ℓ:=Nat.dvd_of_mod_eq_zero h0
   have h5eq:=(Nat.Prime.dvd_iff_eq hprime (by norm_num)).mp h5dvd
   have h43ℓ:=h43 ℓ hℓ
   omega
 have hmod7:∀ℓ∈L,ℓ % 7≠0:=by
   intro ℓ hℓ h0
   have hprime:=(hmem ℓ hℓ).1
   have h7dvd:7∣ℓ:=Nat.dvd_of_mod_eq_zero h0
   have h7eq:=(Nat.Prime.dvd_iff_eq hprime (by norm_num)).mp h7dvd
   have h43ℓ:=h43 ℓ hℓ
   omega
 refine ⟨hst,h6t,h6t5,hpl,?_⟩
 intro Y
 obtain ⟨D,f,hD,hfD,hfiber,hlarge,hcardb,htau4,htau5,htau9,htau17,htau39,
   htau5b,htau7,htau35,hsumold,htradeold⟩:=hY Y
 have hDp:∀d∈D,7≤d∧d∣6*t-1∧¬ 3∣d∧Odd d:=by
   intro d hd
   rw [hD] at hd
   have hd2:=mem_filter.mp hd
   have hdvd:d∣6*t-1:=by
     have hne:6*t-1≠0:=by omega
     exact (Nat.mem_divisors.mp hd2.1).1
   exact ⟨hd2.2.1,hdvd,hd2.2.2.1,hd2.2.2.2⟩
 have hmod11:∀ℓ∈L,ℓ % 11≠0:=by
   intro ℓ hℓ h0
   have hprime:=(hmem ℓ hℓ).1
   have h11dvd:11∣ℓ:=Nat.dvd_of_mod_eq_zero h0
   have h11eq:=(Nat.Prime.dvd_iff_eq hprime (by norm_num)).mp h11dvd
   have hne:=(hmem ℓ hℓ).2.2
   omega
 have hsumm8:∀s:ℕ,(L.filter (fun ℓ => ℓ≤ 10*s^2)).card
    ≤∑ d∈D,TD8 s d:=
   SummPack8 L D h43 hmod hmod5 hmod7 hmod11 (fun s => by
     obtain ⟨D',f',hD',hfD',hfiber',hlarge',hcardb',htau4',htau5',htau9',
       htau17',htau39',htau5b',htau7',htau35',hsumold',htradeold'⟩:=
       hY (10*s^2)
     refine ⟨D',f',by rw [hD',hD],?_,hfD',hfiber'⟩
     intro d hd
     rw [hD'] at hd
     have hd2:=mem_filter.mp hd
     exact ⟨hd2.2.1,hd2.2.2.1,hd2.2.2.2⟩)
 have htau11:=TauGen 11 t B (by norm_num) ht h6t5 D hD
 have htau55:=TauGen 55 t B (by norm_num) ht h6t5 D hD
 have htau77:=TauGen 77 t B (by norm_num) ht h6t5 D hD
 have htau385:=TauGen 385 t B (by norm_num) ht h6t5 D hD
 have htrade:=TradePack8 t B L D ht hpl h6t5 hDp hsumm8
   htau4 htau5 htau9 htau17 htau39 htau5b htau7 htau35
   htau11 htau55 htau77 htau385 h43
 have hdvd:∀d:ℕ,∀ℓ∈L,f ℓ=d→2*d∣ℓ-1:=
   fun d ℓ hℓ hfeq => by
     have h:=(hfD ℓ hℓ).2.2
     rw [hfeq] at h
     exact h
 have hfiber57:=F5711P L Y D f h43 hmod hmod5 hmod7 hmod11
   (fun d hd => ⟨(hDp d hd).2.2.1,(hDp d hd).2.2.2⟩) hdvd hfiber
 refine ⟨D,f,hD,hfD,hfiber57,hlarge,?_⟩
 intro w w5 w7 w11 w35 w55 w77 w385 m s1 s2 s3 s4 s5 s6 s7 s8
   k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF hw hw5 hw7 hw35 hw11 hw55 hw77 hw385
   hs12 hs23 hs34 hs45 hs56 hs67 hs78
   hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
   hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
 exact htrade w w5 w7 w11 w35 w55 w77 w385 m s1 s2 s3 s4 s5 s6 s7 s8
   k0 k1 k2 k3 k4 k5 k6 k7 k8 F
   (TradeConv8 B F w w5 w7 w11 w35 w55 w77 w385 hF)
   hw hw5 hw7 hw35 hw11 hw55 hw77 hw385 hs12 hs23 hs34 hs45 hs56 hs67 hs78
   hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78
   hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
