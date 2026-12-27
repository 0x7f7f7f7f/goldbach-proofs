import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.WideTables

section
namespace Arbor.Wide.Box

theorem sol3000 : Solved .full .half false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol3101 : Solved .full .half true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol4030 : Solved .many .top false false :=
  solved (tree :=
  (zs 768000 (zs 384000 (zs 192000 br23 (ws 480000 tip (zs 288000 tip br30))) (zs 576000 (ws
  480000 tip (zs 480000 br30 (ws 720000 tip (zs 528000 tip tip)))) (ws 480000 br4 (zs 672000 (ws
  720000 tip (zs 624000 br57 br57)) (ws 720000 tip (zs 720000 (ws 840000 tip (zs 696000 tip tip))
  (ws 840000 tip (zs 744000 tip br63)))))))) (zs 960000 (ws 480000 br16 (zs 864000 (ws 720000 tip
  (zs 816000 (ws 840000 tip (zs 792000 br63 br63)) (ws 840000 tip (zs 840000 br63 br63)))) (ws
  720000 br5 (zs 912000 (ws 840000 tip (zs 888000 br63 br63)) (ws 840000 tip (zs 936000 (ws 900000
  tip (zs 924000 tip tip)) (ws 900000 tip (zs 948000 tip tip)))))))) (zs 1217664 (ws 480000 (zs
  1088832 br32 br32) (zs 1088832 (ws 720000 (zs 1024416 tip br64) (zs 1024416 (ws 840000 (zs
  992208 tip tip) (zs 992208 (ws 900000 tip (zs 976104 br65 br65)) (ws 900000 tip (zs 1008312 br65
  br65)))) (ws 840000 br6 (zs 1056624 (ws 900000 tip (zs 1040520 br65 br65)) (ws 900000 tip (zs
  1072728 br65 br65)))))) (ws 720000 br7 (zs 1153248 (ws 840000 tip (zs 1121040 (ws 900000 tip (zs
  1104936 tip tip)) (ws 900000 tip (zs 1137144 tip tip)))) br66)))) (zs 1392832 (ws 480000 br67
  (zs 1305248 (ws 720000 tip (zs 1261456 br68 br57)) br70)) (ws 480000 br34 (zs 1480416 (ws 720000
  tip br56) (ws 720000 tip br35)))))))) (by decide +kernel)

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

theorem sol1000 : Solved .lone .half false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol1100 : Solved .lone .half true false :=
  solved (tree := br3) (by decide +kernel)

theorem sol2000 : Solved .dual .half false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol2100 : Solved .dual .half true false :=
  solved (tree := br3) (by decide +kernel)

theorem sol3011 : Solved .full .quarter false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol3120 : Solved .full .single true false :=
  solved (tree := br3) (by decide +kernel)

theorem sol4120 : Solved .many .single true false :=
  solved (tree :=
  (zs 768000 (zs 384000 (zs 192000 br23 br37) (zs 576000 br38 (ws 480000 (zs 672000 br40 br41) (zs
  672000 tip br30)))) (zs 960000 br45 (zs 1217664 (ws 480000 (zs 1088832 br50 br53) (zs 1088832
  br30 (ws 720000 tip (zs 1153248 tip br57)))) (zs 1392832 (ws 480000 (zs 1305248 br55 br32) (zs
  1305248 (ws 720000 tip (zs 1261456 br57 br57)) (ws 720000 (zs 1349040 tip tip) br69))) (ws
  480000 br34 (zs 1480416 (ws 720000 br56 br71) (ws 720000 (zs 1524208 tip br64) br58)))))))) (by decide +kernel)

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

theorem sol0021 : Solved .tri .single false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol0131 : Solved .tri .top true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol1031 : Solved .lone .top false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol1131 : Solved .lone .top true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol2031 : Solved .dual .top false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol3010 : Solved .full .quarter false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol3111 : Solved .full .quarter true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol4130 : Solved .many .top true false :=
  solved (tree :=
  (zs 768000 (zs 384000 (zs 192000 br23 (ws 480000 tip (zs 288000 tip tip))) (zs 576000 (ws 480000
  tip (zs 480000 br30 br30)) (ws 480000 br4 (zs 672000 (ws 720000 tip (zs 624000 tip tip)) (ws
  720000 tip (zs 720000 br57 br57)))))) (zs 960000 (ws 480000 (zs 864000 tip br32) (zs 864000 (ws
  720000 tip (zs 816000 br57 br57)) (ws 720000 br5 (zs 912000 (ws 840000 tip (zs 888000 tip tip))
  (ws 840000 tip (zs 936000 tip br63)))))) (zs 1217664 (ws 480000 (zs 1088832 br32 br32) (zs
  1088832 (ws 720000 (zs 1024416 br64 br64) (zs 1024416 (ws 840000 tip (zs 992208 br63 br63)) (ws
  840000 br6 (zs 1056624 br63 br63)))) (ws 720000 (zs 1153248 br64 tip) (zs 1153248 (ws 840000 (zs
  1121040 tip tip) (zs 1121040 br63 br63)) br66)))) (zs 1392832 (ws 480000 br67 (zs 1305248 (ws
  720000 tip (zs 1261456 br68 (ws 840000 tip (zs 1283352 tip tip)))) br70)) (ws 480000 br34 (zs
  1480416 (ws 720000 tip br71) (ws 720000 br35 br58)))))))) (by decide +kernel)

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

theorem sol0000 : Solved .tri .half false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol0031 : Solved .tri .top false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol0110 : Solved .tri .quarter true false :=
  solved (tree := br13) (by decide +kernel)

theorem sol1001 : Solved .lone .half false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol1101 : Solved .lone .half true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol2001 : Solved .dual .half false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol2101 : Solved .dual .half true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol3020 : Solved .full .single false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol3121 : Solved .full .single true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol4020 : Solved .many .single false false :=
  solved (tree :=
  (zs 768000 (zs 384000 (zs 192000 br23 br37) (zs 576000 br38 (ws 480000 (zs 672000 br40 br41)
  tip))) (zs 960000 br45 (zs 1217664 (ws 480000 (zs 1088832 br50 br53) br31) (zs 1392832 (ws
  480000 (zs 1305248 br55 br32) br33) (ws 480000 br34 (zs 1480416 (ws 720000 tip br56) (ws 720000
  tip br58)))))))) (by decide +kernel)

end Arbor.Wide.Box
end
