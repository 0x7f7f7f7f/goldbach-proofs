import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.WideTables

section
namespace Arbor.Wide.Box

theorem sol0001 : Solved .tri .half false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol0100 : Solved .tri .half true false :=
  solved (tree := br3) (by decide +kernel)

theorem sol0120 : Solved .tri .single true false :=
  solved (tree := br13) (by decide +kernel)

theorem sol1010 : Solved .lone .quarter false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol1110 : Solved .lone .quarter true false :=
  solved (tree := br3) (by decide +kernel)

theorem sol2010 : Solved .dual .quarter false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol2030 : Solved .dual .top false false :=
  solved (tree :=
  (zs 768000 (zs 384000 tip (zs 576000 tip (zs 672000 tip (zs 720000 tip tip)))) (zs 960000 (zs
  864000 (zs 816000 tip tip) (zs 912000 (zs 888000 tip tip) (zs 936000 tip (zs 948000 tip tip))))
  (zs 1217664 (zs 1088832 (zs 1024416 (zs 992208 (zs 976104 tip (zs 984156 tip tip)) (zs 1008312
  (zs 1000260 tip tip) (zs 1016364 tip tip))) (zs 1056624 (zs 1040520 (zs 1032468 tip (zs 1036494
  tip tip)) (zs 1048572 (zs 1044546 tip tip) (zs 1052598 tip tip))) (zs 1072728 (zs 1064676 (zs
  1060650 (zs 1058637 tip tip) (zs 1062663 tip tip)) (zs 1068702 (zs 1066689 tip tip) (zs 1070715
  tip tip))) (zs 1080780 (zs 1076754 tip tip) (zs 1084806 tip tip))))) (zs 1153248 (zs 1121040 (zs
  1104936 (zs 1096884 (zs 1092858 tip tip) tip) (zs 1112988 tip tip)) (zs 1137144 (zs 1129092 tip
  tip) tip)) (zs 1185456 (zs 1169352 tip tip) (zs 1201560 tip tip)))) (zs 1392832 (zs 1305248 (zs
  1261456 (zs 1239560 tip tip) tip) (zs 1349040 tip tip)) br19))))) (by decide +kernel)

theorem sol2111 : Solved .dual .quarter true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol2130 : Solved .dual .top true false :=
  solved (tree :=
  (zs 768000 br15 (zs 960000 br16 (zs 1217664 br18 (zs 1392832 (zs 1305248 (zs 1261456 tip tip)
  tip) br19))))) (by decide +kernel)

theorem sol3021 : Solved .full .single false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol3131 : Solved .full .top true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol4000 : Solved .many .half false false :=
  solved (tree := (zs 768000 br15 (zs 960000 br23 (zs 1217664 br23 (zs 1392832 br23 (ws 480000 tip br19)))))) (by decide +kernel)

theorem sol4001 : Solved .many .half false true :=
  solved (tree := br26) (by decide +kernel)

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

theorem sol0020 : Solved .tri .single false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol0121 : Solved .tri .single true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol0130 : Solved .tri .top true false :=
  solved (tree := (zs 768000 br15 (zs 960000 br16 (zs 1217664 br18 (zs 1392832 br8 br19))))) (by decide +kernel)

theorem sol1021 : Solved .lone .single false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol1121 : Solved .lone .single true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol2021 : Solved .dual .single false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol2110 : Solved .dual .quarter true false :=
  solved (tree := br13) (by decide +kernel)

theorem sol3001 : Solved .full .half false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol3110 : Solved .full .quarter true false :=
  solved (tree := br3) (by decide +kernel)

theorem sol4021 : Solved .many .single false true :=
  solved (tree := (zs 768000 br59 br62)) (by decide +kernel)

theorem sol4101 : Solved .many .half true true :=
  solved (tree := br26) (by decide +kernel)

theorem sol4110 : Solved .many .quarter true false :=
  solved (tree :=
  (zs 768000 br29 (zs 960000 (ws 480000 tip (zs 864000 tip br30)) (zs 1217664 (ws 480000 (zs
  1088832 tip br32) (zs 1088832 br30 (ws 720000 tip br7))) (zs 1392832 (ws 480000 br67 (zs 1305248
  (ws 720000 tip (zs 1261456 tip br57)) br70)) (ws 480000 br34 (zs 1480416 (ws 720000 tip br71)
  (ws 720000 tip br58)))))))) (by decide +kernel)

theorem sol4111 : Solved .many .quarter true true :=
  solved (tree := br36) (by decide +kernel)

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

theorem sol0011 : Solved .tri .quarter false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol0030 : Solved .tri .top false false :=
  solved (tree :=
  (zs 768000 (zs 384000 tip (zs 576000 tip br4)) (zs 960000 (zs 864000 tip br5) (zs 1217664 (zs
  1088832 (zs 1024416 tip br6) br7) br9)))) (by decide +kernel)

theorem sol0111 : Solved .tri .quarter true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol1020 : Solved .lone .single false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol1120 : Solved .lone .single true false :=
  solved (tree := br3) (by decide +kernel)

theorem sol1130 : Solved .lone .top true false :=
  solved (tree := (zs 768000 br15 br21)) (by decide +kernel)

theorem sol2020 : Solved .dual .single false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol2131 : Solved .dual .top true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol3100 : Solved .full .half true false :=
  solved (tree := br3) (by decide +kernel)

theorem sol3130 : Solved .full .top true false :=
  solved (tree := (zs 768000 br15 br22)) (by decide +kernel)

theorem sol4011 : Solved .many .quarter false true :=
  solved (tree := br36) (by decide +kernel)

theorem sol4031 : Solved .many .top false true :=
  solved (tree :=
  (zs 768000 (zs 384000 (zs 192000 br23 br23) br28) (zs 960000 br23 (zs 1217664 (ws 480000 br20
  tip) (zs 1392832 br60 (ws 480000 (zs 1480416 tip br32) tip)))))) (by decide +kernel)

theorem sol4131 : Solved .many .top true true :=
  solved (tree :=
  (zs 768000 (zs 384000 (zs 192000 br23 br23) (zs 576000 (ws 480000 tip (zs 480000 tip tip)) (ws
  480000 tip (zs 672000 br30 br30)))) (zs 960000 (ws 480000 tip br44) (zs 1217664 (ws 480000 br20
  br31) (zs 1392832 (ws 480000 br8 br33) (ws 480000 (zs 1480416 tip br32) (zs 1480416 br30
  br30))))))) (by decide +kernel)

end Arbor.Wide.Box
end

section
namespace Arbor.Wide.Box

theorem sol0010 : Solved .tri .quarter false false :=
  solved (tree := br3) (by decide +kernel)

theorem sol0101 : Solved .tri .half true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol1011 : Solved .lone .quarter false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol1030 : Solved .lone .top false false :=
  solved (tree := (zs 768000 br15 (zs 960000 br16 (zs 1217664 br18 br9)))) (by decide +kernel)

theorem sol1111 : Solved .lone .quarter true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol2011 : Solved .dual .quarter false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol2120 : Solved .dual .single true false :=
  solved (tree := (zs 768000 br0 br22)) (by decide +kernel)

theorem sol2121 : Solved .dual .single true true :=
  solved (tree := br3) (by decide +kernel)

theorem sol3030 : Solved .full .top false false :=
  solved (tree := (zs 768000 br15 br21)) (by decide +kernel)

theorem sol3031 : Solved .full .top false true :=
  solved (tree := br3) (by decide +kernel)

theorem sol4010 : Solved .many .quarter false false :=
  solved (tree :=
  (zs 768000 br29 (zs 960000 br23 (zs 1217664 (ws 480000 br20 br31) (zs 1392832 (ws 480000 (zs
  1305248 tip br32) br33) (ws 480000 br34 (zs 1480416 br30 (ws 720000 tip br35)))))))) (by decide +kernel)

theorem sol4100 : Solved .many .half true false :=
  solved (tree :=
  (zs 768000 br29 (zs 960000 br23 (zs 1217664 (ws 480000 tip (zs 1088832 tip br30)) (zs 1392832
  (ws 480000 tip br33) (ws 480000 tip (zs 1480416 br30 br30))))))) (by decide +kernel)

theorem sol4121 : Solved .many .single true true :=
  solved (tree := (zs 768000 br59 br62)) (by decide +kernel)

end Arbor.Wide.Box
end
