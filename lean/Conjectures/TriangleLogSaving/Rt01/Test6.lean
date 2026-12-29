import Conjectures.TriangleLogSaving.Rt01.LocalTest

namespace RTTrace
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass0 : exam 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass5 : exam 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass9 : exam 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass13 : exam 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass20 : exam 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass37 : exam 37 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass39 : exam 39 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass44 : exam 44 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass49 : exam 49 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass51 : exam 51 = true := by decide +kernel

end RTTrace
