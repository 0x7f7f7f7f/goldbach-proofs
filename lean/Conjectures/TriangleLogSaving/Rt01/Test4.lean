import Conjectures.TriangleLogSaving.Rt01.LocalTest

namespace RTTrace
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass2 : exam 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass8 : exam 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass11 : exam 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass12 : exam 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass27 : exam 27 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass30 : exam 30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass33 : exam 33 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass40 : exam 40 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass46 : exam 46 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass58 : exam 58 = true := by decide +kernel

end RTTrace
