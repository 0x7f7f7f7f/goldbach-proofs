import Conjectures.TriangleLogSaving.Rt01.LocalTest

namespace RTTrace
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass3 : exam 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass6 : exam 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass15 : exam 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass16 : exam 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass22 : exam 22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass29 : exam 29 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass38 : exam 38 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass41 : exam 41 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass45 : exam 45 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass55 : exam 55 = true := by decide +kernel

end RTTrace
