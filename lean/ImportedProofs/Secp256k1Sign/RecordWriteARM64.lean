import ImportedProofs.Secp256k1Sign.RecordBuffer
import ImportedProofs.Secp256k1Sign.RecordLinkARM64
import ImportedProofs.Secp256k1Sign.RecordHeaderARM64
import ImportedProofs.Secp256k1Sign.RecordReadARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Discv5.Copy.ARM64 (read_written)
set_option maxRecDepth 25000
set_option maxHeartbeats 1500000

variable {s t : State} {p : BitVec 64}

theorem EncodedSequence.project {x : Input} {trace}
    (run : EncodedSequence x s t trace) (ptr : (RLPUInt.ARM64.output s).base = p) :
    Buffer t.mem p (prefixBytes x 0) := by
  rw [run.memory,ptr]
  apply read_written
  rw [prefix_zero]
  exact Nat.le_trans (RLPUInt.reference_bound _) (by decide)

theorem EncodedHeader.project {len : BitVec 64} {trace}
    (run : EncodedHeader len s t trace) (ptr : (RLPHeader.ARM64.output s).base = p) :
    Buffer t.mem p (RLPHeader.reference len 0xc0) := by
  rw [run.memory,ptr]
  exact read_written _ _ _ (Nat.le_trans (RLPHeader.reference_bound _ _) (by decide))

theorem EncodedField.project {xs : List UInt8} {front : Bytes} {trace}
    (run : EncodedField xs s t trace)
    (prev : Buffer s.mem p front) (fit : front.length + (field xs).length ≤ 2^64)
    (ptr : (RLPBytes.ARM64.output s).base = p + BitVec.ofNat 64 front.length) :
    Buffer t.mem p (front ++ field xs) := by
  rw [run.memory,ptr]
  exact prev.append fit

end Discv5.RecordBuild.ARM64
