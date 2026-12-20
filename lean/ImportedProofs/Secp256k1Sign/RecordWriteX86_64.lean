import ImportedProofs.Secp256k1Sign.RecordBuffer
import ImportedProofs.Secp256k1Sign.RecordLinkX86_64
import ImportedProofs.Secp256k1Sign.RecordHeaderX86_64
import ImportedProofs.Secp256k1Sign.RecordReadX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write)
open Discv5.StoreBE.X86_64 (writeBytes)
open Discv5.Copy.ARM64 (read_written)
set_option maxRecDepth 25000
set_option maxHeartbeats 1500000

variable {s t : Cpu} {p : BitVec 64}

theorem write_projection (m : Mem) (p : Val) (bs : Bytes) :
    byteView (writeBytes m p bs) = (byteView m).writeBytes p bs := by
  induction bs generalizing m p with
  | nil => rfl
  | cons x xs ih => rw [writeBytes,ih,byteView_write,Arm64.Memory.writeBytes]

theorem EncodedSequence.project {x : Input} {trace} {a : Discv5.RLPUInt.X86_64.Authority}
    (run : EncodedSequence a x s t trace) (ptr : (RLPUInt.X86_64.output s).base = p) :
    Buffer (byteView t.mem) p (prefixBytes x 0) := by
  rw [run.memory,ptr,write_projection]
  apply read_written
  rw [prefix_zero]
  exact Nat.le_trans (RLPUInt.reference_bound _) (by decide)

theorem EncodedHeader.project {len : BitVec 64} {trace} {a : Discv5.RLPHeader.X86_64.Authority}
    (run : EncodedHeader a len s t trace) (ptr : (RLPHeader.X86_64.output s).base = p) :
    Buffer (byteView t.mem) p (RLPHeader.reference len 0xc0) := by
  rw [run.memory,ptr,write_projection]
  exact read_written _ _ _ (Nat.le_trans (RLPHeader.reference_bound _ _) (by decide))

theorem EncodedField.project {xs : List UInt8} {front : Bytes} {trace} {a : Discv5.RLPBytes.X86_64.Authority}
    (run : EncodedField a xs s t trace)
    (prev : Buffer (byteView s.mem) p front) (fit : front.length + (field xs).length ≤ 2^64)
    (ptr : (RLPBytes.X86_64.output s).base = p + BitVec.ofNat 64 front.length) :
    Buffer (byteView t.mem) p (front ++ field xs) := by
  rw [run.memory,ptr,write_projection]
  exact prev.append fit

end Discv5.RecordBuild.X86_64
