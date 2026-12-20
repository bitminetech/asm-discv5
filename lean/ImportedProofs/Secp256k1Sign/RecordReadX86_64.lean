import ImportedProofs.Secp256k1Sign.RecordPart
import ImportedProofs.Secp256k1Sign.RecordFieldX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.RLPBytes.X86_64
open AES128GHASH.RV64 (octets)
open X86
open Crypto.X86_64 (byteView)

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

theorem octets_read (m : Mem) (a : BitVec 64) (n : Nat) :
    readBytes m a n = (octets (byteView m) a n).map UInt8.toBitVec := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [octets_cons,List.map_cons]
    change _ :: readBytes m (a + 1) n = _
    rw [ih]
    rfl

variable {s : Cpu} {base : BitVec 64} {x : Input} {sk : Vector UInt8 32}
  {i : Nat} {e : EntrySet.Entry} {a : Authority}

theorem part_bytes (part : Part) (state : StateInput (byteView s.mem) base x sk) (it : Iteration x i e)
    (ptr : src s = part.dataAddress (location base i))
    (size : (length s).toNat = ((byteView s.mem).read8 (part.sizeAddress (location base i))).toNat)
    : dataBytes s = (part.contents e).map UInt8.toBitVec := by
  obtain ⟨width,contents⟩ := state.part it part
  rw [dataBytes,ptr,size,width,octets_read,contents]

theorem encode_part (part : Part) (state : StateInput (byteView s.mem) base x sk) (it : Iteration x i e)
    (ptr : src s = part.dataAddress (location base i))
    (size : (length s).toNat = ((byteView s.mem).read8 (part.sizeAddress (location base i))).toNat)
    (grant : Entry a s) :
    ∃ u trace, EncodedField a (part.contents e) s u trace := by
  have fits := (it.part part).1
  exact encode_field grant (part_bytes part state it ptr size) (by omega)

end Discv5.RecordBuild.X86_64
