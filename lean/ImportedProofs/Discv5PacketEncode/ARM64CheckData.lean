import ImportedProofs.Discv5PacketEncode.ARM64StackGuard
import ImportedProofs.Discv5PacketEncode.ARM64SizeData

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)

private theorem preflight_data {message cap : Address}
    (head : s.readReg64 (.gpr 19) = l.head)
    (msg : s.readReg64 (.gpr 22) = l.message.base)
    (out : s.readReg64 (.gpr 23) = l.packet.base)
    (initial : s.readReg64 (.gpr 9) = 32#64) :
    localData (preflightTrace base s l.recordCount message cap) =
      guardOperands l (s.readReg64 (.gpr 24)) message := by
  have first := auth_data (base := base) (l := l) head
  cases accepted : authWord (s.readReg64 (.gpr 24)) l.recordCount with
  | none => simp only [preflightTrace,guardOperands,accepted,first]
  | some len =>
    have size := auth_value base s l.recordCount initial accepted
    obtain ⟨_,_,_,_,_,_,src,dst,code⟩ := auth_preserves base s l.recordCount
    simp only [preflightTrace,guardOperands,accepted,localData_append,first]
    rw [sizing_data (l := l) size (src.trans msg) (dst.trans out),code]

def checkOperands (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) : List Touch :=
  (spillOperands f ++ [.data false (l.head + 32#64) 8]) ++
    guardOperands l i.flag.toBitVec (BitVec.ofNat 64 i.message.size)

theorem check_data (entry : Entry p calls l f i text s) :
    localData (checkTrace p l s i) = checkOperands l f i := by
  rw [checkTrace,localData_append,entry_data entry,checkOperands]
  apply congrArg (List.append _)
  let u := initialArgs s i
  have head : u.readReg64 (.gpr 19) = l.head := entry.abi.1
  have msg : u.readReg64 (.gpr 22) = l.message.base := entry.abi.2.2.2.1
  have out : u.readReg64 (.gpr 23) = l.packet.base := entry.abi.2.2.2.2
  exact preflight_data (l := l) (s := u) (base := s.pc)
    (message := BitVec.ofNat 64 i.message.size) (cap := BitVec.ofNat 64 l.packet.bytes)
    head msg out rfl

end Discv5.PacketEncode.ARM64
