import ImportedProofs.Discv5PacketEncode.X86_64StackGuard
import ImportedProofs.Discv5PacketEncode.X86_64SizeData

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}

private theorem preflight_data {message cap : Address}
    (head : s.regs.rbx = l.head)
    (msg : s.regs.r13 = l.message.base)
    (out : s.regs.r14 = l.packet.base)
    (initial : s.regs.rcx = 32#64) (stack : s.regs.rsp = f.workingSP) :
    localData (preflightTrace base s l.recordCount message cap) =
      guardOperands l f (s.regs.r15) message := by
  have first := auth_data (base := base) (l := l) head
  cases accepted : authWord (s.regs.r15) l.recordCount with
  | none => simp only [preflightTrace,guardOperands,accepted,first]
  | some len =>
    have size := auth_value base s l.recordCount initial accepted
    obtain ⟨_,sp,_,_,_,src,dst,code⟩ := auth_preserves base s l.recordCount
    simp only [preflightTrace,guardOperands,accepted,localData_append,first]
    rw [sizing_data (l := l) size (src.trans msg) (dst.trans out) (sp.trans stack),code]

def checkOperands (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) : List Touch :=
  (spillOperands f ++ [.data false (l.head + 32#64) 8]) ++
    guardOperands l f i.flag.toBitVec (BitVec.ofNat 64 i.message.size)

theorem check_data (entry : Entry p calls g auth l f i text s) :
    localData (checkTrace l s i) = checkOperands l f i := by
  rw [checkTrace,localData_append,entry_data entry,checkOperands]
  apply congrArg (List.append _)
  let u := initialArgs s i
  have head : u.regs.rbx = l.head := entry.abi.1
  have msg : u.regs.r13 = l.message.base := entry.abi.2.2.2.1
  have out : u.regs.r14 = l.packet.base := entry.abi.2.2.2.2
  have sp : u.regs.rsp = f.workingSP := by
    rw [Frame.workingSP,Frame.privateSize,entry.arch,entry.ptr]
    exact (setup_cursor s).2.1
  exact preflight_data (l := l) (s := u) (base := s.rip)
    (message := BitVec.ofNat 64 i.message.size) (cap := BitVec.ofNat 64 l.packet.bytes)
    head msg out rfl sp

end Discv5.PacketEncode.X86_64
