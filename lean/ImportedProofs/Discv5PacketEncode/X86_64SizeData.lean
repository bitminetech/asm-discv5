import ImportedProofs.Discv5PacketEncode.X86_64GuardData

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


theorem sizing_data {len message cap : Address}
    (size : s.regs.rcx = len)
    (source : s.regs.r13 = l.message.base)
    (output : s.regs.r14 = l.packet.base)
    (stack : s.regs.rsp = f.workingSP) :
    localData (sizingTrace base s message cap) =
      sizingOperands l f (s.regs.r15) len message := by
  let a := headerState base s
  let b := totalState a message
  let c := limitState base b
  have hm : a.regs.r13 = l.message.base := source
  have ho : c.regs.r14 = l.packet.base :=
    (total_result a message).2.1.trans output
  have same : a.regs.r15 = s.regs.r15 := rfl
  have hs : localData (headerTrace s) = [.data true (f.workingSP + 2344#64) 8] := by
    change [Touch.data true (s.regs.rsp + 0#64 + 2344#64) 8] = _
    rw [stack,BitVec.add_zero]
  have ptr : b.regs.rsp = f.workingSP := (total_result a message).2.2.2.1.trans stack
  have ls : localData (limitTrace b) = [.data true (f.workingSP + 2352#64) 8] := by
    change [Touch.data true (b.regs.rsp + 0#64 + 2352#64) 8] = _
    rw [ptr,BitVec.add_zero]
  have needed : bytesNeeded s message = wireTotal (s.regs.r15) (len+39#64) message := by
    unfold bytesNeeded headerSize
    rw [size]
  simp only [sizingTrace,sizingOperands,needed]
  split <;> simp only [localData_append]
  · rw [hs,ls,total_data (l := l) hm,same]
  · rw [hs,ls,total_data (l := l) hm,same,capacity_data (l := l) ho]

end Discv5.PacketEncode.X86_64
