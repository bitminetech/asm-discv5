import ImportedProofs.Discv5PacketEncode.X86_64Contract
import ImportedProofs.Discv5PacketEncode.X86_64HeaderGuard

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


def spillOperands (f : Discv5.PacketEncode.Frame) : List Touch :=
  [.data true (f.low + 3960#64) 8,
    .data true (f.low + 3952#64) 8,
    .data true (f.low + 3944#64) 8,
    .data true (f.low + 3936#64) 8,
    .data true (f.low + 3928#64) 8,
    .data true (f.low + 3920#64) 8]

def returnOperands (f : Discv5.PacketEncode.Frame) : List Touch :=
  [.data false (f.low + 3920#64) 8,
    .data false (f.low + 3928#64) 8,
    .data false (f.low + 3936#64) 8,
    .data false (f.low + 3944#64) 8,
    .data false (f.low + 3952#64) 8,
    .data false (f.low + 3960#64) 8,
    .data false (f.low + 3968#64) 8]

theorem spill_data (entry : Entry p calls g auth l f i text s) :
    localData (prologueTrace s 6) = spillOperands f := by
  change [Touch.data true (s.regs.rsp - 0#64 - 8#64) 8,
      Touch.data true (s.regs.rsp - 8#64 - 8#64) 8,
      Touch.data true (s.regs.rsp - 16#64 - 8#64) 8,
      Touch.data true (s.regs.rsp - 24#64 - 8#64) 8,
      Touch.data true (s.regs.rsp - 32#64 - 8#64) 8,
      Touch.data true (s.regs.rsp - 40#64 - 8#64) 8] = _
  simp only [spillOperands,Frame.low,Frame.depth,entry.arch,entry.ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem restore_data (s t : Cpu)
    (ptr : f.sp = s.regs.rsp) (arch : f.isa = .x86_64) :
    localData (finishTrace s t) = returnOperands f := by
  change [Touch.data false (s.regs.rsp - 48#64) 8,
      Touch.data false (s.regs.rsp - 40#64) 8,
      Touch.data false (s.regs.rsp - 32#64) 8,
      Touch.data false (s.regs.rsp - 24#64) 8,
      Touch.data false (s.regs.rsp - 16#64) 8,
      Touch.data false (s.regs.rsp - 8#64) 8,
      Touch.data false (s.regs.rsp - 0#64) 8] = _
  simp only [returnOperands,Frame.low,Frame.depth,ptr,arch,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

end Discv5.PacketEncode.X86_64
