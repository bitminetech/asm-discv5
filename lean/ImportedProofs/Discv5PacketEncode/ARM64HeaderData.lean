import ImportedProofs.Discv5PacketEncode.ARM64Operand
import ImportedProofs.Discv5PacketEncode.ARM64ChildCost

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


def headerData (l : Layout) : HeaderPoint → List Touch
  | .version => [Touch.data true (l.head + 574#64) 1,Touch.data true (l.head + 575#64) 1,
      Touch.data true (l.head + 576#64) 1]
  | .width => [Touch.data true (l.head + 589#64) 1,Touch.data true (l.head + 590#64) 1]
  | .authWidths => [Touch.data true (l.head + 623#64) 1,Touch.data true (l.head + 624#64) 1]
  | .sequence => [Touch.data false (l.head + 88#64) 8]
  | .record => [Touch.data false (l.head + 208#64) 8,Touch.data false (l.head + 216#64) 8]
  | _ => []

theorem HeaderBlock.data {j e} {t : State}
    (run : HeaderBlock base p calls l f i a text j s e t) :
    localData e.localOps = headerData l j := by
  obtain ⟨_,start⟩ := run.start
  cases run.plan with
  | field edge tr => cases edge <;> rfl
  | sequence tr =>
    change [Touch.data false (s.readReg64 (.gpr 19) + 88#64) 8] = _
    rw [start.regs.head]
    rfl
  | record tr =>
    change [Touch.data false (s.readReg64 (.gpr 19) + 208#64) 8,
      Touch.data false (s.readReg64 (.gpr 19) + 216#64) 8] = _
    rw [start.regs.head]
    rfl
  | version =>
    have ptr := start.ptr
    simp only [headerPointer] at ptr
    change [Touch.data true (s.readReg64 .x0) 1,
      Touch.data true (s.readReg64 .x0 + 1#64) 1,
      Touch.data true (s.readReg64 .x0 + 1#64 + 1#64) 1] = _
    simp [ptr,headerData,BitVec.add_assoc]
  | width =>
    have ptr := start.ptr
    simp only [headerPointer] at ptr
    change [Touch.data true (s.readReg64 .x0) 1,
      Touch.data true (s.readReg64 .x0 + 1#64) 1] = _
    simp [ptr,headerData,BitVec.add_assoc]
  | authWidths =>
    have ptr := start.ptr
    simp only [headerPointer] at ptr
    change [Touch.data true (s.readReg64 .x0) 1,
      Touch.data true (s.readReg64 .x0 + 1#64) 1] = _
    simp [ptr,headerData,BitVec.add_assoc]
  | _ => rfl

end Discv5.PacketEncode.ARM64
