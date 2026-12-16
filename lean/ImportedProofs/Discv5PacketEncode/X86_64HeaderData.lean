import ImportedProofs.Discv5PacketEncode.X86_64Operand
import ImportedProofs.Discv5PacketEncode.X86_64ChildCost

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


def headerData (l : Layout) (f : Discv5.PacketEncode.Frame) : HeaderPoint → List Touch
  | .version => [Touch.data true (l.head + 574#64) 1,Touch.data true (l.head + 575#64) 1,
      Touch.data true (l.head + 576#64) 1]
  | .width => [Touch.data false (f.workingSP + 2344#64) 8,
      Touch.data true (l.head + 589#64) 1,Touch.data true (l.head + 590#64) 1]
  | .authWidths => [Touch.data true (l.head + 623#64) 1,Touch.data true (l.head + 624#64) 1]
  | .sequence => [Touch.data false (l.head + 88#64) 8,Touch.data true (f.workingSP - 8#64) 8]
  | .record => [Touch.data false (l.head + 208#64) 8,Touch.data false (l.head + 216#64) 8,Touch.data true (f.workingSP - 8#64) 8]
  | .iv | .protocol | .nonce | .sender | .signature | .ephemeral | .idNonce =>
    [Touch.data true (f.workingSP - 8#64) 8]
  | _ => []

theorem HeaderBlock.data {j e} {t : Cpu}
    (rel : Relocations base p calls)
    (run : HeaderBlock base p calls g l f i a text j s e t) :
    localData e.localOps = headerData l f j := by
  obtain ⟨_,start⟩ := run.start
  cases run.plan with
  | field edge tr => cases edge <;> rw [headerData,← start.sp] <;> rfl
  | protocol tr => rw [headerData,← start.sp]; rfl
  | sequence tr =>
    change [Touch.data false (s.regs.rbx + 0#64 + 88#64) 8,Touch.data true (s.regs.rsp - 8#64) 8] = _
    rw [start.regs.head,start.sp]
    simp [headerData]
  | record tr =>
    change [Touch.data false (s.regs.rbx + 0#64 + 208#64) 8,
      Touch.data false (s.regs.rbx + 0#64 + 216#64) 8,Touch.data true (s.regs.rsp - 8#64) 8] = _
    rw [start.regs.head,start.sp]
    simp [headerData]
  | version =>
    have ptr := start.ptr
    simp only [headerPointer] at ptr
    change [Touch.data true (s.regs.rax + 0#64 + 0#64) 1,
      Touch.data true (s.regs.rax + 0#64 + 1#64) 1,
      Touch.data true (s.regs.rax + 0#64 + 2#64) 1] = _
    simp [ptr,headerData,BitVec.add_assoc]
  | width =>
    have ptr := start.ptr
    simp only [headerPointer] at ptr
    let v := widthReady s (BitVec.ofNat 64 (clear i a).size)
    have moved : v.regs.rdi = s.regs.rax :=
      (width_path rel start.pc start.lengths.1).2.2.2.2.1
    change [Touch.data false (s.regs.rsp + 0#64 + 2344#64) 8,
      Touch.data true (v.regs.rdi + 0#64 + 0#64) 1,
      Touch.data true (v.regs.rdi + 0#64 + 1#64) 1] = _
    simp [moved,ptr,headerData,start.sp,BitVec.add_assoc]
  | authWidths =>
    have ptr := start.ptr
    simp only [headerPointer] at ptr
    change [Touch.data true (s.regs.rax + 0#64 + 0#64) 1,
      Touch.data true (s.regs.rax + 0#64 + 1#64) 1] = _
    simp [ptr,headerData,BitVec.add_assoc]
  | _ => rfl

end Discv5.PacketEncode.X86_64
