import ImportedProofs.Discv5PacketEncode.RISCV64Operand
import ImportedProofs.Discv5PacketEncode.RISCV64ChildCost

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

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

theorem HeaderBlock.data {j e} {t : Machine}
    (run : HeaderBlock linked p base stop l f i a text j s e t) :
    localData e.localOps = headerData l j := by
  obtain ⟨_,start⟩ := run.start
  cases run.plan with
  | field edge tr => cases edge <;> rfl
  | sequence tr =>
    change [atBase false (s.regs.get? .x9) 88#64 8] = _
    rw [start.regs.head]; rfl
  | record tr =>
    let u := record2 s base l.head (BitVec.ofNat 64 l.recordOffset)
    change [atBase false (s.regs.get? .x9) 208#64 8,
      atBase false (u.regs.get? .x9) 216#64 8] = _
    simp [u,record2,record1,record0,advanceData,read_put_other,start.regs.head,atBase,headerData]
  | version =>
    have ptr := start.ptr
    simp only [headerPointer] at ptr
    let addr := l.head + 574#64
    change [atBase true ((s).regs.get? .x10) 0#64 1,
      atBase true ((version2 p s base addr).regs.get? .x10) 1#64 1,
      atBase true ((version3 p s base addr).regs.get? .x10) 2#64 1] = _
    simp [version3,version2,version1,putByte,Discv5.StoreBE.RISCV64.patchRAM,
      advanceData,read_put_other,ptr,atBase,headerData,BitVec.add_assoc]
  | width =>
    have ptr := start.ptr
    simp only [headerPointer] at ptr
    let addr := l.head + 589#64
    let h := BitVec.ofNat 64 (clear i a).size
    let v := widthReady s base h
    change [atBase true ((v).regs.get? .x10) 0#64 1,
      atBase true ((sizeBytes1 p v base addr (h-39#64)).regs.get? .x10) 1#64 1] = _
    simp [sizeBytes1,v,widthReady,widthSub,putByte,Discv5.StoreBE.RISCV64.patchRAM,
      advanceData,read_put_other,ptr,atBase,headerData,BitVec.add_assoc]
  | authWidths =>
    have ptr := start.ptr
    simp only [headerPointer] at ptr
    let addr := l.head + 623#64
    change [atBase true ((authWidths1 p s base addr).regs.get? .x10) 0#64 1,
      atBase true ((authWidths3 p s base addr).regs.get? .x10) 1#64 1] = _
    simp [authWidths3,authWidths2,authWidths1,putByte,Discv5.StoreBE.RISCV64.patchRAM,
      advanceData,read_put_other,ptr,atBase,headerData,BitVec.add_assoc]
  | _ => rfl

end Discv5.PacketEncode.RISCV64
