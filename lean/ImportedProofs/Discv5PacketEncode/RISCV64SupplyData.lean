import ImportedProofs.Discv5PacketEncode.RISCV64Supply
import ImportedProofs.Discv5PacketEncode.RISCV64Operand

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

open Discv5.Bucket.RISCV64 (word_regs)

def supplyData (l : Layout) (f : Discv5.PacketEncode.Frame) : Supply → List Touch
  | .plain => [.data true (l.head + 544#64) 8,
      .data true (l.head + 528#64) 8,
      .data true (l.head + 536#64) 8,
      .data true (f.workingSP + 128#64) 8,
      .data true (f.workingSP + 112#64) 8,
      .data true (f.workingSP + 120#64) 8,
      .data true (f.workingSP + 648#64) 8,
      .data true (f.workingSP + 632#64) 8,
      .data true (f.workingSP + 640#64) 8]
  | .iv => [.data true (l.packet.base + 8#64) 8,
      .data true (l.packet.base + 16#64) 8]
  | .masked => []
  | .sealedBody => [.data false (f.workingSP + 1168#64) 8]

theorem SupplyBlock.data {j e} {t : Machine}
    (run : SupplyBlock linked p base stop l f i a j s e t) :
    localData e.localOps = supplyData l f j := by
  rw [run.ops]
  cases j with
  | plain =>
    let n := BitVec.ofNat 64 (clear i a).size
    let t := aadListState linked p s base l.head n
    let u := plainListState linked p t base f.workingSP n
    change [atBase true (s.regs.get? .x9) 544#64 8,
      atBase true ((aadList2 linked p s base l.head n).regs.get? .x9) 528#64 8,
      atBase true ((aadList4 linked p s base l.head n).regs.get? .x9) 536#64 8,
      atBase true ((plainList2 linked t base f.workingSP n).regs.get? .x6) 16#64 8,
      atBase true ((plainList4 linked p t base f.workingSP n).regs.get? .x6) 0#64 8,
      atBase true ((plainList6 linked p t base f.workingSP n).regs.get? .x6) 8#64 8,
      atBase true ((maskList1 linked u base f.workingSP).regs.get? .x6) 16#64 8,
      atBase true ((maskList3 linked p u base f.workingSP).regs.get? .x6) 0#64 8,
      atBase true ((maskList5 linked p u base f.workingSP).regs.get? .x6) 8#64 8] = _
    simp [aadList4,aadList3,aadList2,aadList1,plainList6,plainList5,plainList4,plainList3,
      plainList2,maskList5,maskList4,maskList3,maskList2,maskList1,storedWord,word_regs,
      advanceData,read_put_other,read_put,run.regs.head,supplyData,atBase,BitVec.add_assoc]
  | iv =>
    change [atBase true ((wireList1 linked s base).regs.get? .x21) 8#64 8,
      atBase true ((wireList2 linked p s base l.packet.base).regs.get? .x21) 16#64 8] = _
    simp [wireList2,wireList1,storedWord,word_regs,advanceData,read_put_other,run.regs.out,
      supplyData,atBase]
  | masked => rfl
  | sealedBody =>
    let u := tailSourceArgs s base (Segment.sealedBody.dst l f i a) f.workingSP
    change [atBase false (u.regs.get? .x5) 16#64 8] = _
    simp [u,tailSourceArgs,advanceData,read_put_other,read_put,supplyData,atBase,BitVec.add_assoc]

end Discv5.PacketEncode.RISCV64
