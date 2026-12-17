import ImportedProofs.Discv5OnFindNode.RISCV64Identity

noncomputable section

namespace Discv5.LogDistance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.RISCV64.LinuxRAM Discv5.Baseline

structure FindMapping (mapping : LinuxMapping) (s : Machine) (base : Address) (imageCode : Address → Prop) : Prop where
  text : ∀ q, (textRegion base).Contains q → imageCode q
  codeAlignment : base.toNat % 4 = 0
  codeExtent : (textRegion base).Valid
  image : LoadedImage mapping base
  linkAligned : (link s).toNat % 2 = 0
  linkOutside : ¬ (textRegion base).Contains (link s)
  linkExecutable : mapping.executable (link s)
  platform : LinuxBoundary mapping s (textRegion base) (byteLoan (pointer s))
  rightPlatform : LinuxBoundary mapping s (textRegion base) (byteLoan (rightPointer s))

end Discv5.LogDistance.RISCV64

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

structure LogArgs (p : Placement) (l : Layout) (i : Input) (j : Nat) (s : Machine) : Prop extends AtChild l s where
  left : LogDistance.RISCV64.pointer s = l.state + 72#64
  right : LogDistance.RISCV64.rightPointer s = memberAt l j
  fit : j < 442
  activeSlot : active i j
  nodes : Routing l i (ramView p s)
  leftReg : s.regs.get? .x10 = some (LogDistance.RISCV64.pointer s)
  rightReg : s.regs.get? .x11 = some (LogDistance.RISCV64.rightPointer s)
  linkReg : s.regs.get? .x1 = some (link s)

namespace LogArgs
variable (h : LogArgs p l i j s)
include h

theorem enter (o : Start p base l i d code initial)
    (m : LogDistance.RISCV64.FindMapping (view p s) s (childPC base .log_distance) code)
    (pc : s.regs.get? .PC = some (childPC base .log_distance)) :
    LogDistance.RISCV64.Entry (view p s) s (childPC base .log_distance) := by
  have v := o.before.valid
  refine ⟨pc,m.codeAlignment,m.codeExtent,?_,?_,m.image,h.leftReg,h.rightReg,
    ⟨_,h.sp,o.envelope.aligned v⟩,h.linkReg,m.linkAligned,m.linkOutside,m.linkExecutable,
    m.platform,m.rightPlatform⟩
  · rw [h.left]; exact local_valid v
  · rw [h.right]; exact peer_valid v h.fit

theorem returned {xs} (checked : Equal LogDistance.RISCV64.requirements)
    (entry : LogDistance.RISCV64.Entry (view p s) s (childPC base .log_distance)) (run : LogDistance.RISCV64.Completed (childPC base .log_distance) s t xs) :
    t.regs.get? .x10 = some (BitVec.ofNat 64 (distance i j)) := by
  have result := checked.reference (view p s) s (childPC base .log_distance) t xs entry run
  rw [h.left,h.right,identity_value h.nodes.localId,
    identity_value (h.nodes.peerId j h.fit h.activeSlot)] at result
  exact result

end LogArgs
end Discv5.OnFindNode.RISCV64
