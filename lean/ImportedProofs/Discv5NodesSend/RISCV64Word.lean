import Requirements.Discv5RLPUIntRISCV64
import ImportedProofs.Discv5NodesSend.RISCV64Write

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {a : Id} {value : Word}

structure AtChild (l : Layout) (s : Machine) : Prop where
  arch : l.isa = .riscv64
  sp : (stackPointer s) = level l
  known : s.regs.get? .x2 = some (stackPointer s)

theorem AtChild.align (h : AtChild l s) (g : Space l i r code) : (stackPointer s).toNat % 16 = 0 := by
  have width : (Reply.upper l).bytes = 112 := by rw [Reply.upper,h.arch]
  have pre := g.inner.valid.stackAlign
  have link : l.linkBytes = 0 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,g.level_nat,width]
  omega

structure ScalarArgs (l : Layout) (a : Id) (value : Word) (s : Machine) : Prop extends AtChild l s where
  ptr : RLPUInt.RISCV64.pointer s = atField l a.length
  valueEq : RLPUInt.RISCV64.inputValue s = value
  ptrReg : s.regs.get? .x10 = some (RLPUInt.RISCV64.pointer s)
  valueReg : s.regs.get? .x11 = some (RLPUInt.RISCV64.inputValue s)
  linkReg : s.regs.get? .x1 = some (RLPUInt.RISCV64.link s)

theorem ScalarArgs.output (h : ScalarArgs l a value s) :
    RLPUInt.RISCV64.output s = ⟨atField l a.length,(RLPUInt.reference value).length⟩ := by
  rw [RLPUInt.RISCV64.output,RLPUInt.RISCV64.result,h.ptr,h.valueEq]

structure ScalarMapping (p : Placement) (s : Machine) (pc : Address) (image : Address → Prop) : Prop where
  aligned : pc.toNat % 4 = 0
  valid : (RLPUInt.RISCV64.textRegion pc).Valid
  text : ∀ q, (RLPUInt.RISCV64.textRegion pc).Contains q → image q
  loaded : RLPUInt.RISCV64.CodeLoaded (scalarLayout p) pc s
  back : (RLPUInt.RISCV64.link s).toNat % 2 = 0
  outside : ¬(RLPUInt.RISCV64.textRegion pc).Contains (RLPUInt.RISCV64.link s)
  resume : p.executable (RLPUInt.RISCV64.link s)
  platform : RLPUInt.RISCV64.LinuxBoundary (scalarLayout p) s (RLPUInt.RISCV64.textRegion pc)
    (RLPUInt.RISCV64.output s)

theorem scalar_entry (g : Space l i r code) (h : ScalarArgs l a value s)
    (grant : Slice l code a (RLPUInt.reference value))
    (m : ScalarMapping p s (childPC base .scalar) code)
    (pc : s.regs.get? .PC = some (childPC base .scalar)) :
    RLPUInt.RISCV64.Entry (scalarLayout p) s (childPC base .scalar) := by
  refine ⟨pc,m.aligned,m.valid,?_,?_,m.loaded,h.ptrReg,h.valueReg,⟨_,h.known,h.align g⟩,
    h.linkReg,m.back,m.outside,m.resume,m.platform⟩
  · rw [h.output]; exact grant.inside.1
  · rw [h.output]; exact grant.endOK

end Discv5.NodesSend.RISCV64
