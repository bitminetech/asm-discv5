import ImportedProofs.Discv5RequestDispatch.RISCV64Carry
import ImportedProofs.Discv5RequestStart.RISCV64Build
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

theorem Start.slot_align (o : Start p base l i a code initial)
    (j : Fin 32) (off width : Nat) (fit : off+width ≤ 152)
    (size : width = 2 ∨ width = 4 ∨ width = 8) (even : off % width = 0) :
    ((record l j.val).base+BitVec.ofNat 64 off).toNat % width = 0 := by
  have v := o.space.valid
  have pos : 0 < width := by omega
  have r := record_inside v j.isLt
  have addr : (record l j.val).base.toNat = l.state.toNat + (233136 + 152*j.val) :=
    SendMessage.offset_nat v.state.1 (off := 233136+152*j.val) (n := 152)
      (by change 233136+152*j.val+152 ≤ 245392; omega) (by decide)
  have eq : ((record l j.val).base+BitVec.ofNat 64 off).toNat = (record l j.val).base.toNat+off :=
    SendMessage.offset_nat r.1 fit pos
  rw [eq,addr]
  have := o.linear.aligned
  rcases size with rfl|rfl|rfl <;> omega

theorem Pinned.carry {q z : Address}
    (h : Pinned p base l a code initial j.val q s)
    (reg : Carry s t) (pc : t.regs.get? .PC = some z)
    (keep : Preserved l code (ramView p s) (ramView p t)) :
    Pinned p base l a code initial j.val z t := by
  refine ⟨pc,?_,?_,?_,reg.fixed.trans h.fixed,reg.known h.live,h.frame.trans keep,?_,?_,?_,?_⟩
  · exact (reg.reg _ (by decide) (by decide) (by decide) (by decide)).trans h.sp
  · exact (reg.reg _ (by decide) (by decide) (by decide) (by decide)).trans h.work
  · exact (reg.reg _ (by decide) (by decide) (by decide) (by decide)).trans h.slot
  · exact (reg.reg _ (by decide) (by decide) (by decide) (by decide)).trans h.peer
  · exact (reg.reg _ (by decide) (by decide) (by decide) (by decide)).trans h.kind
  · exact (reg.reg _ (by decide) (by decide) (by decide) (by decide)).trans h.count
  · exact (reg.reg _ (by decide) (by decide) (by decide) (by decide)).trans h.dist


end Discv5.RequestStart.RISCV64
