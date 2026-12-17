import ImportedProofs.Discv5RequestEnd.RISCV64Answer
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open Crypto.Baseline (Region)
open SendMessage (Within)
variable {addr : Address} {width : Nat}

theorem Pinned.edit (h : Pinned p base l code initial q s) (o : Start p base l i book d code initial)
    (area : Within (⟨addr,width⟩ : Crypto.Baseline.Region) l.stateArea)
    {v : Address}
    (w : RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t) addr width v)
    {next : Address} (pc : t.regs.get? .PC = some next)
    (carry : Carry s t) :
    Pinned p base l code initial next t := by
  have same := (w.edit area.1).text o.space area
  refine ⟨pc,(carry.reg .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp,
    (carry.reg .x26 (by decide) (by decide) (by decide) (by decide)).trans h.work,carry.fixed.trans h.fixed,carry.known h.live,?_,
    (carry.reg .x9 (by decide) (by decide) (by decide) (by decide)).trans h.target,
    (carry.reg .x18 (by decide) (by decide) (by decide) (by decide)).trans h.status⟩
  exact fun q hit => (same q (.inl (.inl hit))).trans (h.frame q hit)

theorem Start.aligned_flag (o : Start p base l i book d code initial) (j : Fin 16) :
    ((LookupAdvance.candidateArea l k j).base+104).toNat % 8 = 0 := by
  have size : l.stateArea.bytes = 245392 := rfl
  have eq : ((LookupAdvance.candidateArea l k j).base+104).toNat =
      l.state.toNat + (238000+1848*k.val+56+112*j.val+104) := by
    change (l.state + BitVec.ofNat 64 (238000+1848*k.val+56+112*j.val) + 104#64).toNat = _
    rw [BitVec.add_assoc,show 104#64 = BitVec.ofNat 64 104 from rfl,← BitVec.ofNat_add]
    exact SendMessage.offset_nat (n := 8) o.space.valid.state.1 (by omega) (by decide)
  rw [eq]
  have := o.linear.aligned
  omega

end Discv5.RequestEnd.RISCV64
