import ImportedProofs.Discv5OnFindNode.Space
import Proofs.Discv5OnFindNodeRISCV64Parse
import Proofs.Discv5OnFindNodeRISCV64Unique
import Proofs.Discv5OnFindNodeRISCV64Select
import Proofs.Discv5OnFindNodeRISCV64Scan
import Proofs.Discv5OnFindNodeRISCV64SlotStep
import Proofs.Discv5OnFindNodeRISCV64Liveness
import Proofs.Discv5OnFindNodeRISCV64Nonlocal
import Equal.Discv5MsgFieldRISCV64
import Equal.Discv5ItemUIntRISCV64
import Equal.Discv5LogDistanceRISCV64
import Equal.Discv5NodesPackRISCV64
noncomputable section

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

structure Links : Prop where
  field : Discv5.Requirements.MsgField.RISCV64.Expected
  item : Discv5.ItemUInt.RISCV64.EqualStatement
  distance : Discv5.LogDistance.RISCV64.EqualStatement
  pack : Equal Discv5.NodesPack.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_msg_field.equal,RISCV64.discv5_item_uint.equal,
    RISCV64.discv5_log_distance.equal,RISCV64.discv5_nodes_pack.equal,
    fun _ hit => every_call_site_exact hit⟩

def startTrace (base : Address) (initial : Machine) :=
  observed initial base (siteAt 0) :: spillTrace initial base 13

structure Start (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine) : Prop where
  entry : SaveEntry p initial base
  arch : l.isa = .riscv64
  sp : (stack initial).base = top l
  work : initial.regs.get? .x10 = some l.scratch.base
  image : ∀ q, (callerCode base).Contains q → code q
  envelope : Bounds l code
  before : Supplied l i d (ramView p initial)
  unique : Reply.RISCV64.Unique p l (reserve l code)
  scratchAligned : l.scratch.base.toNat % 8 = 0
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1

namespace Start
variable (o : Start p base l i d code initial)
include o

theorem parent : own l = ⟨(stack initial).base,112⟩ := by
  unfold own
  rw [← o.sp,o.arch]

theorem covers {q} (hit : (stack initial).Contains q) : (own l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : SaveFrame l code (ramView p initial) (ramView p (pushState p initial base 13)) := by
  intro q area free
  have frame := (prologue_frame o.entry 13 (by decide)).outside (p.physical q) (by
    rintro ⟨b,hit,same⟩
    have loc := o.covers hit
    have eq := o.unique q b area (.inl (.inl (.inl (.inr loc)))) same
    exact free (eq.symm ▸ loc))
  exact congrArg (fun v => Option.getD v 0) frame

theorem initial_path :
    BodyReplay base (link initial) initial (startTrace base initial) (pushState p initial base 13) :=
  (setup o.entry).1

end Start
end Discv5.OnFindNode.RISCV64
