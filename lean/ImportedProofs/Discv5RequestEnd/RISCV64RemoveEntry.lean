import ImportedProofs.Discv5RequestEnd.RISCV64RemoveInput

noncomputable section

namespace Discv5.Requirements.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.NodeRemove.RISCV64
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)
open Discv5.Reference.NodeCount (slots slotSize)
open Discv5.Reference.NodeRemove (stores Store)

structure RequestEndHost (code : Address → Prop) (place : Placement) (s : Machine) : Prop where
  env : ReplayEnvironment place s (pc s) (contextRegion s) (tableRegion place s)
  linkAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnExecutable : place.executable (link s)
  returnOutside : ∀ site ∈ sites, link s ≠ pc s + BitVec.ofNat 64 site.offset
  text : ∀ q, (codeExtent s).Contains q → code q

end Discv5.Requirements.NodeRemove.RISCV64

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

theorem remove_entry {u : Machine} (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .node_remove) (sitePC base 44))
    (arg : RemoveArgs l (peerBase i n) u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i (ramView p u)) (hit : peer i = some n)
    (host : Requirements.NodeRemove.RISCV64.RequestEndHost code (removalMap p) u) :
    Requirements.NodeRemove.RISCV64.Entry (removalMap p) u := by
  have v := o.space.valid
  have aligned := (call.bounds o).2.1
  have area : SendMessage.Within (⟨Model.NodeRemove.RISCV64.tableBase ((removalMap p).mapping u) u,442*448⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.table baseAddr data,baseAddr]
    exact SendMessage.offset_within (off := 2096) (n := 442*448) v.state.1
      (by change 2096+442*448 ≤ 245392; decide) (by decide)
  have work : SendMessage.Within (⟨Model.NodeRemove.RISCV64.scratch u,32⟩ : Crypto.Baseline.Region) l.scratch := by
    rw [arg.scratch]
    exact scratch_area v
  refine {
    call := ?_
    stateOffsetValid := by
      rw [arg.root data]
      have size : l.state.toNat+245392 ≤ 2^64 := v.state.1
      omega
    stackAlign := ⟨_,call.sp,by rw [stackPointer,call.sp] at aligned; exact aligned⟩
    returnExecutable := host.returnExecutable
    returnOutside := host.returnOutside }
  rw [arg.index o baseAddr data hit]
  exact {
    selected := by rw [arg.selected,arg.table baseAddr data]; rfl
    inside := (peer_bound hit).1
    tableValid := area.1
    tableNonzero := by rw [arg.table baseAddr data,baseAddr]; exact (nodes_valid v).2
    env := host.env
    start := by rw [Model.NodeRemove.RISCV64.pc,call.pc]; rfl
    contextReg := by rw [arg.scratch]; exact arg.first
    removedReg := by rw [arg.selected]; exact arg.second
    linkReg := by
      obtain ⟨value,hv⟩ := call.live 0 (by decide)
      change u.regs.get? .x1 = some value at hv
      rw [Model.NodeRemove.RISCV64.link,hv]
      rfl
    linkAligned := host.linkAligned
    contextValid := work.1
    contextAligned := by rw [arg.scratch]; exact v.scratch.2
    tableAligned := by
      rw [arg.table baseAddr data,baseAddr]
      exact (SendMessage.offset_aligned (off := 2096) (n := 8)
        v.state (by change 2096+8 ≤ 245392; decide) (by decide) (by decide)).2 }

end Discv5.RequestEnd.RISCV64
