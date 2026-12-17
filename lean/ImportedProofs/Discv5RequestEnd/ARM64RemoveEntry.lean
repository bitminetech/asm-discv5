import ImportedProofs.Discv5RequestEnd.ARM64RemoveInput

namespace Discv5.Requirements.NodeRemove.ARM64

open Arm64 Discv5.Baseline Discv5.Model.NodeRemove.ARM64
open Discv5.Reference.NodeCount (slotAddress slots)
open Discv5.Reference.NodeRemove (Store stores)

structure RequestEndHost (code : Address → Prop) (s : State) : Prop where
  image : ImageLoaded s.pc s.mem
  codeValid : (codeExtent s.pc).Valid
  stateRead : s.mem.canRead (scratch s + 8#64) 8 = true
  nowRead : s.mem.canRead (scratch s + 24#64) 8 = true
  markerRead : ∀ i < slots, s.mem.canRead (slotAddress (tableBase s) i + 104#64) 1 = true
  bucketRead : ∀ i < slots, s.mem.canRead (slotAddress (tableBase s) i + 105#64) 1 = true
  addedRead : ∀ i < slots, s.mem.canRead (slotAddress (tableBase s) i + 120#64) 8 = true
  write : ∀ i < slots, PromotionGrants s.mem (slotAddress (tableBase s) i)
  returnExecutable : s.mem.canExec (link s) 4 = true
  returnOutside : ∀ site : Fin 32, link s ≠ sitePC s.pc site
  text : ∀ q, (codeExtent s.pc).Contains q → code q

end Discv5.Requirements.NodeRemove.ARM64

namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem remove_entry {u : State} (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .node_remove) (sitePC initial.pc 37))
    (arg : RemoveArgs l (peerBase i n) u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i u.mem) (hit : peer i = some n)
    (host : Requirements.NodeRemove.ARM64.RequestEndHost code u) :
    Requirements.NodeRemove.ARM64.Entry u := by
  have v := o.space.valid
  have aligned := (call.bounds o).2.1
  have area : SendMessage.Within (⟨Model.NodeRemove.ARM64.tableBase u,442*448⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.table baseAddr data,baseAddr]
    exact SendMessage.offset_within (off := 2096) (n := 442*448) v.state.1
      (by change 2096+442*448 ≤ 245392; decide) (by decide)
  have work : SendMessage.Within (⟨Model.NodeRemove.ARM64.scratch u,32⟩ : Crypto.Baseline.Region) l.scratch := by
    rw [arg.scratch]
    exact scratch_area v
  refine {
    call := ?_
    stateOffsetValid := by
      rw [arg.root data]
      have size : l.state.toNat+245392 ≤ 2^64 := v.state.1
      omega
    stackAligned := aligned
    returnAligned := by rw [show Model.NodeRemove.ARM64.link u = (sitePC initial.pc 37) from call.back]; exact (o.entry.callerImage 37).1
    returnExecutable := host.returnExecutable
    returnOutside := host.returnOutside }
  rw [arg.index o baseAddr data hit]
  exact {
    selected := by rw [arg.selected,arg.table baseAddr data]; rfl
    inside := (peer_bound hit).1
    tableValid := area.1
    tableNonzero := by rw [arg.table baseAddr data,baseAddr]; exact (nodes_valid v).2
    start := ⟨host.image,(BitVec.add_zero _).symm,call.live⟩
    codeValid := host.codeValid
    scratchValid := work.1
    codeTable := fun q c t =>
      (o.space.text q (.inl (.inl (host.text q c)))).2 (.inr (.inl (area.2 q t)))
    scratchTable := fun q c t => v.stateScratch q ⟨area.2 q t,work.2 q c⟩
    stateRead := host.stateRead
    nowRead := host.nowRead
    markerRead := host.markerRead
    bucketRead := host.bucketRead
    addedRead := host.addedRead
    write := host.write }

end Discv5.RequestEnd.ARM64
