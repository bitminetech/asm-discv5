import ImportedProofs.Discv5RequestEnd.X86_64RemoveInput

namespace Discv5.Requirements.NodeRemove.X86_64

open X86 Discv5.Baseline Discv5.Model.NodeRemove.X86_64
open Discv5.Reference.NodeCount (slots slotSize)
open Discv5.Reference.NodeRemove (stores Store)

structure RequestEndHost (code : Address → Prop) (a : Authority) (s : Cpu) : Prop where
  image : ImageLoaded s.rip s.mem
  canonicalSites : ∀ site : Fin 31, canonical (sitePC s.rip site) = true
  codeValid : (codeExtent s.rip).Valid
  codeExec : Grant a.exec (codeExtent s.rip)
  scratchRead : Grant a.read (scratchExtent s)
  tableRead : Grant a.read (tableExtent (tableBase s))
  tableWrite : Grant a.write (tableExtent (tableBase s))
  stackRead : Grant a.read (stackExtent s)
  returnExecutable : a.exec (continuation s)
  returnOutside : ∀ site : Fin 31, continuation s ≠ sitePC s.rip site
  text : ∀ q, (codeExtent s.rip).Contains q → code q

end Discv5.Requirements.NodeRemove.X86_64

namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem remove_entry {u : Cpu} {authr : Requirements.NodeRemove.X86_64.Authority} (o : Start l i book d code initial)
    (parent : Located l code initial (peerBase i n) (sitePC initial.rip 35) s)
    (call : Handoff l code s u (childPC initial.rip .node_remove) (sitePC initial.rip 38))
    (arg : RemoveArgs l (peerBase i n) u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i (byteView u.mem)) (hit : peer i = some n)
    (host : Requirements.NodeRemove.X86_64.RequestEndHost code authr u) :
    Requirements.NodeRemove.X86_64.Entry authr u := by
  have v := o.space.valid
  have aligned := (call.bounds o).2.1
  have area : SendMessage.Within (⟨Model.NodeRemove.X86_64.tableBase u,442*448⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.table baseAddr data,baseAddr]
    exact SendMessage.offset_within (off := 2096) (n := 442*448) v.state.1
      (by change 2096+442*448 ≤ 245392; decide) (by decide)
  have work : SendMessage.Within (⟨Model.NodeRemove.X86_64.scratch u,32⟩ : Crypto.Baseline.Region) l.scratch := by
    rw [arg.scratch]
    exact scratch_area v
  refine {
    call := ?_
    stateOffsetValid := by
      change (u.mem.readSize .q (u.regs.rdi + 8)).toNat + 2096 < 2^64
      rw [arg.root data]
      have size : l.state.toNat+245392 ≤ 2^64 := v.state.1
      omega
    stackAligned := aligned
    codeExec := host.codeExec
    scratchRead := host.scratchRead
    tableRead := host.tableRead
    tableWrite := host.tableWrite
    stackRead := host.stackRead
    directionClear := call.direction o parent.toPinned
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
    canonicalSites := host.canonicalSites
    stackValid := (call.link o).1
    stackTable := fun q c t =>
      (LookupAdvance.data_region o.space (.inl (area.2 q t))).2.1 ((call.link o).2 q c)
    returnSafe := by rw [show Model.NodeRemove.X86_64.continuation u = (sitePC initial.rip 38) from call.back]; exact o.valid _ }

end Discv5.RequestEnd.X86_64
