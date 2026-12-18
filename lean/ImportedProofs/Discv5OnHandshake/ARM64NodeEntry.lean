import ImportedProofs.Discv5OnHandshake.PutAreas
import ImportedProofs.Discv5OnHandshake.ARM64NodeArgs

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout)
open OnMessagePacket (callSP local_slice retained_outside retained_frame Retained Intact)
open PacketEncode (SameBytes)
open PacketEncode.ARM64 (fixedRegs)
open Arm64

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : State}

open RequestEnd (nodes_valid context_valid)

theorem node_entry {code : Word → Prop} {u : State}
    (v : l.Valid d) (call : AtChild base l q .node u)
    (arg : NodeArgs l u) (data : Searchable l i u.mem)
    (host : NodeFind.ARM64.RequestEndHost code u)
    (text : ∀ a, code a → ¬l.stack.Contains a)
    (back : (sitePC base (resumeSite .node)).toNat % 4 = 0) :
    NodeFind.ARM64.Entry u := by
  have ptr : u.sp = callSP l := call.sp
  obtain ⟨low,sub⟩ := local_slice (depth := 96) v (by decide) ptr
  have aligned : (u.sp).toNat % 16 = 0 := by rw [ptr]; exact call.aligned
  have area := put_areas v
  have idArea : SendMessage.Within ⟨NodeFind.ARM64.needle u,32⟩ l.scratch := by
    rw [arg.needle]
    exact area.id
  have needle (a : Word) (h : (NodeFind.ARM64.needleLoan u).Contains a) :
      l.scratch.Contains a ∨ l.stateArea.Contains a := .inl (idArea.2 a h)
  have work : u.readReg64 .x0 = l.scratch.base := arg.first
  have context (a : Word) (h : (NodeFind.ARM64.contextLoan u).Contains a) :
      l.scratch.Contains a ∨ l.stateArea.Contains a := by
    rw [NodeFind.ARM64.contextLoan,arg.context] at h
    exact .inl (area.context.2 a h)
  have table (a : Word) (h : (NodeFind.ARM64.tableLoan u).Contains a) :
      l.scratch.Contains a ∨ l.stateArea.Contains a := by
    rw [NodeFind.ARM64.tableLoan,arg.table data] at h
    exact .inr ((node_area v).2 a h)
  have apart (a : Word) (h : (NodeFind.ARM64.stack u).Contains a) :
      ¬(code a ∨ l.scratch.Contains a ∨ l.stateArea.Contains a) := by
    have st := sub.2 a h
    rintro (c|sc|state)
    · exact text a c st
    · exact v.stackScratch _ ⟨st,sc⟩
    · exact v.stackState _ ⟨st,state⟩
  exact {
    running := call.live
    callerImage := host.callerImage
    calleeImage := host.calleeImage
    callerValid := host.callerValid
    calleeValid := host.calleeValid
    calleeBelow := host.calleeBelow
    separateCode := host.separateCode
    stackLower := low
    stackAligned := aligned
    stackRead := host.stackRead
    stackWrite := host.stackWrite
    contextValid := by rw [work]; exact context_valid v
    needleValid := idArea.1
    tableValid := by rw [arg.root data]; exact (nodes_valid v).1
    tableNonzero := by rw [arg.table data]; exact (nodes_valid v).2
    contextRead := host.contextRead
    needleRead := host.needleRead
    markerRead := host.markerRead
    identifierRead := host.identifierRead
    stackCaller := fun q hit stack => apart q stack (.inl (host.text q (.inl hit)))
    stackCallee := fun q hit stack => apart q stack (.inl (host.text q (.inr hit)))
    stackContext := fun q hit stack => apart q stack (.inr (context q hit))
    stackNeedle := fun q hit stack => apart q stack (.inr (needle q hit))
    stackTable := fun q hit stack => apart q stack (.inr (table q hit))
    returnOutside := host.returnOutside
    returnAligned := by rw [show NodeFind.ARM64.returnPC u = (sitePC base (resumeSite .node)) from call.link]; exact back
    returnExecutable := host.returnExecutable }

end Discv5.OnHandshake.ARM64
