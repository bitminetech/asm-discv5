import ImportedProofs.Discv5OnHandshake.PutAreas
import ImportedProofs.Discv5OnHandshake.X86_64NodeArgs

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout)
open OnMessagePacket (callSP local_slice retained_outside retained_frame Retained Intact)
open PacketEncode (SameBytes)
open PacketEncode.X86_64 (fixedRegs)
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : Cpu} {auth : NodeFind.X86_64.Authority}

open RequestEnd (nodes_valid context_valid)

theorem node_entry {code : Word → Prop} {u : Cpu}
    (v : l.Valid d) (arch : l.isa = .x86_64) (call : AtChild base l q .node u)
    (arg : NodeArgs l u) (data : Searchable l i (byteView u.mem))
    (host : NodeFind.X86_64.RequestEndHost code auth u)
    (text : ∀ a, code a → ¬l.stack.Contains a)
    (back : canonical (sitePC base (resumeSite .node)) = true) :
    NodeFind.X86_64.Entry auth u := by
  have ptr : u.regs.rsp = callSP l := call.sp
  obtain ⟨low,sub⟩ := local_slice (depth := 64) v (by decide) ptr
  have aligned : (u.regs.rsp).toNat % 16 = 8 := by rw [ptr]; exact call.aligned
  have retArea := link_region v arch
  rw [← ptr] at retArea
  have area := put_areas v
  have idArea : SendMessage.Within ⟨NodeFind.X86_64.needle u,32⟩ l.scratch := by
    rw [arg.needle]
    exact area.id
  have needle (a : Word) (h : (NodeFind.X86_64.needleLoan u).Contains a) :
      l.scratch.Contains a ∨ l.stateArea.Contains a := .inl (idArea.2 a h)
  have work : u.regs.rdi = l.scratch.base := arg.first
  have context (a : Word) (h : (NodeFind.X86_64.contextLoan u).Contains a) :
      l.scratch.Contains a ∨ l.stateArea.Contains a := by
    rw [NodeFind.X86_64.contextLoan,arg.context] at h
    exact .inl (area.context.2 a h)
  have table (a : Word) (h : (NodeFind.X86_64.tableLoan u).Contains a) :
      l.scratch.Contains a ∨ l.stateArea.Contains a := by
    rw [NodeFind.X86_64.tableLoan,arg.table data] at h
    exact .inr ((node_area v).2 a h)
  have apart (a : Word) (h : (NodeFind.X86_64.stack u).Contains a) :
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
    callerCodeValid := host.callerCodeValid
    calleeCodeValid := host.calleeCodeValid
    calleeBelow := host.calleeBelow
    separateCode := host.separateCode
    stackLower := low
    stackAligned := aligned
    directionClear := call.forward
    returnSlotValid := retArea.1
    contextValid := by rw [work]; exact context_valid v
    needleValid := idArea.1
    tableValid := by rw [arg.root data]; exact (nodes_valid v).1
    callerExecutable := host.callerExecutable
    calleeExecutable := host.calleeExecutable
    contextReadable := host.contextReadable
    needleReadable := host.needleReadable
    tableReadable := host.tableReadable
    stackReadable := host.stackReadable
    stackWritable := host.stackWritable
    returnReadable := host.returnReadable
    stackSeparate := by
      intro q stack
      have exclude := apart q stack
      refine ⟨fun text => exclude (.inl (host.text q (.inl text))),
        fun text => exclude (.inl (host.text q (.inr text))),
        fun value => exclude (.inr (context q value)),
        fun value => exclude (.inr (needle q value)),fun value => exclude (.inr (table q value)),?_⟩
      intro ret
      have endStack : (u.regs.rsp - 64#64).toNat + 64 = u.regs.rsp.toNat := by
        rw [BitVec.toNat_sub_of_le low]
        change u.regs.rsp.toNat - 64 + 64 = _
        omega
      exact Nat.not_le.mpr (lt_of_lt_of_eq stack.2 endStack) ret.1
    returnCanonical := by rw [show NodeFind.X86_64.continuation u = (sitePC base (resumeSite .node)) from call.link]; exact back
    returnExecutable := host.returnExecutable
    returnSeparate := host.returnSeparate }

end Discv5.OnHandshake.X86_64
