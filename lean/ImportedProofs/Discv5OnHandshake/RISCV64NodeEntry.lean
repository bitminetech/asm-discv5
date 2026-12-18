import ImportedProofs.Discv5OnHandshake.PutAreas
import ImportedProofs.Discv5OnHandshake.RISCV64NodeArgs

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open OnMessagePacket (callSP local_slice retained_outside retained_frame Retained Intact)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (fixedRegs ramView view_word)
open LogDistance.RISCV64 (Machine link)
open Bucket.RISCV64 (Placement view savedGpr)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : Machine} {p : Placement}

open RequestEnd (nodes_valid context_valid)

theorem node_entry {code : Word → Prop} {u : Machine}
    (v : l.Valid d) (call : AtChild base l q .node u)
    (arg : NodeArgs l u) (data : Searchable l i (ramView p u))
    (host : NodeFind.RISCV64.RequestEndHost code p u (childPC base (targetChild .node)))
    (text : ∀ a, code a → ¬l.stack.Contains a)
    (saved : ∀ k < 13, ∃ value, savedGpr u k = some value) :
    NodeFind.RISCV64.Entry p u (childPC base (targetChild .node)) := by
  have ptr : NodeFind.RISCV64.stackPointer u = callSP l := by rw [NodeFind.RISCV64.stackPointer,call.sp]; rfl
  obtain ⟨low,sub⟩ := local_slice (depth := 112) v (by decide) ptr
  have aligned : (NodeFind.RISCV64.stackPointer u).toNat % 16 = 0 := by rw [ptr]; exact call.aligned
  have area := put_areas v
  have idArea : SendMessage.Within ⟨NodeFind.RISCV64.needle u,32⟩ l.scratch := by
    rw [arg.needle]
    exact area.id
  have needle (a : Word) (h : (NodeFind.RISCV64.needleLoan u).Contains a) :
      l.scratch.Contains a ∨ l.stateArea.Contains a := .inl (idArea.2 a h)
  have work : NodeFind.RISCV64.scratch u = l.scratch.base := by rw [NodeFind.RISCV64.scratch,arg.first]; rfl
  have context (a : Word) (h : (NodeFind.RISCV64.contextLoan u).Contains a) :
      l.scratch.Contains a ∨ l.stateArea.Contains a := by
    rw [NodeFind.RISCV64.contextLoan,arg.context] at h
    exact .inl (area.context.2 a h)
  have table (a : Word) (h : (NodeFind.RISCV64.tableLoan p u).Contains a) :
      l.scratch.Contains a ∨ l.stateArea.Contains a := by
    rw [NodeFind.RISCV64.tableLoan,arg.table data] at h
    exact .inr ((node_area v).2 a h)
  have apart (a : Word) (h : (NodeFind.RISCV64.stack u).Contains a) :
      ¬(code a ∨ l.scratch.Contains a ∨ l.stateArea.Contains a) := by
    have st := sub.2 a h
    rintro (c|sc|state)
    · exact text a c st
    · exact v.stackScratch _ ⟨st,sc⟩
    · exact v.stackState _ ⟨st,state⟩
  exact {
    pc := call.pc
    alignment := host.alignment
    callerValid := host.callerValid
    calleeValid := host.calleeValid
    calleeBelow := host.calleeBelow
    callerLoaded := host.callerLoaded
    calleeLoaded := host.calleeLoaded
    codeApart := host.codeApart
    stackReg := by rw [NodeFind.RISCV64.stackPointer,call.sp]; rfl
    stackAligned := aligned
    stackLower := low
    stackApart := by
      intro q stack
      have exclude := apart q stack
      refine ⟨fun text => exclude (.inl (host.text q text)),?_⟩
      rintro (ctx|tab|id)
      · exact exclude (.inr (context q ctx))
      · exact exclude (.inr (table q tab))
      · exact exclude (.inr (needle q id))
    contextReg := by rw [NodeFind.RISCV64.scratch,arg.first]; rfl
    rightReg := by rw [NodeFind.RISCV64.needle,arg.second]; rfl
    contextValid := by rw [work]; exact context_valid v
    tableValid := by rw [arg.root data]; exact (nodes_valid v).1
    needleValid := idArea.1
    contextAligned := by
      rw [arg.context]
      exact (SendMessage.offset_aligned (off := 8) (n := 8)
        v.scratch (by have := v.room; omega) (by decide) (by decide)).2
    linkReg := by rw [link,call.link]; rfl
    linkAligned := host.linkAligned
    linkExecutable := host.linkExecutable
    linkApart := ⟨host.outside,fun z small hit => apart _ hit (.inl (host.resume z small))⟩
    saved := saved
    platform := host.platform }

end Discv5.OnHandshake.RISCV64
