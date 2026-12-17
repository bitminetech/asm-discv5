import Equal.Discv5RequestMessageARM64
import Equal.Discv5SendMessageARM64
import ImportedProofs.Discv5Reply.ARM64Read
import ImportedProofs.Discv5RequestDispatch.Read

namespace Discv5.RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}

theorem fixed_message {xs} (en : RequestMessage.ARM64.Entry s) (run : RequestMessage.ARM64.completed s t xs) :
    fixedRegs t = fixedRegs s := by
  have kept := RequestMessage.ARM64.execution_of_completed ARM64.discv5_store_be.equal
    ARM64.discv5_rlp_uint.equal ARM64.discv5_msg_finish.equal ARM64.discv5_rlp_header.equal
    ARM64.discv5_copy.equal en run
  have vs := congrArg State.vregs kept.ambient
  have fs := congrArg State.fpsr kept.ambient
  have tp := congrArg State.tpidrEl0 kept.ambient
  exact Prod.ext vs (Prod.ext fs (Prod.ext tp kept.reserved))

theorem pair_eq (s : State) (q : Word) :
    s.mem.read16 q = pairAt s.mem q := by
  simp [Memory.read16,pairAt]

theorem read_table (addr : RequestMessage.ARM64.request s = q) :
    RequestMessage.ARM64.distances s = tableAt s.mem q := by
  unfold RequestMessage.ARM64.distances RequestMessage.ARM64.distanceCount tableAt
  rw [addr]
  apply congrArg₂ List.map _ rfl
  funext j
  exact pair_eq s _

theorem output {xs} (en : RequestMessage.ARM64.Entry s) (run : RequestMessage.ARM64.completed s t xs)
    (work : RequestMessage.ARM64.scratch s = l.scratch.base) (addr : RequestMessage.ARM64.request s = q)
    (src : Reply.Before s.mem l i)
    (ok : (readSlot s.mem l q).Valid) (v : l.Valid i) (off : l.messageOffset = 24)
    (frame : Reply.Stable l s.mem t.mem) :
    SendMessage.Inputs t.mem l ((readSlot s.mem l q).packet i) ∧
    t.mem.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes ∧
    t.mem.read64 (l.actions.base+8) = 24 := by
  obtain ⟨bytes,enc,read⟩ := ARM64.discv5_request_message.equal.reference s t xs en run
  unfold RequestMessage.ARM64.destination at read
  rw [work] at read
  apply Wire.ready _ ok v off src frame (bytes := bytes) _ read
  unfold RequestMessage.ARM64.resultBytes RequestMessage.ARM64.requestIdValue RequestMessage.ARM64.requestType RequestMessage.ARM64.sequence RequestMessage.ARM64.context at enc
  have ctx : s.mem.read64 (l.scratch.base+8#64) = l.state := src.state
  rw [read_table addr,work,addr,ctx] at enc
  exact enc

end Discv5.RequestDispatch.ARM64
