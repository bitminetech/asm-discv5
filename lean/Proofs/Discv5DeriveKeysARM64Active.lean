import Proofs.Discv5DeriveKeysARM64Reject

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {s t u : State} {layout : LinkLayout}

structure Active (s t : State) : Prop where
  stack : t.sp = frameSP s
  challenge : t.readReg64 .x21 = (buffers s).challenge
  ids : t.readReg64 .x22 = (buffers s).ids
  destination : t.readReg64 .x23 = (buffers s).keys
  spills : Saved s t.mem
  outside : ∀ a, ¬ (Discv5.DeriveKeys.ARM64.stack s).Contains a →
    t.mem.cells a = s.mem.cells a
  live : t.status = .Running
  progress : Forward s.mem t.mem

theorem Active.work_eq (h : Active s t) : Discv5.DeriveKeys.ARM64.work t = workspace s := by
  simp only [Discv5.DeriveKeys.ARM64.work, workspace, h.stack]

theorem Active.reads (h : Active s t) (ok : Layout s) :
    Reads t.mem (buffers s) (inputs s) :=
  ((buffers s).reads s.mem).keep ok.buffersValid (fun a away _ => h.outside a away)

theorem Admitted.accept (h : Admitted layout s) {events}
    (run : AtReturn layout s t events) (ok : ecdhStatus (inputs s) = 0) :
    Active s (statusRoute t) ∧
    (statusRoute t).pc = s.pc + BitVec.ofNat 64 Setup.salt.offset ∧
    (statusRoute t).mem = t.mem := by
  have e := h.resume run
  have yes := e.accepted.mpr ok
  have progress : Forward s.mem t.mem := h.opened.progress run
  refine ⟨⟨e.stack, ?_, ?_, ?_, e.spills, e.outside, e.live, progress⟩, ?_, rfl⟩
  · exact e.challenge
  · exact e.ids
  · exact e.destination
  · change (if t.readReg64 .x0 = 0 then t.pc + 12#64 else t.pc + 244#64) = _
    rw [if_pos yes, e.pc, BitVec.add_assoc]
    rfl

end Discv5.DeriveKeys.ARM64
