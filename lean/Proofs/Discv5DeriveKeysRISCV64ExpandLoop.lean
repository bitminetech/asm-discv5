import Proofs.Discv5DeriveKeysRISCV64ExpandFront

namespace Discv5.DeriveKeys.RISCV64.HashTrace

open Crypto.RISCV64 Crypto.Reference Crypto.HKDFSHA256
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

attribute [local simp] good_nil good_cons good_append fetch_only read_only write_only event_nil delta

attribute [local simp] expand_addr

variable {s t : CPU} {b : ExpandBuffers} {base : Addr} {input : ByteList} {events : List (List Access)}

variable {head : CPU} {keyData : ByteList}

theorem guard_sites (pc : head.pc = routineAddress base expand + 210#64) :
    Good base (runOpsEvents loopCode head) := by
  simp (config := {decide := true}) [loopCode, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, pc, BitVec.add_assoc]

theorem tag_sites (pc : s.pc = routineAddress base expand + 214#64) :
    Good base (runOpsEvents tagCode s) := by
  simp (config := {decide := true}) [tagCode, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Instruction.step, pc, BitVec.add_assoc]

theorem first_sites (pc : s.pc = routineAddress base expand + 230#64) :
    Good base (runOpsEvents firstHeaderCode s) := by
  simp (config := {decide := true}) [firstHeaderCode, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Instruction.step, pc, BitVec.add_assoc]

theorem inner_sites (inv : LoopInvariant base b s head keyData input 32 0)
    (obs : InnerObservations base b s head input 0 events) : Good base events := by
  have loop : (loopState head).pc = routineAddress base expand + 214#64 := by
    change head.pc + BitVec.ofNat 64
      (if (head.reg 21#5).toNat ≤ (head.reg 24#5).toNat then 248 else 4) = _
    rw [inv.pc, inv.lengthValue, inv.produced, if_neg (by decide), BitVec.add_assoc]; rfl
  have tag : (tagState (loopState head)).pc = routineAddress base expand + 230#64 := by
    change (loopState head).pc + BitVec.ofNat 64
      (if (loopState head).reg 22#5 = 1#64 then 16 else 38) = _
    rw [loop, if_pos (show (loopState head).reg 22#5 = 1#64 from inv.counter), BitVec.add_assoc]; rfl
  rw [obs.shape]
  simp only [if_true, good_append]
  refine ⟨⟨⟨⟨guard_sites inv.pc, tag_sites loop⟩, first_sites tag⟩, good_nil _⟩, ?_⟩
  simp [padEvents, padWordEvents, BitVec.add_assoc]; decide +kernel

theorem amount_sites (pc : t.pc = routineAddress base expand + 386#64) :
    Good base (runOpsEvents amountCode t) := by
  simp (config := {decide := true}) [amountCode, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Instruction.step, pc, BitVec.add_assoc]

theorem setup_sites (pc : t.pc = routineAddress base expand + 386#64)
    (length : t.reg 21#5 = 32#64) (produced : t.reg 24#5 = 0#64)
    {out : CPU} (args : OutputSetup base b s t out 32 0 events) : Good base events := by
  have amount : (amountState t).pc = routineAddress base expand + 398#64 := by
    change t.pc + BitVec.ofNat 64
      (if (t.reg 21#5 - t.reg 24#5).toNat < 32 then 14 else 12) = _
    rw [pc, length, produced, if_neg (by decide), BitVec.add_assoc]; rfl
  have cap : (capAmount (amountState t)).pc = routineAddress base expand + 400#64 :=
    (congrArg (· + 2#64) amount).trans (by rw [BitVec.add_assoc]; rfl)
  rw [args.shape]
  simp only [if_neg (show ¬ 32 - 32 * 0 < 32 by decide), good_append]
  refine ⟨⟨amount_sites pc, ?_⟩, ?_⟩
  · change Good base [[Access.fetch (amountState t).pc 2]]
    simp [amount, BitVec.add_assoc]; decide +kernel
  · change Good base [[Access.fetch (capAmount (amountState t)).pc 4],
      [Access.fetch ((capAmount (amountState t)).pc + 4#64) 4]]
    simp [cap, BitVec.add_assoc]; decide +kernel

theorem step_sites (pc : s.pc = routineAddress base expand + 450#64) :
    Good base (runOpsEvents stepCode s) := by
  simp (config := {decide := true}) [stepCode, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Instruction.step, pc, BitVec.add_assoc]

theorem block_sites (inv : LoopInvariant base b s head keyData input 32 0)
    (trace : BlockTrace base b s head keyData input 32 0 events) : Good base events := by
  rw [trace.shape, trace.outputTrace.shape]
  simp only [good_append]
  refine ⟨⟨inner_sites inv trace.inputTrace, finish_setup trace.formatted.pc,
    finish_good rfl trace.hmacTrace⟩, ⟨setup_sites trace.finished.pc ?_ ?_ trace.outputTrace.arguments,
    copy_out_good _ _ _ _⟩, step_sites trace.outputTrace.endPC⟩
  · exact (trace.finished.kept ⟨2, by decide⟩).trans inv.lengthValue
  · exact (trace.finished.kept ⟨5, by decide⟩).trans inv.produced

theorem last_sites (inv : LoopInvariant base b s head keyData input 32 1) :
    Good base (runOpsEvents loopCode head ++ runOpsEvents successCode (loopState head) ++
      epilogueEvents .hkdfExpand (routineAddress base expand + 460#64) (localStack s)) := by
  have loop : (loopState head).pc = routineAddress base expand + 458#64 := by
    change head.pc + BitVec.ofNat 64
      (if (head.reg 21#5).toNat ≤ (head.reg 24#5).toNat then 248 else 4) = _
    rw [inv.pc, inv.lengthValue, inv.produced, if_pos (by decide), BitVec.add_assoc]; rfl
  simp only [good_append]
  refine ⟨⟨guard_sites inv.pc, ?_⟩, ?_⟩
  · change Good base [[Access.fetch (loopState head).pc 2]]
    simp [loop, BitVec.add_assoc]; decide +kernel
  · simp [epilogueEvents, spillEvents, frameSlots, BitVec.add_assoc]; decide +kernel

end Discv5.DeriveKeys.RISCV64.HashTrace
