import ImportedProofs.Secp256k1Sign.RecordStatusRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (fetchGranules)

set_option maxRecDepth 42000
set_option maxHeartbeats 2600000

def publishArgs : List (Nat × StepOp) :=
  [(0xea,ordinary ⟨.store .double 12 9 184,2⟩),
   (0xec,ordinary ⟨.addi 10 9 192,4⟩),
   (0xf0,ordinary ⟨.addi 11 2 1920,4⟩)]

theorem publish_decode (l : LinkLayout) :
    (slice l 74 3).map projectAt = publishArgs.map expectedAt := by
  cases l <;> rfl

variable {l : LinkLayout} {s : CPU}

private theorem basic_step (i : Instruction) (s : CPU) : (ordinary i).step s = i.step s := rfl

theorem publish_call (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0xea)
    (write : (Access.write (s.reg 9 + 184) .double).permitted s.mem = true) :
    let t := execute publishArgs s
    LogicalLocalPath l (linkedAddress l) s (slice l 74 3) t ∧
      t.pc = linkedAddress l + BitVec.ofNat 64 (callSite l .publish).offset ∧
      t.mem = s.mem.write64 (s.reg 9 + 184) (s.reg 12) ∧ t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧
      t.reg 10 = s.reg 9 + 192 ∧ t.reg 11 = s.reg 2 + 1920 ∧ t.reg 12 = s.reg 12 := by
  have ready : Follows (linkedAddress l) publishArgs s := by
    refine ⟨pc,.inr ⟨[.write (s.reg 9 + 184) .double],rfl,?_⟩,?_,.inl rfl,?_,.inl rfl,trivial⟩
    · simpa using write
    · change s.pc + 2 = _
      rw [pc,BitVec.add_assoc];rfl
    · change s.pc + 2 + 4 = _
      simp [pc,BitVec.add_assoc]
  refine ⟨follow_slice code (publish_decode l) ready,?_,rfl,?_⟩
  · change s.pc + 2 + 4 + 4 = _
    simp [pc,BitVec.add_assoc,callSite,MsgFinish.RISCV64.scalarSite]
  simp (config := {decide := true}) [execute,publishArgs,basic_step,Instruction.step,
    CPU.advance,CPU.put,CPU.reg,CPU.write]

theorem publish_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (slice l 74 3) =
      (fetchGranules s.pc 2 ++ [Access.write (s.reg 9 + 184) .double]) ++
        ((fetchGranules (s.pc + 2) 4 ++ []) ++ ((fetchGranules (s.pc + 2 + 4) 4 ++ []) ++ [])) := by
  cases l <;> rfl

end Discv5.RecordBuild.RISCV64
