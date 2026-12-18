import Proofs.Discv5DeriveKeysRISCV64Metadata
import Proofs.Discv5DeriveKeysStream

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64

def publishCode : List Instruction :=
  [⟨.load .double 5 2 832, 4⟩, ⟨.store .double 5 21 0, 4⟩,
   ⟨.load .double 5 2 840, 4⟩, ⟨.store .double 5 21 8, 4⟩,
   ⟨.load .double 5 2 848, 4⟩, ⟨.store .double 5 21 16, 4⟩,
   ⟨.load .double 5 2 856, 4⟩, ⟨.store .double 5 21 24, 4⟩,
   ⟨.addi 10 0 0, 2⟩]

def publishSites (layout : LinkLayout) := ((sites layout).drop 87).take 9

theorem publish_checked (layout : LinkLayout) :
    (publishSites layout).map projectSite = publishCode.map some := by
  cases layout <;> decide +kernel

def afterPublish (s : CPU) := publishCode.foldl (fun state op => op.step state) s

structure Published (s t : CPU) : Prop where
  pc : t.pc = s.pc + 34#64
  stack : t.reg 2 = s.reg 2
  memory : t.mem = publish s.mem (work s) (s.reg 21)
  code : t.reg 10 = 0

set_option maxHeartbeats 3000000 in
theorem publish_effect (s : CPU) (away : OutputAway (work s) (s.reg 21)) :
    Published s (afterPublish s) := by
  have copy := transfer_eq s.mem away
  simp (config := {decide := true}) [work, CPU.reg] at copy
  constructor <;> simp (config := {decide := true})
    [afterPublish, publishCode, Instruction.step, CPU.advance, CPU.put, CPU.reg, CPU.write,
      Width.store, Width.load, ← copy, transfer, work, BitVec.add_assoc]

end Discv5.DeriveKeys.RISCV64
