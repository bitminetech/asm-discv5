import ImportedProofs.Secp256k1Sign.InitCapPathRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.RISCV64 (ordinary StepOp Follows AccessReady projectAt expectedAt execute)
open Discv5.Reseed.RISCV64 (step_preserves_permission)

set_option maxRecDepth 54000
set_option maxHeartbeats 6000000

variable {l : LinkLayout} {base : Addr} {s : CPU}

def flagSteps : List (Nat × StepOp) := [176,180,184,188,190].zip flagOps

theorem flag_follow (start : s.pc = base + 176)
    (load : (Access.read (s.reg 9 + 144) .double).permitted s.mem = true)
    (store : (Access.write (s.reg 7 + 32) .double).permitted s.mem = true) :
    Follows base flagSteps s := by
  change Follows base
    [(176,ordinary ⟨.load .double 5 9 144,4⟩),(180,.core (.sltu 5 0 5)),
     (184,ordinary ⟨.store .double 5 7 32,4⟩),(188,ordinary ⟨.add 10 0 18,2⟩),
     (190,ordinary ⟨.addi 11 9 40,4⟩)] s
  refine ⟨start,read_ready _ _ load,?_,Or.inl rfl,?_,store_ready _ _ ?_,?_,Or.inl rfl,?_,Or.inl rfl,trivial⟩
  · change s.pc + 4 = base + 180
    simp [start,BitVec.add_assoc]
  · change s.pc + 4 + 4 = base + 184
    simp [start,BitVec.add_assoc]
  · simpa (config := {decide := true}) [ordinary,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg] using store
  · change s.pc + 4 + 4 + 4 = base + 188
    simp [start,BitVec.add_assoc]
  · change s.pc + 4 + 4 + 4 + 2 = base + 190
    simp [start,BitVec.add_assoc]

theorem slice_inside (l : LinkLayout) (k n : Nat) :
    ∀ site ∈ ((sites l).drop k).take n, site ∈ sites l :=
  fun _ inside => List.mem_of_mem_drop (List.mem_of_mem_take inside)

theorem flag_path (installed : Installed l base s) (start : s.pc = base + 176)
    (load : (Access.read (s.reg 9 + 144) .double).permitted s.mem = true)
    (store : (Access.write (s.reg 7 + 32) .double).permitted s.mem = true) :
    LogicalLocalPath l base s (((sites l).drop 59).take 5) (runOps s flagOps) :=
  follow_path installed (slice_inside l 59 5) (by cases l <;> rfl) (flag_follow start load store)

theorem cleared_ops (l : LinkLayout) :
    (((sites l).drop 95).take 2).map projectAt = ([296,300].zip clearNative).map expectedAt := by
  cases l <;> rfl

theorem cleared_end (s : CPU) :
    execute ([296,300].zip clearNative) s = evalArgs clearArgs s := by
  exact clear_projected s

theorem clear_path (installed : Installed l base s) (start : s.pc = base + 296)
    (a b : Bool) :
    LogicalLocalPath l base s (block l a b (.args .clear)) (evalArgs clearArgs s) := by
  have ready : Follows base ([296,300].zip clearNative) s := by
    refine ⟨start,Or.inl rfl,?_,Or.inl rfl,trivial⟩
    change s.pc + 4 = base + 300
    simp [start,BitVec.add_assoc]
  rw [← cleared_end]
  exact follow_path installed (slice_inside l 95 2) (cleared_ops l) ready

end Discv5.Init.RISCV64
