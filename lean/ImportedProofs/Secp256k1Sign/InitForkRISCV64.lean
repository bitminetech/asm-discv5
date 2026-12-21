import ImportedProofs.Secp256k1Sign.InitKeyAfterRISCV64
import ImportedProofs.Secp256k1Sign.InitBranchRISCV64

namespace Discv5.Init.RISCV64

open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.RISCV64

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

structure Closing (f : Frame) (s : CPU) (rc : Address) : Prop where
  pc : s.pc = f.base + 310
  stack : s.reg 2 = f.sp
  status : s.reg 10#5 = rc

variable {f : Frame} {s : CPU} {c : Config} {d : Fn}

theorem key_valid (h : After f .publicKey s) (result : KeyCall.Outcome c f s)
    (ok : c.scalar = some d) :
    let t := evalArgs keyTest s
    At f t 72 ∧ t.mem = s.mem ∧ Encoded t.mem (f.stage + 32) d := by
  rw [KeyCall.Outcome,ok] at result
  obtain ⟨rc,key⟩ := result
  change s.reg 10#5 = 0#64 at rc
  unfold evalArgs
  rw [key_check s f.base h.pc,if_pos rc]
  refine ⟨⟨⟨?_,?_,?_,?_⟩,rfl⟩,rfl,key⟩
  all_goals simp (config := {decide := true}) [CPU.reg,CPU.put]
  · exact h.stack
  · exact h.config
  · exact h.stage
  · exact h.output

theorem key_invalid (h : After f .publicKey s) (result : KeyCall.Outcome c f s)
    (bad : c.scalar = none) :
    let t := evalArgs keyTest s
    Closing f t 2 ∧ t.mem = s.mem := by
  rw [KeyCall.Outcome,bad] at result
  change s.reg 10#5 = 4 at result
  unfold evalArgs
  rw [key_check s f.base h.pc,if_neg (show s.reg 10#5 ≠ 0#64 by rw [result];decide)]
  refine ⟨⟨rfl,?_,?_⟩,rfl⟩
  · simp (config := {decide := true}) [CPU.reg,CPU.put]; exact h.stack
  · simp (config := {decide := true}) [CPU.reg,CPU.put]

theorem build_check (h : After f .build s) :
    let t := status.step s
    t.mem = s.mem ∧
    (s.reg 10#5 = 0 → At f t 282) ∧
    (s.reg 10#5 ≠ 0 → Closing f t (s.reg 10#5)) := by
  rw [status_check s f.base h.pc]
  refine ⟨rfl,fun good => ?_,fun bad => ?_⟩
  · rw [if_pos (show s.reg 10#5 = 0#64 from good)]
    exact ⟨⟨h.stack,h.config,h.stage,h.output⟩,rfl⟩
  · rw [if_neg (show s.reg 10#5 ≠ 0#64 from bad)]
    exact ⟨rfl,h.stack,rfl⟩

theorem successful (h : After f .clear s) :
    let t := ok.step s
    Closing f t 0 ∧ t.mem = s.mem := by
  rw [success]
  refine ⟨⟨?_,?_,?_⟩,rfl⟩
  · change s.pc + 2 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  · simp (config := {decide := true}) [CPU.reg,CPU.put,CPU.advance]; exact h.stack
  · simp (config := {decide := true}) [CPU.reg,CPU.put,CPU.advance]

end Discv5.Init.RISCV64
