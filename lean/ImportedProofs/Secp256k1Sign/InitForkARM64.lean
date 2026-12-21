import ImportedProofs.Secp256k1Sign.InitKeyAfterARM64
import ImportedProofs.Secp256k1Sign.InitBranchARM64

namespace Discv5.Init.ARM64

open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

structure Closing (f : Frame) (s : State) (rc : Address) : Prop where
  pc : s.pc = f.base + 328
  stack : s.sp = f.sp
  live : s.status = .Running
  status : s.readReg64 .x0 = rc

variable {f : Frame} {s : State} {c : Config} {d : Fn}

theorem key_valid (h : After f .publicKey s) (result : KeyCall.Outcome c f s)
    (ok : c.scalar = some d) :
    let t := runDecoded keyTest s
    At f t 80 ∧ t.mem = s.mem ∧ Encoded t.mem (f.stage + 32) d := by
  rw [KeyCall.Outcome,ok] at result
  obtain ⟨rc,key⟩ := result
  rw [key_check s f.base h.pc,rc,if_pos (show (0 : Address) = 0#64 from rfl)]
  exact ⟨⟨⟨h.live,h.stack,h.config,h.stage,h.output⟩,rfl⟩,rfl,key⟩

theorem key_invalid (h : After f .publicKey s) (result : KeyCall.Outcome c f s)
    (bad : c.scalar = none) :
    let t := runDecoded keyTest s
    Closing f t 2 ∧ t.mem = s.mem := by
  rw [KeyCall.Outcome,bad] at result
  change s.readReg64 .x0 = 4 at result
  rw [key_check s f.base h.pc,result,if_neg (by decide)]
  exact ⟨⟨rfl,h.stack,h.live,rfl⟩,rfl⟩

theorem build_check (h : After f .build s) :
    let t := runDecoded status s
    t.mem = s.mem ∧
    (s.readReg64 .x0 = 0 → At f t 296) ∧
    (s.readReg64 .x0 ≠ 0 → Closing f t (s.readReg64 .x0)) := by
  rw [status_check s f.base h.pc]
  refine ⟨rfl,fun good => ?_,fun bad => ?_⟩
  · rw [if_pos (show s.readReg64 .x0 = 0#64 from good)]
    exact ⟨⟨h.live,h.stack,h.config,h.stage,h.output⟩,rfl⟩
  · rw [if_neg (show s.readReg64 .x0 ≠ 0#64 from bad)]
    exact ⟨rfl,h.stack,h.live,rfl⟩

theorem successful (h : After f .clear s) :
    let t := runDecoded ok s
    Closing f t 0 ∧ t.mem = s.mem := by
  rw [success]
  refine ⟨⟨?_,h.stack,h.live,rfl⟩,rfl⟩
  · change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl

end Discv5.Init.ARM64
