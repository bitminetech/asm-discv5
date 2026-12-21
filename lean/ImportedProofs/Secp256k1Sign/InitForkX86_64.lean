import ImportedProofs.Secp256k1Sign.InitKeyAfterX86_64
import ImportedProofs.Secp256k1Sign.InitBranchX86_64

namespace Discv5.Init.X86_64

open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

structure Closing (f : Frame) (s : Cpu) (rc : Address) : Prop where
  pc : s.rip = f.base + 353
  stack : s.regs.get .rsp = f.sp
  live : s.ms = none
  status : s.regs.rax = rc

variable {f : Frame} {s : Cpu} {c : Config} {d : Fn}

theorem key_valid (h : After f .publicKey s) (result : KeyCall.Outcome c f s)
    (ok : c.scalar = some d) (target : canonical (f.base + 67) = true) :
    let t := execute keyTest s
    At f t 67 ∧ t.mem = s.mem ∧ Encoded (byteView t.mem) (f.stage + 32) d := by
  rw [KeyCall.Outcome,ok] at result
  obtain ⟨rc,key⟩ := result
  change s.regs.rax = 0 at rc
  obtain ⟨pc,live,regs,mem,df⟩ := key_check s f.base h.live h.pc (by rw [rc];decide) target
  rw [if_pos rc] at pc
  refine ⟨⟨⟨live,df.trans h.direction,?_,?_,?_,?_⟩,pc⟩,mem,?_⟩
  · rw [regs,h.stack]
  · rw [regs,h.config]
  · rw [regs,h.stage]
  · rw [regs,h.output]
  · rw [mem]; exact key

theorem key_invalid (h : After f .publicKey s) (result : KeyCall.Outcome c f s)
    (bad : c.scalar = none)
    (target : canonical (f.base + 67) = true) (leaveOk : canonical (f.base + 353) = true) :
    let t := execute rejection (execute keyTest s)
    Closing f t 2 ∧ t.mem = s.mem := by
  rw [KeyCall.Outcome,bad] at result
  change s.regs.rax = 4 at result
  obtain ⟨pc,live,regs,mem,_⟩ := key_check s f.base h.live h.pc (by rw [result];decide) target
  rw [result,if_neg (by decide)] at pc
  obtain ⟨ip,sp,m,r,status⟩ := reject _ f.base live pc leaveOk
  rw [regs] at sp
  exact ⟨⟨ip,sp.trans h.stack,r,status⟩,m.trans mem⟩

theorem build_check (h : After f .build s) (target : canonical (f.base + 353) = true) :
    let t := execute status s
    t.mem = s.mem ∧
    (s.regs.rax = 0 → At f t 322) ∧
    (s.regs.rax ≠ 0 → Closing f t (s.regs.rax)) := by
  obtain ⟨pc,live,regs,mem,df⟩ := status_check s f.base h.live h.pc target
  refine ⟨mem,fun good => ?_,fun bad => ?_⟩
  · rw [if_pos good] at pc
    refine ⟨⟨live,df.trans h.direction,?_,?_,?_,?_⟩,pc⟩
    · rw [regs,h.stack]
    · rw [regs,h.config]
    · rw [regs,h.stage]
    · rw [regs,h.output]
  · rw [if_neg bad] at pc
    exact ⟨pc,(congrArg Regs.rsp regs).trans h.stack,live,congrArg Regs.rax regs⟩

theorem successful (h : After f .clear s) :
    let t := execute ok s
    Closing f t 0 ∧ t.mem = s.mem := by
  obtain ⟨pc,sp,mem,live,rc⟩ := success s h.live
  rw [h.pc,BitVec.add_assoc] at pc
  exact ⟨⟨pc,sp.trans h.stack,live,rc⟩,mem⟩

end Discv5.Init.X86_64
