import ImportedProofs.Secp256k1Sign.DatagramReset
import ImportedProofs.Secp256k1Sign.DatagramHandoffRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

attribute [local irreducible] applyArgs Arm64.Memory.read64 Arm64.Memory.write64

def routed (s : CPU) :=
  let t := applyArgs resetArgs s
  if flag s = 0 then t else applyArgs testChallenge t

theorem route_effect (s : CPU) (base : Word) (pc : s.pc = base+132) :
    let t := routed s
    let p := s.reg 26
    t.pc = base + BitVec.ofNat 64 (site (fromFlag (s.mem.read64 (p+168))).edge) ∧
    t.mem = reset s.mem p ∧ t.reg 2 = s.reg 2 ∧ t.reg 26 = p ∧ t.reg 10 = p := by
  obtain ⟨ip,mem,sp,ctx,arg,val⟩ := message_effect s base pc
  have empty : emptyMessage s = reset s.mem (s.reg 26) := by
    simp only [emptyMessage,reset,writePrefix,BitVec.add_assoc]
    rfl
  have tag : flag s = s.mem.read64 (s.reg 26+168) := by rw [flag,empty,reset_flag]
  rw [empty] at mem
  dsimp only [routed,fromFlag]
  rw [← tag]
  by_cases zero : flag s = 0
  · rw [if_pos zero] at ip
    rw [if_pos zero,if_pos zero]
    exact ⟨ip,mem,sp,ctx,arg⟩
  · rw [if_neg zero] at ip
    rw [if_neg zero,if_neg zero]
    obtain ⟨ip',mem',sp',ctx',arg'⟩ := challenge_effect _ base ip
    rw [val] at ip'
    refine ⟨?_,mem'.trans mem,sp'.trans sp,ctx'.trans ctx,arg'.trans arg⟩
    split <;> rename_i h
    · rw [if_pos h] at ip'; exact ip'
    · rw [if_neg h] at ip'; exact ip'

end Discv5.OnDatagram.RISCV64
