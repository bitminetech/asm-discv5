import ImportedProofs.Secp256k1Sign.DatagramReset
import ImportedProofs.Secp256k1Sign.DatagramHandoffX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Crypto.X86_64 (byteView byteView_write64 byteView_read64)

attribute [local irreducible] execute Mem.readSize Mem.writeSize Arm64.Memory.write64 Arm64.Memory.read64

def routed (s : Cpu) :=
  let t := execute (testFlag 0) (execute resetArgs s)
  if flag s = 0 then t else execute (testFlag 1) t

theorem route_effect (s : Cpu) (base : Word) (pc : s.rip = base+137) (ok : s.ms = none)
    (first : canonical (base+190) = true) (last : canonical (base+203) = true) :
    let t := routed s
    let p := s.regs.get .r15
    t.rip = base + BitVec.ofNat 64 (site (fromFlag ((byteView s.mem).read64 (p+168))).edge) ∧
    byteView t.mem = reset (byteView s.mem) p ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .r15 = p ∧ t.regs.get .rdi = p := by
  obtain ⟨start,live,memory,df,stack,root,src,tag⟩ := reset_effect s ok
  have empty : byteView (emptyMessage s) = reset (byteView s.mem) (s.regs.get .r15) := by
    simp only [emptyMessage,byteView_write64,reset,writePrefix,BitVec.add_assoc]
    rfl
  have value : flag s = (byteView s.mem).read64 (s.regs.get .r15+168) := by
    rw [flag,byteView_read64,empty,reset_flag]
  obtain ⟨ip,mem,status,regs,dir⟩ := flag_effect _ 0 live (by
    rw [start,pc,BitVec.add_assoc,BitVec.add_assoc]; exact first)
  rw [tag,start,pc,BitVec.add_assoc] at ip
  dsimp only [routed,fromFlag]
  rw [← value]
  by_cases zero : flag s = 0
  · rw [if_pos zero,BitVec.add_assoc] at ip
    rw [if_pos zero,if_pos zero,mem,memory,regs]
    exact ⟨ip,empty,status,dir.trans df,stack,root,src⟩
  · rw [if_neg zero,BitVec.add_assoc] at ip
    rw [if_neg zero,if_neg zero]
    obtain ⟨ip',mem',status',regs',dir'⟩ := flag_effect _ 1 status (by
      rw [ip,BitVec.add_assoc]; exact last)
    rw [regs,tag,ip] at ip'
    rw [mem',mem,memory,regs',regs]
    refine ⟨?_,empty,status',dir'.trans (dir.trans df),stack,root,src⟩
    split <;> rename_i h
    · rw [if_pos h,BitVec.add_assoc] at ip'; exact ip'
    · rw [if_neg h,BitVec.add_assoc] at ip'; exact ip'

end Discv5.OnDatagram.X86_64
