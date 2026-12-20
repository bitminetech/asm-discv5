import ImportedProofs.Secp256k1Sign.RecordChangeRecover
import ImportedProofs.Secp256k1Sign.RecordChangeBranchX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeBuildX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView read64_write64)
open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def toEmit (s : Cpu) := step (branch .emit) (step (move .rdi .r15) s)

theorem enter_emit (s : Cpu) (base : Val) (pc : s.rip = base + 118) (live : s.ms = none)
    (target : canonical (base - BitVec.ofNat 64 (distance .emit)) = true) :
    let t := toEmit s
    t.rip = base - BitVec.ofNat 64 (distance .emit) ∧
    t.mem.readSize .q t.regs.rsp = base + 126 ∧
    t.regs.rdi = s.regs.r15 ∧ t.regs.rsp = s.regs.rsp - 8 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (base + 126) := by
  have ip : (step (move .rdi .r15) s).rip = base + BitVec.ofNat 64 (site .emit) := by
    rw [move_effect _ _ _ live]
    change s.rip + 3 = _
    rw [pc,BitVec.add_assoc];rfl
  have ok : (step (move .rdi .r15) s).ms = none := by rw [move_effect _ _ _ live];exact live
  rw [toEmit,call_effect .emit base _ ok ip target,move_effect _ _ _ live]
  refine ⟨rfl,?_,rfl,rfl,live,rfl⟩
  change (s.mem.writeSize .q (s.regs.rsp - 8) (base + 126)).readSize .q (s.regs.rsp - 8) = _
  rw [read64_write64]

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {capacity used : Nat} {s : Cpu} {base : Val}

attribute [local irreducible] step toEmit

theorem successful_build (pc : s.rip = base + 113) (live : s.ms = none) (ok : s.regs.rax = 0)
    (target : canonical (base - BitVec.ofNat 64 (distance .emit)) = true)
    (failPC : canonical (base + 128) = true)
    (apart : ∀ i < 2096, 8 ≤ (s.regs.rbp + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (h : Resume before saved x req.writes sk capacity used
      (stateAt (byteView s.mem) s.regs.rbp) s.regs.rax) :
    let t := toEmit (step (jumpStatus true) (step checkStatus s))
    t.rip = base - BitVec.ofNat 64 (distance .emit) ∧
    t.mem.readSize .q t.regs.rsp = base + 126 ∧
    t.regs.rdi = s.regs.r15 ∧ t.regs.rsp = s.regs.rsp - 8 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (base + 126) ∧
    Resume before saved x req.writes sk capacity used (stateAt (byteView t.mem) s.regs.rbp) 0 := by
  let q := step (jumpStatus true) (step checkStatus s)
  obtain ⟨ip,active,regs,mem,_⟩ := status_effect s true base live pc failPC
  have nextPC : q.rip = base + 118 := by rw [if_pos ok] at ip; exact ip
  obtain ⟨dest,back,arg,sp,up,write⟩ := enter_emit q base nextPC active target
  rw [regs] at arg sp
  rw [regs,mem] at write
  rw [ok] at h
  refine ⟨dest,back,arg,sp,up,write,?_⟩
  rw [write]
  exact h.move (outside_push s.mem _ (base + 126) _ apart)

end Discv5.RecordChange.X86_64
