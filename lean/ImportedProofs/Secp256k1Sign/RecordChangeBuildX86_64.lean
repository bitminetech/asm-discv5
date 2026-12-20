import ImportedProofs.Secp256k1Sign.RecordChangeStart
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustX86_64
import ImportedProofs.Secp256k1Sign.RecordChangePairX86_64
import Proofs.HMACSHA256.X86FrameMemory

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView read64_write64)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64 (NestedBuild statePtr)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def toBuild (s : Cpu) := step (branch .build) (step (move .rdi .rbp) s)

theorem enter_build (s : Cpu) (base : Val) (pc : s.rip = base + 105) (live : s.ms = none)
    (target : canonical (base - BitVec.ofNat 64 (distance .build)) = true) :
    let t := toBuild s
    t.rip = base - BitVec.ofNat 64 (distance .build) ∧
    t.mem.readSize .q t.regs.rsp = base + 113 ∧
    t.regs.rdi = s.regs.rbp ∧ t.regs.rsp = s.regs.rsp - 8 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (base + 113) := by
  have ip : (step (move .rdi .rbp) s).rip = base + BitVec.ofNat 64 (site .build) := by
    rw [move_effect _ _ _ live]
    change s.rip + 3 = _
    rw [pc,BitVec.add_assoc];rfl
  have ok : (step (move .rdi .rbp) s).ms = none := by rw [move_effect _ _ _ live];exact live
  rw [toBuild,call_effect .build base _ ok ip target,move_effect _ _ _ live]
  refine ⟨rfl,?_,rfl,rfl,live,rfl⟩
  change (s.mem.writeSize .q (s.regs.rsp - 8) (base + 113)).readSize .q (s.regs.rsp - 8) = _
  rw [read64_write64]

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {source current : ReadByte} {s : Cpu} {base : Val}

theorem outside_push (m : Mem) (ptr val root : Val)
    (apart : ∀ i < 2096, 8 ≤ (root + BitVec.ofNat 64 i - ptr).toNat) :
    Same (stateAt (byteView (m.writeSize .q ptr val)) root) (stateAt (byteView m) root) :=
  fun i hi => store64_outside m ptr val _ (apart i hi)

attribute [local irreducible] step toBuild

theorem start_build (pc : s.rip = base + 101) (live : s.ms = none)
    (target : canonical (base - BitVec.ofNat 64 (distance .build)) = true)
    (apart : ∀ i < 2096, 8 ≤ (s.regs.rbp + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (accepted : Accepted x req sk before saved source current s.regs.rbp)
    (stable : Same (stateAt (byteView s.mem) s.regs.rbp) (window current s.regs.rbp)) :
    let t := toBuild (step (adjust true) s)
    t.rip = base - BitVec.ofNat 64 (distance .build) ∧
    t.mem.readSize .q t.regs.rsp = base + 113 ∧
    t.regs.rdi = s.regs.rbp ∧ t.regs.rsp = s.regs.rsp - 8 ∧ t.ms = none ∧
    BuildStart x req sk before saved (byteView t.mem) t.regs.rdi := by
  have nextPC : (step (adjust true) s).rip = base + 105 := by
    rw [adjust_effect true s live]
    change s.rip + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have ok : (step (adjust true) s).ms = none := by rw [adjust_effect true s live];exact live
  have regs : (step (adjust true) s).regs = s.regs := by rw [adjust_effect true s live];rfl
  obtain ⟨ip,back,arg,sp,active,mem⟩ := enter_build _ _ nextPC ok target
  rw [regs] at arg sp mem
  refine ⟨ip,back,arg,sp,active,?_⟩
  rw [mem,arg]
  apply accepted.start stable
  have inc := adjust_bytes true s live x.seq (accepted.sequence stable)
  exact (outside_push (step (adjust true) s).mem _ (base + 113) _ apart).trans inc

theorem build_journal {l} (c : NestedBuild l base (RecordBuild.Change.next x req.writes))
    (h : BuildStart x req c.key before saved (byteView c.cpu.mem) (statePtr c.cpu)) :
    Journal (req := req) c before saved := ⟨h.seq,h.backup,h.staged⟩

end Discv5.RecordChange.X86_64
