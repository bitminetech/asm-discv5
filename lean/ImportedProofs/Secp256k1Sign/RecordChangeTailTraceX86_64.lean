import ImportedProofs.Secp256k1Sign.RecordChangeSignTraceX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeFailureX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {s q t v : Cpu} {sk : Vector UInt8 32}



open Crypto.Poly1305.X86_64 (move move_effect)
def rollbackState (q : Cpu) : Block → Cpu
  | .call .restore => execute restoreArgs q
  | _ => q

def checked (q : Cpu) := step (jumpStatus true) (step checkStatus q)

def emitState (q v : Cpu) : Block → Cpu
  | .emit => checked q
  | .call .emit => step (move .rdi .r15) (checked q)
  | _ => v

theorem Recovery.Failed.positions
    (bad : Recovery.Failed s q x req sk)
    (b : Block) (present : b ∈ rollbackBlocks) :
    Positioned (addresses s) (rollbackState q b) b := by
  simp [rollbackBlocks] at present
  rcases present with rfl | rfl
  · exact ⟨bad.ip,bad.stack,bad.running,trivial⟩
  · obtain ⟨pc,live,stack,_⟩ := restore_args q bad.running
    refine ⟨?_,stack.trans bad.stack,live,trivial⟩
    change (execute restoreArgs q).rip = _
    rw [pc,bad.ip,BitVec.add_assoc];rfl

theorem decrement_position
    (pc : q.rip = s.rip + 113)
    (top : q.regs.rsp = s.regs.rsp - 56)
    (root : q.regs.rbp = rootPtr s)
    (bad : q.regs.rax ≠ 0)
    (active : q.ms = none) (target : canonical (s.rip + 128) = true) :
    Positioned (addresses s) (checked q) .decrement := by
  obtain ⟨ip,ok,regs,_⟩ := status_effect q true s.rip active pc target
  rw [if_neg bad] at ip
  exact ⟨ip,(congrArg Regs.rsp regs).trans top,ok,(congrArg Regs.rbp regs).trans root⟩

theorem publish_positions
    (pc : q.rip = s.rip + 113)
    (top : q.regs.rsp = s.regs.rsp - 56)
    (ok : q.regs.rax = 0)
    (active : q.ms = none) (target : canonical (s.rip + 128) = true)
    (back : v.rip = s.rip + 126)
    (stack : v.regs.rsp = s.regs.rsp - 56)
    (live : v.ms = none)
    (b : Block) (present : b ∈ publishBlocks) :
    Positioned (addresses s) (emitState q v b) b := by
  have first : Positioned (addresses s) (checked q) .emit := by
    obtain ⟨ip,running,regs,_⟩ := status_effect q true s.rip active pc target
    rw [if_pos ok] at ip
    exact ⟨ip,(congrArg Regs.rsp regs).trans top,running,trivial⟩
  have call : Positioned (addresses s) (step (move .rdi .r15) (checked q)) (.call .emit) := by
    rw [move_effect _ .rdi .r15 first.access]
    refine ⟨?_,first.stack,first.access,trivial⟩
    change (checked q).rip + 3 = _
    rw [first.pc,BitVec.add_assoc];rfl
  simp [publishBlocks] at present
  rcases present with rfl | rfl | rfl
  · exact first
  · exact call
  · exact ⟨back,stack,live,trivial⟩

theorem exit_position
    (pc : v.rip = s.rip + 152) (stack : v.regs.rsp = s.regs.rsp - 56)
    (live : v.ms = none) :
    Positioned (addresses s) v .exit :=
  ⟨pc,stack,live,trivial⟩

end Discv5.RecordChange.X86_64
