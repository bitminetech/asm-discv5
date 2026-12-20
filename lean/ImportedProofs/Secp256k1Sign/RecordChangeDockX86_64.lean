import ImportedProofs.Secp256k1Sign.RecordChangeMountX86_64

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

open Crypto.Poly1305.X86_64 (move move_effect)
attribute [local irreducible] step

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {source current : ReadByte} {before saved : StateBytes} {s t : Cpu}

structure Dock (base : Address) (s t : Cpu) : Prop where
  pc : t.rip = base - BitVec.ofNat 64 (distance .build)
  link : Discv5.IDVerify.X86_64.CallerABI.returnPC t = base + 113
  arg : statePtr t = s.regs.rbp
  stack : t.regs.rsp = s.regs.rsp - 8
  root : t.regs.rbp = s.regs.rbp
  backup : t.regs.r12 = s.regs.r12
  scratch : t.regs.r15 = s.regs.r15

theorem dock (pc : s.rip = base + 101) (live : s.ms = none)
    (target : canonical (base - BitVec.ofNat 64 (distance .build)) = true)
    (apart : ∀ i < 2096, 8 ≤ (s.regs.rbp + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (accepted : Accepted x req sk before saved source current s.regs.rbp)
    (stable : Same (stateAt (byteView s.mem) s.regs.rbp) (window current s.regs.rbp)) :
    let t := toBuild (step (adjust true) s)
    Dock base s t ∧ BuildStart x req sk before saved (byteView t.mem) (statePtr t) := by
  obtain ⟨ip,back,arg,sp,_,data⟩ := start_build pc live target apart accepted stable
  refine ⟨⟨ip,back,arg,sp,?_,?_,?_⟩,data⟩
  all_goals
    let q := step (adjust true) s
    have iq : q.rip = base + 105 := by
      unfold q;rw [adjust_effect true s live];change s.rip + 4 = _;rw [pc,BitVec.add_assoc];rfl
    have valid : q.ms = none := by unfold q;rw [adjust_effect true s live];exact live
    have atSite : (step (move .rdi .rbp) q).rip = base + BitVec.ofNat 64 (site .build) := by
      rw [move_effect _ _ _ valid]
      change q.rip + 3 = _
      rw [iq,BitVec.add_assoc];rfl
    have ok : (step (move .rdi .rbp) q).ms = none := by rw [move_effect _ _ _ valid];exact valid
    rw [toBuild,call_effect .build base _ ok atSite target,move_effect _ _ _ valid]
    simp only [q,adjust_effect true s live]
    rfl

theorem Dock.public {s' t' : Cpu} {other : Vector UInt8 32} (a : Dock base s t) (b : Dock base s' t')
    (root : s.regs.rbp = s'.regs.rbp) (stack : s.regs.rsp = s'.regs.rsp)
    (release : RecordBuild.reference x sk = RecordBuild.reference x other) :
    Public t t' x sk other :=
  ⟨a.pc.trans b.pc.symm,a.arg.trans (root.trans b.arg.symm),
    a.stack.trans ((congrArg (· - 8) stack).trans b.stack.symm),a.link.trans b.link.symm,release⟩

theorem Dock.returned {body out : Cpu} (a : Dock base s t) (h : Discv5.IDVerify.X86_64.CallerABI.Returned t body out) :
    out.rip = base + 113 ∧ out.regs.rsp = s.regs.rsp ∧
    out.regs.rbp = s.regs.rbp ∧ out.regs.r12 = s.regs.r12 ∧ out.regs.r15 = s.regs.r15 := by
  refine ⟨h.pc.trans a.link,?_,?_,?_,?_⟩
  · have sp : out.regs.rsp = t.regs.rsp + 8 := h.stack
    rw [sp,a.stack];bv_omega
  · exact Eq.trans (show out.regs.rbp = t.regs.rbp from (h.registers 1)) a.root
  · exact Eq.trans (show out.regs.r12 = t.regs.r12 from (h.registers 2)) a.backup
  · exact Eq.trans (show out.regs.r15 = t.regs.r15 from (h.registers 5)) a.scratch

end Discv5.RecordChange.X86_64
