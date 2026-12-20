import ImportedProofs.Secp256k1Sign.RecordChangeMountARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect)
attribute [local irreducible] runDecoded

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {source current : ReadByte} {before saved : StateBytes} {s t : State}

structure Dock (base : Address) (s t : State) : Prop where
  pc : t.pc = base - BitVec.ofNat 64 (distance .build)
  link : t.readReg64 .lr = base + 140
  arg : statePtr t = s.readReg64 .x20
  stack : t.sp = s.sp
  root : t.readReg64 .x20 = s.readReg64 .x20
  backup : t.readReg64 .x21 = s.readReg64 .x21
  scratch : t.readReg64 .x28 = s.readReg64 .x28

theorem dock (pc : s.pc = base + 120)
    (read : s.mem.canRead (s.readReg64 .x20 + 104) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + 104) 8 = true)
    (accepted : Accepted x req sk before saved source current (s.readReg64 .x20))
    (stable : Same (stateAt s.mem (s.readReg64 .x20)) (window current (s.readReg64 .x20))) :
    let t := toBuild (runDecoded (adjust (op true)) s)
    Dock base s t ∧ BuildStart x req sk before saved t.mem (statePtr t) := by
  obtain ⟨ip,back,arg,sp,_,data⟩ := start_build pc read write accepted stable
  refine ⟨⟨ip,back,arg,sp,?_,?_,?_⟩,data⟩
  all_goals
    obtain ⟨next,_,_,_,regs⟩ := adjust_effect true read write
    let q := runDecoded (adjust (op true)) s
    have iq : q.pc = base + 132 := by rw [next,pc,BitVec.add_assoc];rfl
    have move : runDecoded [mov .x0 .x20] q =
        (q.writeReg64 .x0 (q.readReg64 .x20)).advancePC := move_effect q 0 20
    have atSite : (runDecoded [mov .x0 .x20] q).pc = base + BitVec.ofNat 64 (site .build) := by
      rw [move]
      change q.pc + 4 = _
      rw [iq,BitVec.add_assoc];rfl
    rw [toBuild,call_effect .build base _ atSite,move]
  · exact regs 20 (by decide)
  · exact regs 21 (by decide)
  · exact regs 28 (by decide)

theorem Dock.public {s' t' : State} {other : Vector UInt8 32} (a : Dock base s t) (b : Dock base s' t')
    (root : s.readReg64 .x20 = s'.readReg64 .x20) (stack : s.sp = s'.sp)
    (release : RecordBuild.reference x sk = RecordBuild.reference x other) :
    Public t t' x sk other :=
  ⟨a.pc.trans b.pc.symm,a.arg.trans (root.trans b.arg.symm),
    a.stack.trans (stack.trans b.stack.symm),a.link.trans b.link.symm,release⟩

theorem Dock.returned {out : State} (a : Dock base s t) (h : RecordBuild.ARM64.Returned t out) :
    out.pc = base + 140 ∧ out.sp = s.sp ∧
    out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x28 = s.readReg64 .x28 := by
  refine ⟨h.pc.trans a.link,h.stack.trans a.stack,?_,?_,?_⟩
  · exact Eq.trans (show out.readReg64 .x20 = t.readReg64 .x20 from (h.registers 3)) a.root
  · exact Eq.trans (show out.readReg64 .x21 = t.readReg64 .x21 from (h.registers 4)) a.backup
  · exact Eq.trans (show out.readReg64 .x28 = t.readReg64 .x28 from (h.registers 11)) a.scratch

end Discv5.RecordChange.ARM64
