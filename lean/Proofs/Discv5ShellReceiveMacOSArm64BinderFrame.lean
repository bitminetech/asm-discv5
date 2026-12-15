import Proofs.Discv5ShellReceiveMacOSArm64FirstUse

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)
open Discv5.Bucket.ARM64 (savePair)

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

namespace Binding

variable {base slide binder : Address} {i : Image (BitVec 32)} {s t u : State} {m : Memory}

open Discv5.Zero.ARM64 (Within)
open Discv5.Bucket.ARM64 (write64_outside read64_write64_disjoint write64_bytes)

def boundState (slide binder api : Address) (i : Image (BitVec 32)) (s : State) : State :=
  binderReturn slide api i (beforeBinder slide binder i s)

def Outside (slide : Address) (i : Image (BitVec 32)) (s : State) (z : Address) :=
  ¬Within (i.pointerSlot+slide) 8 z ∧ ¬Within (s.sp-16+8) 8 z ∧ ¬Within (s.sp-16) 8 z

variable {api z : Address}

theorem bound_memory :
    let v := beforeCommon i slide (helperState slide i s)
    let prep := v.writeReg64 (.gpr 17) (commonCookie v)
    (boundState slide binder api i s).mem =
      ((s.mem.write64 (s.sp-16) (prep.readReg64 (.gpr 16))).write64
        (s.sp-16+8) (prep.readReg64 (.gpr 17))).write64 (i.pointerSlot+slide) api := rfl

theorem bound_outside (h : Outside slide i s z) :
    (boundState slide binder api i s).mem.cells z = s.mem.cells z := by
  rw [bound_memory,write64_outside _ _ _ _ h.1,write64_outside _ _ _ _ h.2.1,
    write64_outside _ _ _ _ h.2.2]

theorem bound_read (h : ∀ j < 8, Outside slide i s (z+BitVec.ofNat 64 j)) :
    (boundState slide binder api i s).mem.read64 z = s.mem.read64 z := by
  rw [bound_memory,read64_write64_disjoint _ _ _ _ (fun j hj => (h j hj).1),
    read64_write64_disjoint _ _ _ _ (fun j hj => (h j hj).2.1),
    read64_write64_disjoint _ _ _ _ (fun j hj => (h j hj).2.2)]

theorem bound_registers :
    let t := boundState slide binder api i s
    t.pc = api ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      t.tpidrEl0 = s.tpidrEl0 ∧ t.pstate = s.pstate ∧
      ∀ r : BitVec 5, r ≠ 16 → r ≠ 17 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  refine ⟨rfl, rfl, BitVec.sub_add_cancel s.sp 16#64, rfl, rfl, rfl, ?_⟩
  intro r a b
  simp [boundState,binderReturn,beforeBinder,binderState,binderParcel,savePair,beforeCommon,
    helperState,State.writeReg64,State.setPC,State.setMem,State.readReg64,RegFile.read,
    RegFile.write]
  change r ≠ 16#5 at a
  change r ≠ 17#5 at b
  rw [if_neg a,if_neg b,if_neg a,if_neg a]

end Binding

end Discv5.ShellReceive.MacOS.ARM64
