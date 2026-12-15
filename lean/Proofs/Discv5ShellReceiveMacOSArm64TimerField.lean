import Proofs.Discv5ShellReceiveMacOSArm64SetupRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

theorem Access.sized {m : Memory} (h : Access c m) (w : MemWidth) (p value : Address)
    (space : WritableSpan c.base p w.bytes) : Access c (m.writeSized w p value) := by
  refine ⟨?_,?_⟩
  · cases w with
    | B8 =>
      have free : WritableSite c.base p := by simpa using space 0 (by decide)
      exact h.loans.byte free _
    | H16 => exact (h.loans.byte (space 0 (by decide)) _).byte (space 1 (by decide)) _
    | W32 => exact (h.word _ space).loans
    | X64 => exact (h.store _ space).loans
  · unfold Memory.canWrite
    refine Eq.trans ?_ h.frame
    apply Discv5.Action.ARM64.write_permission
    intro byte; exact writeSized_perm _ _ _ _ byte

structure WritePoint (c : Context) (s : State) (slot : Nat) : Prop where
  active : Active c s
  pc : s.pc = sitePC c.base slot
  write : s.mem.canWrite c.sp 272 = true

variable {slot : Nat}

theorem WritePoint.grant (x : WritePoint c s slot) (off n : Nat) (fit : off+n ≤ 272) :
    s.mem.canWrite (atOffset s.sp off) n = true := by
  rw [x.active.stack]
  exact Access.part ⟨x.active.loans,x.write⟩ off n fit

theorem field (a : Area c) (x : WritePoint c s slot)
    (width : MemWidth) (offset : Nat) (value : Address) (reg : Width) (op : MoveWideOp)
    (imm : BitVec 16)
    (decodeValue :
      (if reg = .W32 then
        ((if op = .MOVN then ~~~(imm.zeroExtend 64) else imm.zeroExtend 64).truncate 32).zeroExtend 64
       else if op = .MOVN then ~~~(imm.zeroExtend 64) else imm.zeroExtend 64) = value)
    (plain : op = .MOVZ ∨ op = .MOVN)
    (fits : offset + width.bytes ≤ 272) (room : slot+1 < Linked.words.length)
    (move : decode (Linked.words[slot]'(by omega)) = some (.moveWide reg op (.gpr 9) imm 0))
    (store : decode (Linked.words[slot+1]'room) =
      some (.str width (.gpr 9) (.Offset .sp (BitVec.ofNat 64 offset)))) :
    let t := setTimerField s width (BitVec.ofNat 64 offset) value
    ∃ trace, trace.length = 2 ∧ Segment c.base c.stop s trace t ∧ WritePoint c t (slot+2) := by
  let off := BitVec.ofNat 64 offset
  let mid := (linkedProgram c.base).evalInst (.moveWide reg op (.gpr 9) imm 0) s
  have m : mid = (s.writeReg64 (.gpr 9) value).advancePC := by
    unfold mid
    rw [← decodeValue]
    rcases plain with rfl | rfl <;> cases reg <;>
      simp [Program.evalInst,execInstWithSvc,State.writeReg,BitVec.shiftLeft_zero]
  have active : Active c mid := by
    rw [m]; exact x.active.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ x.active.live
  have nextPC : mid.pc = sitePC c.base (slot+1) := by rw [m]; exact advance x.pc
  have first := x.active.step x.pc _ (by omega) move
  have second := active.step nextPC _ room store
  have effect : (linkedProgram c.base).evalInst (.str width (.gpr 9) (.Offset .sp off)) mid =
      setTimerField s width off value :=
    timerFieldEffect c.base s width off value reg op imm decodeValue plain x.active.aligned
      (x.grant offset _ fits)
  rw [effect] at second
  have space : WritableSpan c.base (s.sp + off) width.bytes := by
    rw [x.active.stack]; exact a.frame.subspan _ _ fits
  have before : Access c s.mem := ⟨x.active.loans,x.write⟩
  have result := before.sized width _ value space
  let v := setTimerField s width off value
  have step : Active c v :=
    x.active.replace rfl ⟨rfl,rfl,rfl⟩ x.active.live result.loans
  refine ⟨_,rfl,first.append second,step,?_,result.frame⟩
  change s.pc + 8 = _
  rw [x.pc,sitePC,sitePC,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
