import Proofs.Discv5ShellReceiveMacOSArm64StackRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

open Discv5.Bucket.ARM64 (savePair)

variable {slot : Nat}

theorem field_stack (x : WritePoint c s slot)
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
    StackRun c s t 2 := by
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
  refine ⟨_,rfl,first.append second,?_⟩
  intro a frame o mem
  simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact DataApart.quiet
  · have sp : mid.sp = c.sp := active.stack
    have safe : Apart a (mid.sp+off) width.bytes := by rw [sp]; exact frame.subspan _ _ fits
    exact DataApart.store safe

theorem pair_stack (x : WritePoint c s slot)
    (off : Nat) (l r : Reg) (fit : off+16 ≤ 272) (room : slot < Linked.words.length)
    (enc : decode (Linked.words[slot]'room) =
      some (.stp .W64 l r (.Offset .sp (BitVec.ofNat 64 off)))) :
    let t := (savePair s (atOffset s.sp off) l r).advancePC
    StackRun c s t 1 := by
  have first := x.grant off 8 (by omega)
  have second : s.mem.canWrite (atOffset s.sp off + 8) 8 = true := by
    unfold atOffset
    rw [BitVec.add_assoc]
    have value := x.grant (off+8) 8 (by omega)
    unfold atOffset at value
    rw [BitVec.ofNat_add] at value; exact value
  have step := x.active.step x.pc _ room enc
  have effect : (linkedProgram c.base).evalInst (.stp .W64 l r (.Offset .sp (BitVec.ofNat 64 off))) s =
      (savePair s (atOffset s.sp off) l r).advancePC :=
    storePair c.base s _ l r x.active.aligned first second
  rw [effect] at step
  refine ⟨_,rfl,step,?_⟩
  intro addr frame o mem
  rw [List.mem_singleton.mp mem]
  have safe : Apart addr (atOffset s.sp off) 16 := by rw [x.active.stack];exact frame.subspan _ _ fit
  exact DataApart.store safe

end Timer

end Discv5.ShellReceive.MacOS.ARM64
