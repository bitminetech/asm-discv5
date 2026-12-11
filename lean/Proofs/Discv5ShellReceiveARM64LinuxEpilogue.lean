import Proofs.Discv5ShellReceiveARM64LinuxEndpointCall

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (loadPair load_offset)

def returnStatus (t : State) : State := (t.writeReg64 .x0 0).advancePC
def restored23 (t : State) : State := (loadPair (returnStatus t) (t.sp + 48#64) (.gpr 23) (.gpr 24)).advancePC
def restored21 (t : State) : State := (loadPair (restored23 t) (t.sp + 32#64) (.gpr 21) (.gpr 22)).advancePC
def restored19 (t : State) : State := (loadPair (restored21 t) (t.sp + 16#64) (.gpr 19) (.gpr 20)).advancePC
def restoredLink (t : State) : State :=
  (loadPair ((restored19 t).writeReg64 .sp (t.sp + 224#64)) t.sp (.gpr 29) .lr).advancePC
def returnState (t : State) : State := (restoredLink t).setPC (continuation (restoredLink t))

private theorem load_last_pair (base : Address) (t : State)
    (aligned : t.spAligned = true) (left : t.mem.canRead t.sp 8 = true)
    (right : t.mem.canRead (t.sp + 8) 8 = true) :
    (userProgram base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 224)) t =
      (loadPair (t.writeReg64 .sp (t.sp + 224)) t.sp (.gpr 29) .lr).advancePC := by
  change (if !t.spAligned then _ else _) = _
  rw [aligned]
  change (if !(t.mem.canRead t.sp 8 && t.mem.canRead (t.sp + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem epilogue {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (position : t.pc = pcAt s.pc 81) :
    ∃ trace, Replay s t trace [] (returnState t) ∧ trace.length = 6 := by
  have rgrant (off : Nat) (fits : off + 8 ≤ 224) :
      t.mem.canRead (t.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [stack, local_start, BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16 from rfl, ← BitVec.ofNat_add]
    exact read_permission stable (e.reads (frame s) (by simp [readableRegions])) (off := 16 + off)
      (width := 8) (by change 16 + off + 8 ≤ 240; omega)
  have aligned : t.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [stack]
    exact local_aligned e
  have r0 : t.mem.canRead t.sp 8 = true := by
    have first := rgrant 0 (by decide)
    change t.mem.canRead (t.sp + 0#64) 8 = true at first
    rwa [BitVec.add_zero] at first
  have r8 : t.mem.canRead (t.sp + 8#64) 8 = true := rgrant 8 (by decide)
  have r16 : t.mem.canRead (t.sp + 16#64) 8 = true := rgrant 16 (by decide)
  have r24 : t.mem.canRead (t.sp + 16#64 + 8#64) 8 = true := by rw [BitVec.add_assoc]; exact rgrant 24 (by decide)
  have r32 : t.mem.canRead (t.sp + 32#64) 8 = true := rgrant 32 (by decide)
  have r40 : t.mem.canRead (t.sp + 32#64 + 8#64) 8 = true := by rw [BitVec.add_assoc]; exact rgrant 40 (by decide)
  have r48 : t.mem.canRead (t.sp + 48#64) 8 = true := rgrant 48 (by decide)
  have r56 : t.mem.canRead (t.sp + 48#64 + 8#64) 8 = true := by rw [BitVec.add_assoc]; exact rgrant 56 (by decide)
  have p82 : (returnStatus t).pc = pcAt s.pc 82 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have p83 : (restored23 t).pc = pcAt s.pc 83 := by
    change (returnStatus t).pc + 4#64 = _
    rw [p82]
    exact pc_step (by decide)
  have p84 : (restored21 t).pc = pcAt s.pc 84 := by
    change (restored23 t).pc + 4#64 = _
    rw [p83]
    exact pc_step (by decide)
  have p85 : (restored19 t).pc = pcAt s.pc 85 := by
    change (restored21 t).pc + 4#64 = _
    rw [p84]
    exact pc_step (by decide)
  have p86 : (restoredLink t).pc = pcAt s.pc 86 := by
    change (restored19 t).pc + 4#64 = _
    rw [p85]
    exact pc_step (by decide)
  have a := retire e stable (i := 81) position running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ .x0 0 0) t = returnStatus t from rfl)
  have b := retire e (u := returnStatus t) stable p82 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48))
      (returnStatus t) = restored23 t from load_offset s.pc (returnStatus t) 48#64 (.gpr 23) (.gpr 24) aligned r48 r56) (by
      change ReadLoan s t (t.sp + 48) 16
      rw [stack]
      exact local_read_loan e stable (off := 48) (by decide))
  have c := retire e (u := restored23 t) stable p83 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32))
      (restored23 t) = restored21 t from load_offset s.pc (restored23 t) 32#64 (.gpr 21) (.gpr 22) aligned r32 r40) (by
      change ReadLoan s t (t.sp + 32) 16
      rw [stack]
      exact local_read_loan e stable (off := 32) (by decide))
  have d := retire e (u := restored21 t) stable p84 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16))
      (restored21 t) = restored19 t from load_offset s.pc (restored21 t) 16#64 (.gpr 19) (.gpr 20) aligned r16 r24) (by
      change ReadLoan s t (t.sp + 16) 16
      rw [stack]
      exact local_read_loan e stable (off := 16) (by decide))
  have k := retire e (u := restored19 t) stable p85 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 224))
      (restored19 t) = restoredLink t from load_last_pair s.pc (restored19 t) aligned r0 r8) (by
      change ReadLoan s t t.sp 16
      rw [stack]
      simpa only [BitVec.add_zero] using local_read_loan e stable (off := 0) (width := 16) (by decide))
  have ret := retire e (u := restoredLink t) stable p86 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.ret .lr) (restoredLink t) = returnState t from rfl)
  exact ⟨_, ((((a.append b).append c).append d).append k).append ret, rfl⟩

end Discv5.ShellReceive.ARM64.Linux
