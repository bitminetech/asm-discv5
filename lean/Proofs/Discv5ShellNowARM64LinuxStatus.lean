import Proofs.Discv5ShellNowARM64LinuxPrepare

namespace Discv5.ShellNow.ARM64.Linux

open Arm64 Discv5.Baseline

set_option maxHeartbeats 1000000

def savedStatus (c : Completion) (s : State) : State :=
  ((clocked c s).writeReg64 (.gpr 9) c.reply.status).advancePC

def zeroedResult (c : Completion) (s : State) : State :=
  ((savedStatus c s).writeReg64 .x0 0).advancePC

def chosen (c : Completion) (s : State) (index : Nat) : State :=
  (zeroedResult c s).setPC (sitePC s.pc index)

theorem status_trace (c : Completion) {s : State} (entry : Entry s) :
    let index := if c.reply.status = 0#64 then 8 else 15
    Prefix s.pc (continuation s) c (clocked c s) [quiet s 5, quiet s 6, quiet s 7]
      (chosen c s index) := by
  have frame : Frame (buffer s) s.mem (clocked c s).mem := memory_frame c _ _
  have at4 : (ready s).pc = sitePC s.pc 4 := by
    change ((((s.pc + 4#64) + 4#64) + 4#64) + 4#64) = _
    simp [sitePC, BitVec.add_assoc]
  have at5 : (clocked c s).pc = sitePC s.pc 5 := by
    change (ready s).pc + 4#64 = _
    rw [at4, site_advance]
  have at6 : (savedStatus c s).pc = sitePC s.pc 6 := by
    change (clocked c s).pc + 4#64 = _
    rw [at5, site_advance]
  have at7 : (zeroedResult c s).pc = sitePC s.pc 7 := by
    change (savedStatus c s).pc + 4#64 = _
    rw [at6, site_advance]
  have save := retire c entry ⟨5, by decide⟩ at5 entry.running frame
    (show (program s.pc c).evalInst instructions[5]! (clocked c s) = savedStatus c s from by
      exact Discv5.Action.ARM64.move_gpr s.pc (clocked c s) (.gpr 9) .x0)
  have reset := retire c entry ⟨6, by decide⟩ at6 entry.running frame
    (show (program s.pc c).evalInst instructions[6]! (savedStatus c s) = zeroedResult c s from rfl)
  have branch : (program s.pc c).evalInst instructions[7]! (zeroedResult c s) =
      chosen c s (if c.reply.status = 0#64 then 8 else 15) := by
    let state := zeroedResult c s
    change (if (c.reply.status == 0#64) != true then state.setPC (state.pc + 32#64)
      else state.setPC (state.pc + 4#64)) = _
    rw [show state.pc = sitePC s.pc 7 from at7]
    by_cases ok : c.reply.status = 0#64
    · rw [show (c.reply.status == 0#64) = true from beq_iff_eq.mpr ok, if_pos ok]
      change state.setPC (sitePC s.pc 7 + 4#64) = _
      rw [site_advance]
      rfl
    · have failed : (c.reply.status == 0#64) = false := beq_eq_false_iff_ne.mpr ok
      rw [failed, if_neg ok]
      change state.setPC (sitePC s.pc 7 + 32#64) = state.setPC (sitePC s.pc 15)
      unfold sitePC
      rw [BitVec.add_assoc]
      rfl
  have select := retire c entry ⟨7, by decide⟩ at7 entry.running frame branch
  change Prefix s.pc (continuation s) c (clocked c s) [⟨(clocked c s).pc, none, none⟩] (savedStatus c s) at save
  change Prefix s.pc (continuation s) c (savedStatus c s) [⟨(savedStatus c s).pc, none, none⟩] (zeroedResult c s) at reset
  change Prefix s.pc (continuation s) c (zeroedResult c s) [⟨(zeroedResult c s).pc, none, none⟩] _ at select
  rw [at5] at save
  rw [at6] at reset
  rw [at7] at select
  exact save.append (reset.append select)

theorem error_nonzero (errno : Nat) (positive : 0 < errno) (bounded : errno ≤ 4095) :
    (Discv5.ShellNow.Reply.error errno positive bounded).status ≠ 0#64 := by
  intro equal
  change -BitVec.ofNat 64 errno = 0#64 at equal
  have word := congrArg Neg.neg equal
  have zero : BitVec.ofNat 64 errno = 0#64 := by simpa only [BitVec.neg_neg, BitVec.neg_zero] using word
  have count := congrArg BitVec.toNat zero
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : errno < 2^64)] at count
  change errno = 0 at count
  omega

end Discv5.ShellNow.ARM64.Linux
