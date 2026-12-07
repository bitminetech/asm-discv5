import Proofs.Discv5SendPacketX86_64Prepare

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less)

set_option maxRecDepth 6500
set_option maxHeartbeats 850000

def tested (s v : Cpu) : Cpu :=
  {v with
    flags := Flags.logic .q v.regs.rax (v.oracle.bits v.oracle.cursor) v.flags
    oracle := {v.oracle with cursor := v.oracle.cursor + 1}
    rip := sitePC s.rip 16}

def epiloguePC (base : Address) : Address := sitePC base 27

def rejectState (s v : Cpu) : Cpu := (tested s v).setRip (epiloguePC s.rip)
def acceptedState (s v : Cpu) : Cpu := (tested s v).setRip (sitePC s.rip 17)

theorem site_canonical {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (i : Site) :
    canonical (sitePC s.rip i) = true := by
  have fits := (by decide +kernel : ∀ i : Site, offsets[i]! < 110) i
  have inside := offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) fits
  exact (entry.codeGrant (callerCode s) (by simp [imageRegions]) _ inside).2

theorem test_output {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (pc : v.rip = actionResume s.rip) :
    Replay s.rip (continuation s) v [plain s 15] (tested s v) := by
  apply run_site entry frame 15 live pc
  · change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ v = _
    rw [step_test_reg_reg .q .rax .rax live, pc]
    simp only [tested, Cpu.getReg, Regs.get, Bool.false_eq_true, if_false, Value.trunc_q, BitVec.and_self]
    rw [show actionResume s.rip + 3#64 = sitePC s.rip 16 from adjacent _ 15 16 3 rfl]
  · change (⟨v.rip, 3, none, none⟩ : Access) = _
    rw [pc]
    rfl

theorem branch_result {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (taken : Bool)
    (check : (v.regs.rax == 0#64) = taken) :
    Replay s.rip (continuation s) (tested s v) [plain s 16]
      (if taken then rejectState s v else acceptedState s v) := by
  have next : sitePC s.rip 16 + 2#64 + 40#64 = epiloguePC s.rip := by
    unfold sitePC epiloguePC
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have condition : Cc.e.eval (tested s v).flags = taken := by
    change Value.isZero .q v.regs.rax = taken
    simpa only [Value.isZero, Value.trunc_q] using check
  apply run_site (u := tested s v) entry frame 16 live rfl
  · change step ⟨.jcc .e 40, 2⟩ (tested s v) = _
    have canon : canonical ((tested s v).rip + 2#64 + 40#64) = true := by
      change canonical (sitePC s.rip 16 + 2#64 + 40#64) = true
      rw [next]
      exact site_canonical entry 27
    rw [step_jcc (s := tested s v) (len := 2) .e 40 live (fun _ => canon), condition]
    cases taken
    · change (tested s v).setRip (sitePC s.rip 16 + 2#64) = _
      rw [adjacent _ 16 17 2 rfl]
      rfl
    · change (tested s v).setRip (sitePC s.rip 16 + 2#64 + 40#64) = _
      rw [next]
      rfl
  · rfl

theorem reject_branch {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (pc : v.rip = actionResume s.rip)
    (zero : v.regs.rax = 0#64) :
    Replay s.rip (continuation s) v [plain s 15, plain s 16] (rejectState s v) :=
  (test_output entry frame live pc).append (branch_result entry frame live true (by rw [zero]; rfl))

end Discv5.SendPacket.X86_64
