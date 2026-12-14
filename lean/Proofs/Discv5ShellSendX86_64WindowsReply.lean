import Proofs.Discv5ShellSendX86_64WindowsImport
import Proofs.Discv5ShellReceiveX86_64WindowsPoll

namespace Discv5.ShellSend.X86_64.Windows

open X86
open Discv5.ShellReceive.X86_64.Windows (cmp_failure failure_taken)

def testReply (v : Cpu) : Cpu :=
  {v with flags := Flags.sub .d (v.getReg .d .rax) (Value.trunc .d (-1)) v.flags
          rip := v.rip + 3}

def branchReply (v : Cpu) : Cpu :=
  (testReply v).setRip (v.rip + (if v.regs.rax.truncate 32 == -1 then 5 else 18))

theorem reply_replay {api g table socket act s v} (entry : ScopedEntry api g table socket act s)
    (phase : Phase) (stable : Frame api s v) (live : v.ms = none) (pc : v.rip = s.rip + 128) :
    ∃ trace, Replay api g table socket s.rip (continuation s) phase v trace [] phase (branchReply v) ∧
      trace.length = 2 ∧ trace = replyTestTrace s := by
  have execTest : step (siteInstr ⟨31, by decide⟩) v = testReply v := by
    exact cmp_failure v live
  have can : canonical (v.rip + 18#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact entry.siteCanonical (.wrapper ⟨36, by decide⟩)
  have execBranch : step (siteInstr ⟨32, by decide⟩) (testReply v) = branchReply v := by
    change step ⟨.jcc .ne 13, 2⟩ (testReply v) = _
    have testLive : (testReply v).ms = none := live
    rw [step_jcc _ _ testLive (fun _ => by
      change canonical (v.rip + 3#64 + 2#64 + 13#64) = true
      simpa only [BitVec.add_assoc] using can)]
    have testSign : Cc.ne.eval (testReply v).flags = !(v.regs.rax.truncate 32 == -1) :=
      congrArg (!·) (failure_taken v.regs.rax v.flags)
    rw [testSign]
    cases sign : (v.regs.rax.truncate 32 == -1) <;>
      simp only [branchReply, testReply, Cpu.setRip, sign] <;> simp [BitVec.add_assoc]
  have nextPC : (testReply v).rip = (Site.wrapper ⟨32, by decide⟩).address s.rip := by
    change v.rip + 3#64 = s.rip + 131#64
    rw [pc, BitVec.add_assoc]
    rfl
  have test := entry.userStep stable (.wrapper ⟨31, by decide⟩) pc live execTest phase
  have branch := entry.userStep (t := testReply v) stable (.wrapper ⟨32, by decide⟩) nextPC live execBranch phase
  refine ⟨_, .extend test (.extend branch (.empty _ _)), rfl, ?_⟩
  change [Observation.ordinary ⟨v.rip, 3, none, none⟩, Observation.ordinary ⟨(testReply v).rip, 2, none, none⟩] = _
  rw [pc, nextPC]
  rfl

theorem accepted_pc {s v : Cpu} (pc : v.rip = s.rip + 128) (count : Nat)
    (fit : count ≤ 1280) (status : v.regs.rax.truncate 32 = BitVec.ofNat 32 count) :
    (branchReply v).rip = s.rip + 146 := by
  have distinct : BitVec.ofNat 32 count ≠ -1 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    change (BitVec.ofNat 32 count).toNat = 4294967295 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    omega
  simp only [branchReply, Cpu.setRip, pc, status, beq_iff_eq, if_neg distinct, BitVec.add_assoc]
  rfl

theorem rejected_pc {s v : Cpu} (pc : v.rip = s.rip + 128)
    (status : v.regs.rax.truncate 32 = -1) :
    (branchReply v).rip = s.rip + 133 := by
  simp only [branchReply, Cpu.setRip, pc, status, beq_iff_eq, BitVec.add_assoc]
  rfl

end Discv5.ShellSend.X86_64.Windows
