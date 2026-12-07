import Proofs.Discv5ShellSockaddrX86_64Paths

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem rejected {profile : Profile} {g : Grants} {s : Cpu} (entry : Entry profile g s)
    (notSix : family s ≠ 6#64) (wrong : family s = 4#64 → tag s ≠ 4#64) :
    ResultPath profile s (rejectTrace profile s) (clearedMemory s) 0 := by
  obtain ⟨ready, initial⟩ := prepare entry
  have firstA : At profile 30 (cmp .rsi 4) := by cases profile <;> decide +kernel
  have firstB : At profile 34 (branch (BitVec.ofNat 64 (v6Check profile-36))) := by cases profile <;> decide +kernel
  have firstBound : v6Check profile < profile.image.length := by cases profile <;> decide
  have firstForward : 36 ≤ v6Check profile := by cases profile <;> decide
  obtain ⟨afterFirst, a⟩ := cmp_branch entry ready .rsi 4 firstForward firstA firstB firstBound
  have xorAt : At profile (failure profile) zeroRax := by cases profile <;> decide +kernel
  have retAt : At profile (failure profile+2) ⟨.ret, 1⟩ := by cases profile <;> decide +kernel
  have failBound : failure profile < profile.image.length := by cases profile <;> decide
  by_cases family4 : family s = 4#64
  · have choose1 : (cleared s).regs.get .rsi = 4 := family4
    simp only [if_pos choose1] at afterFirst a
    have checkA : At profile 36 (cmp .r8 4) := by cases profile <;> decide +kernel
    have checkB : At profile 40 (branch (BitVec.ofNat 64 (failure profile-42))) := by cases profile <;> decide +kernel
    have failForward : 42 ≤ failure profile := by cases profile <;> decide
    have mismatch : afterFirst.state.regs.get .r8 ≠ 4 := wrong family4
    obtain ⟨failed, b⟩ := cmp_branch entry afterFirst .r8 4 failForward checkA checkB failBound
    simp only [if_neg mismatch] at failed b
    obtain ⟨ret, z⟩ := xor_rax entry failed xorAt
    have stop := return_step entry ret retAt rfl
    have path := (initial.append (a.append (b.append (z.append stop)))).finish rfl
    have normalized : Completed profile s.rip (continuation s) s (rejectTrace profile s)
        { ret.state with regs := ret.state.regs.set .rsp (s.regs.rsp + 8#64), rip := continuation s } := by
      simpa only [rejectTrace, if_pos family4, List.append_assoc, List.cons_append, List.nil_append] using path
    refine ⟨⟨_, normalized, ret.frame, rfl, rfl, ⟨entry.running,rfl,rfl,?_⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩
    prove_callee_frame
  · have choose1 : (cleared s).regs.get .rsi ≠ 4 := family4
    simp only [if_neg choose1] at afterFirst a
    have checkA : At profile (v6Check profile) (cmp .rsi 6) := by cases profile <;> decide +kernel
    have checkB : At profile (v6Check profile+4)
        (branch (BitVec.ofNat 64 (failure profile-(v6Check profile+6)))) := by cases profile <;> decide +kernel
    have failForward : v6Check profile+6 ≤ failure profile := by cases profile <;> decide
    have mismatch : afterFirst.state.regs.get .rsi ≠ 6 := notSix
    obtain ⟨failed, b⟩ := cmp_branch entry afterFirst .rsi 6 failForward checkA checkB failBound
    simp only [if_neg mismatch] at failed b
    obtain ⟨ret, z⟩ := xor_rax entry failed xorAt
    have stop := return_step entry ret retAt rfl
    have path := (initial.append (a.append (b.append (z.append stop)))).finish rfl
    have normalized : Completed profile s.rip (continuation s) s (rejectTrace profile s)
        { ret.state with regs := ret.state.regs.set .rsp (s.regs.rsp + 8#64), rip := continuation s } := by
      simpa only [rejectTrace, if_neg family4, List.append_assoc, List.cons_append, List.nil_append] using path
    refine ⟨⟨_, normalized, ret.frame, rfl, rfl, ⟨entry.running,rfl,rfl,?_⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩
    prove_callee_frame

end Discv5.ShellSockaddr.X86_64
