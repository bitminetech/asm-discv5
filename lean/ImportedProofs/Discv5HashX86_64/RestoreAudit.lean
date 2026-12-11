import ImportedProofs.Discv5HashX86_64.Audit

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event dataAccesses)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState release_step releaseFrame pop_step
  popInstruction restoreSlot return_run)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem link_owned {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) :
    AllowedEvent (scope s n base sha keccak)
      (base + 98#64, ⟨.ret, 1⟩, [⟨false, s.regs.get .rsp, 8⟩]) := by
  apply owned_event (fun _ within => site_grant (off := 98) (width := 1) regions (by decide) within)
  · rintro p ⟨a, member, _, j, within, eq⟩
    obtain rfl := List.mem_singleton.mp member
    rw [eq]
    exact .inl (.inr (.inl (caller_region_contains_offset _ regions.stackAbove _ within)))
  · rintro p ⟨a, member, direction, _⟩
    obtain rfl := List.mem_singleton.mp member
    contradiction

def restoreEvents (base frame callerSP : Val) : List Event :=
    [(base + 81#64, (⟨.bin .add .q (.reg .rsp) (.imm 344), 7⟩ : Instr), []),
     (base + 88#64, popInstruction (.r15, 2), [⟨false, frame + 344#64, 8⟩]),
     (base + 90#64, popInstruction (.r14, 2), [⟨false, frame + 352#64, 8⟩]),
     (base + 92#64, popInstruction (.r13, 2), [⟨false, frame + 360#64, 8⟩]),
     (base + 94#64, popInstruction (.r12, 2), [⟨false, frame + 368#64, 8⟩]),
     (base + 96#64, popInstruction (.rbp, 1), [⟨false, frame + 376#64, 8⟩]),
     (base + 97#64, popInstruction (.rbx, 1), [⟨false, frame + 384#64, 8⟩]),
     (base + 98#64, ⟨.ret, 1⟩, [⟨false, callerSP, 8⟩])]

theorem audited_restore {base sha keccak : Val} {original : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak original n) (s : Cpu) (shaWord keccakWord : UInt32)
    (atRestore : s.rip = base + 81#64) (live : s.ms = none) (forward : s.flags.df = false)
    (stack : s.regs.get .rsp = localBase original)
    (loaded : imageLoaded base s.mem shaWord keccakWord)
    (canonicalReturn : canonical (s.mem.readSize .q (s.regs.get .rsp + 344#64 + 48#64)) = true) :
    let events := restoreEvents base (localBase original) (original.regs.get .rsp)
    LocalPath base s events (restoredState s 344#64 7) ∧
      (∀ event ∈ events, AllowedEvent (scope original n base sha keccak) event) := by
  let release : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 344), 7⟩
  let s1 := step release s
  have e1 : s1 = releaseFrame s 344#64 7 := release_step s 344#64 7 live
  have pc1 : s1.rip = base + 88#64 := by simp [e1, releaseFrame, atRestore, BitVec.add_assoc]
  have live1 : s1.ms = none := by simp [e1, releaseFrame, live]
  have loaded1 : imageLoaded base s1.mem shaWord keccakWord := by simpa only [e1, releaseFrame] using loaded
  let p1 : GPR × Nat := (.r15, 2)
  let s2 := step (popInstruction p1) s1
  have e2 : s2 = restoreSlot s1 p1 := pop_step s1 p1 live1
  have pc2 : s2.rip = base + 90#64 := by simp [e2, restoreSlot, p1, pc1, BitVec.add_assoc]
  have loaded2 : imageLoaded base s2.mem shaWord keccakWord := by simpa only [e2, restoreSlot] using loaded1
  have live2 : s2.ms = none := by simp [e2, restoreSlot, live1]
  let p2 : GPR × Nat := (.r14, 2)
  let s3 := step (popInstruction p2) s2
  have e3 : s3 = restoreSlot s2 p2 := pop_step s2 p2 live2
  have pc3 : s3.rip = base + 92#64 := by simp [e3, restoreSlot, p2, pc2, BitVec.add_assoc]
  have loaded3 : imageLoaded base s3.mem shaWord keccakWord := by simpa only [e3, restoreSlot] using loaded2
  have live3 : s3.ms = none := by simp [e3, restoreSlot, live2]
  let p3 : GPR × Nat := (.r13, 2)
  let s4 := step (popInstruction p3) s3
  have e4 : s4 = restoreSlot s3 p3 := pop_step s3 p3 live3
  have pc4 : s4.rip = base + 94#64 := by simp [e4, restoreSlot, p3, pc3, BitVec.add_assoc]
  have loaded4 : imageLoaded base s4.mem shaWord keccakWord := by simpa only [e4, restoreSlot] using loaded3
  have live4 : s4.ms = none := by simp [e4, restoreSlot, live3]
  let p4 : GPR × Nat := (.r12, 2)
  let s5 := step (popInstruction p4) s4
  have e5 : s5 = restoreSlot s4 p4 := pop_step s4 p4 live4
  have pc5 : s5.rip = base + 96#64 := by simp [e5, restoreSlot, p4, pc4, BitVec.add_assoc]
  have loaded5 : imageLoaded base s5.mem shaWord keccakWord := by simpa only [e5, restoreSlot] using loaded4
  have live5 : s5.ms = none := by simp [e5, restoreSlot, live4]
  let p5 : GPR × Nat := (.rbp, 1)
  let s6 := step (popInstruction p5) s5
  have e6 : s6 = restoreSlot s5 p5 := pop_step s5 p5 live5
  have pc6 : s6.rip = base + 97#64 := by simp [e6, restoreSlot, p5, pc5, BitVec.add_assoc]
  have loaded6 : imageLoaded base s6.mem shaWord keccakWord := by simpa only [e6, restoreSlot] using loaded5
  have live6 : s6.ms = none := by simp [e6, restoreSlot, live5]
  let p6 : GPR × Nat := (.rbx, 1)
  let s7 := step (popInstruction p6) s6
  have e7 : s7 = restoreSlot s6 p6 := pop_step s6 p6 live6
  have pc7 : s7.rip = base + 98#64 := by simp [e7, restoreSlot, p6, pc6, BitVec.add_assoc]
  have loaded7 : imageLoaded base s7.mem shaWord keccakWord := by simpa only [e7, restoreSlot] using loaded6
  let out := step ⟨.ret, 1⟩ s7
  have live7 : s7.ms = none := by simp [e7, restoreSlot, live6]
  have df1 : s1.flags.df = false := by simp [e1, releaseFrame, Flags.add, Flags.fromResult, forward]
  have sp1 : s1.regs.get .rsp = localBase original + 344#64 := by
    rw [e1]
    change s.regs.get .rsp + 344#64 = _
    rw [stack]
  have df2 : s2.flags.df = false := by simp [e2, restoreSlot, df1]
  have sp2 : s2.regs.get .rsp = localBase original + 352#64 := by
    rw [e2]
    change s1.regs.get .rsp + 8#64 = _
    rw [sp1, BitVec.add_assoc]
    rfl
  have df3 : s3.flags.df = false := by simp [e3, restoreSlot, df2]
  have sp3 : s3.regs.get .rsp = localBase original + 360#64 := by
    rw [e3]
    change s2.regs.get .rsp + 8#64 = _
    rw [sp2, BitVec.add_assoc]
    rfl
  have df4 : s4.flags.df = false := by simp [e4, restoreSlot, df3]
  have sp4 : s4.regs.get .rsp = localBase original + 368#64 := by
    rw [e4]
    change s3.regs.get .rsp + 8#64 = _
    rw [sp3, BitVec.add_assoc]
    rfl
  have df5 : s5.flags.df = false := by simp [e5, restoreSlot, df4]
  have sp5 : s5.regs.get .rsp = localBase original + 376#64 := by
    rw [e5]
    change s4.regs.get .rsp + 8#64 = _
    rw [sp4, BitVec.add_assoc]
    rfl
  have df6 : s6.flags.df = false := by simp [e6, restoreSlot, df5]
  have sp6 : s6.regs.get .rsp = localBase original + 384#64 := by
    rw [e6]
    change s5.regs.get .rsp + 8#64 = _
    rw [sp5, BitVec.add_assoc]
    rfl
  have df7 : s7.flags.df = false := by simp [e7, restoreSlot, df6]
  have sp7 : s7.regs.get .rsp = localBase original + 392#64 := by
    rw [e7]
    change s6.regs.get .rsp + 8#64 = _
    rw [sp6, BitVec.add_assoc]
    rfl
  have lastStack : s7.regs.get .rsp = original.regs.get .rsp := by
    rw [sp7, localBase, BitVec.sub_add_cancel]
  have fetch0 : fetch base s = some release :=
    (fetched_at (offset := 81) (by decide) (by decide) atRestore loaded).trans (restore81 shaWord keccakWord)
  have obs0 : accesses release s = some [] := by
    rfl
  have fetch1 : fetch base s1 = some (popInstruction p1) :=
    (fetched_at (offset := 88) (by decide) (by decide) pc1 loaded1).trans (restore88 shaWord keccakWord)
  have obs1 : accesses (popInstruction p1) s1 = some [⟨false, localBase original + 344#64, 8⟩] := by
    exact congrArg (fun a => some [({write := false,address := a,bytes := 8} : DataAccess)]) sp1
  have fetch2 : fetch base s2 = some (popInstruction p2) :=
    (fetched_at (offset := 90) (by decide) (by decide) pc2 loaded2).trans (restore90 shaWord keccakWord)
  have obs2 : accesses (popInstruction p2) s2 = some [⟨false, localBase original + 352#64, 8⟩] := by
    exact congrArg (fun a => some [({write := false,address := a,bytes := 8} : DataAccess)]) sp2
  have fetch3 : fetch base s3 = some (popInstruction p3) :=
    (fetched_at (offset := 92) (by decide) (by decide) pc3 loaded3).trans (restore92 shaWord keccakWord)
  have obs3 : accesses (popInstruction p3) s3 = some [⟨false, localBase original + 360#64, 8⟩] := by
    exact congrArg (fun a => some [({write := false,address := a,bytes := 8} : DataAccess)]) sp3
  have fetch4 : fetch base s4 = some (popInstruction p4) :=
    (fetched_at (offset := 94) (by decide) (by decide) pc4 loaded4).trans (restore94 shaWord keccakWord)
  have obs4 : accesses (popInstruction p4) s4 = some [⟨false, localBase original + 368#64, 8⟩] := by
    exact congrArg (fun a => some [({write := false,address := a,bytes := 8} : DataAccess)]) sp4
  have fetch5 : fetch base s5 = some (popInstruction p5) :=
    (fetched_at (offset := 96) (by decide) (by decide) pc5 loaded5).trans (restore96 shaWord keccakWord)
  have obs5 : accesses (popInstruction p5) s5 = some [⟨false, localBase original + 376#64, 8⟩] := by
    exact congrArg (fun a => some [({write := false,address := a,bytes := 8} : DataAccess)]) sp5
  have fetch6 : fetch base s6 = some (popInstruction p6) :=
    (fetched_at (offset := 97) (by decide) (by decide) pc6 loaded6).trans (restore97 shaWord keccakWord)
  have obs6 : accesses (popInstruction p6) s6 = some [⟨false, localBase original + 384#64, 8⟩] := by
    exact congrArg (fun a => some [({write := false,address := a,bytes := 8} : DataAccess)]) sp6
  have fetch7 : fetch base s7 = some (⟨.ret, 1⟩ : Instr) :=
    (fetched_at (offset := 98) (by decide) (by decide) pc7 loaded7).trans (restore98 shaWord keccakWord)
  have obs7 : accesses (⟨.ret, 1⟩ : Instr) s7 = some [⟨false, original.regs.get .rsp, 8⟩] := by
    exact congrArg (fun a => some [({write := false,address := a,bytes := 8} : DataAccess)]) lastStack
  have path :=
    LocalPath.step live forward (.scalar ⟨.bin .add .q (.reg .rsp) (.imm 344), rfl⟩) fetch0 obs0 (
     LocalPath.step live1 df1 (.scalar ⟨.pop .r15, rfl⟩) fetch1 obs1 (
      LocalPath.step live2 df2 (.scalar ⟨.pop .r14, rfl⟩) fetch2 obs2 (
       LocalPath.step live3 df3 (.scalar ⟨.pop .r13, rfl⟩) fetch3 obs3 (
        LocalPath.step live4 df4 (.scalar ⟨.pop .r12, rfl⟩) fetch4 obs4 (
         LocalPath.step live5 df5 (.scalar ⟨.pop .rbp, rfl⟩) fetch5 obs5 (
          LocalPath.step live6 df6 (.scalar ⟨.pop .rbx, rfl⟩) fetch6 obs6 (
           LocalPath.step live7 df7 (.scalar ⟨.ret, rfl⟩) fetch7 obs7 (
            LocalPath.done out))))))))
  have pathExplicit : LocalPath base s
    [(s.rip, release, []),
     (s1.rip, popInstruction p1, [⟨false, localBase original + 344#64, 8⟩]),
     (s2.rip, popInstruction p2, [⟨false, localBase original + 352#64, 8⟩]),
     (s3.rip, popInstruction p3, [⟨false, localBase original + 360#64, 8⟩]),
     (s4.rip, popInstruction p4, [⟨false, localBase original + 368#64, 8⟩]),
     (s5.rip, popInstruction p5, [⟨false, localBase original + 376#64, 8⟩]),
     (s6.rip, popInstruction p6, [⟨false, localBase original + 384#64, 8⟩]),
     (s7.rip, ⟨.ret, 1⟩, [⟨false, original.regs.get .rsp, 8⟩])] out := path
  have final : out = restoredState s 344#64 7 := by
    have trace := fetched_restore base s shaWord keccakWord atRestore live loaded canonicalReturn
    have exactRun := trace.run_eq
    exact exactRun
  refine ⟨?_, ?_⟩
  · rw [← final]
    simpa only [restoreEvents, release, p1, p2, p3, p4, p5, p6, atRestore, pc1, pc2, pc3, pc4, pc5, pc6, pc7] using pathExplicit
  · intro event member
    simp only [restoreEvents, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact quiet_owned (off := 81) (i := release) regions (by decide)
    · exact stack_read_owned (off := 88) (i := popInstruction p1) (stackOff := 344) regions (by decide) (by decide)
    · exact stack_read_owned (off := 90) (i := popInstruction p2) (stackOff := 352) regions (by decide) (by decide)
    · exact stack_read_owned (off := 92) (i := popInstruction p3) (stackOff := 360) regions (by decide) (by decide)
    · exact stack_read_owned (off := 94) (i := popInstruction p4) (stackOff := 368) regions (by decide) (by decide)
    · exact stack_read_owned (off := 96) (i := popInstruction p5) (stackOff := 376) regions (by decide) (by decide)
    · exact stack_read_owned (off := 97) (i := popInstruction p6) (stackOff := 384) regions (by decide) (by decide)
    · exact link_owned regions

end Discv5.Hash.X86_64
