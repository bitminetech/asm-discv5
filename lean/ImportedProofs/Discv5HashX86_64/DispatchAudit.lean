import ImportedProofs.Discv5HashX86_64.Audit

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Discv5.Copy.X86_64 (copyBytes iterationExit)

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def dispatchEvents (base : Val) : List Event :=
  [(base + 58#64, move .rdi .rsp, []), (base + 61#64, move .rsi .rbx, []),
   (base + 64#64, testSelector, []), (base + 67#64, branchKeccak, [])]

theorem audited_dispatch {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) (cpu out : Cpu)
    (live : cpu.ms = none) (forward : cpu.flags.df = false)
    (atDispatch : cpu.rip = base + 58#64)
    (trace : DispatchTrace base cpu [move .rdi .rsp, move .rsi .rbx, testSelector, branchKeccak] out) :
    LocalPath base cpu (dispatchEvents base) out ∧
      (∀ e ∈ dispatchEvents base, AllowedEvent (scope s n base sha keccak) e) := by
  let s1 := step (move .rdi .rsp) cpu
  have e1 := move_step cpu live .rdi .rsp
  have pc1 : s1.rip = base + 61#64 := by simp [s1, e1, atDispatch, BitVec.add_assoc]
  have live1 : s1.ms = none := by simp [s1, e1, live]
  have df1 : s1.flags.df = false := by simp [s1, e1, forward]
  let s2 := step (move .rsi .rbx) s1
  have e2 := move_step s1 live1 .rsi .rbx
  have pc2 : s2.rip = base + 64#64 := by simp [s2, e2, pc1, BitVec.add_assoc]
  have live2 : s2.ms = none := by simp [s2, e2, live1]
  have df2 : s2.flags.df = false := by simp [s2, e2, df1]
  let s3 := step testSelector s2
  have e3 := test_step s2 live2
  have pc3 : s3.rip = base + 67#64 := by simp [s3, e3, pc2, BitVec.add_assoc]
  have live3 : s3.ms = none := by simp [s3, e3, live2]
  have df3 : s3.flags.df = false := by simp [s3, e3, df2, Flags.logic, Flags.fromResult]
  cases trace with
  | cons first trace =>
    cases trace with
    | cons second trace =>
      cases trace with
      | cons third trace =>
        cases trace with
        | cons fourth trace =>
          cases trace with
          | nil =>
            have path : LocalPath base cpu
                [(cpu.rip, move .rdi .rsp, []), (s1.rip, move .rsi .rbx, []),
                  (s2.rip, testSelector, []), (s3.rip, branchKeccak, [])] _ :=
              .step live forward (.scalar ⟨.mov .q (.reg .rdi) (.reg .rsp), rfl⟩) first rfl
              (.step live1 df1 (.scalar ⟨.mov .q (.reg .rsi) (.reg .rbx), rfl⟩) second rfl
              (.step live2 df2 (.scalar ⟨.bin .test .q (.reg .rbp) (.reg .rbp), rfl⟩) third rfl
              (.step live3 df3 (.scalar ⟨.branch .ne 7, rfl⟩) fourth rfl (.done _))))
            refine ⟨?_, ?_⟩
            · simpa only [dispatchEvents, atDispatch, pc1, pc2, pc3] using path
            intro e member
            simp only [dispatchEvents, List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl
            · exact quiet_owned (off := 58) (i := (move .rdi .rsp)) regions (by decide)
            · exact quiet_owned (off := 61) (i := (move .rsi .rbx)) regions (by decide)
            · exact quiet_owned (off := 64) (i := testSelector) regions (by decide)
            · exact quiet_owned (off := 67) (i := branchKeccak) regions (by decide)

theorem audited_copy_exit {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) {before : Cpu} (shaWord keccakWord : UInt32)
    (live : before.ms = none) (forward : before.flags.df = false)
    (atCopy : before.rip = base + 56#64) (zero : before.regs.rcx = 0#64)
    (loaded : imageLoaded base before.mem shaWord keccakWord) :
    LocalPath base before [(base + 56#64, copyBytes, [])] {before with rip := base + 58#64} ∧
    AllowedEvent (scope s n base sha keccak) (base + 56#64, copyBytes, []) := by
  have fetched : fetch base before = some copyBytes :=
    (fetched_at (offset := 56) (by decide) (by decide) atCopy loaded).trans (image_repeat shaWord keccakWord)
  have next : step copyBytes before = {before with rip := base + 58#64} := by
    rw [iterationExit before live zero, atCopy, BitVec.add_assoc]
    rfl
  have report : accesses copyBytes before = some [] := by
    change before.regs.rcx = (0 : Val) at zero
    simp only [accesses, copyBytes, if_pos zero]
  have tail : LocalPath base (step copyBytes before) [] {before with rip := base + 58#64} := by
    rw [next]
    exact .done _
  have one := LocalPath.step live forward (.copy rfl) fetched report tail
  exact ⟨by rwa [atCopy] at one, quiet_owned (off := 56) (i := copyBytes) regions (by decide)⟩

end Discv5.Hash.X86_64
