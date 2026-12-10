import Proofs.Discv5SessionPutX86_64Prologue
import Proofs.Discv5SessionPutX86_64FindFrames
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 8000

def findInput (s : Cpu) : Cpu := enteredFind s.rip (prepared s.rip (afterPush s 6))


theorem find_input_registers (s : Cpu) :
    (findInput s).regs.rsp = s.regs.rsp - 64#64 ∧
    (findInput s).regs.rdi = s.regs.rdi ∧ (findInput s).regs.rsi = s.regs.rsi ∧
    (findInput s).regs.rdx = s.regs.rdx ∧ (findInput s).regs.r15 = s.regs.rdi ∧
    (findInput s).regs.rbx = s.regs.rsi ∧ (findInput s).regs.rbp = s.regs.rdx ∧
    (findInput s).regs.r12 = s.regs.rcx ∧ (findInput s).regs.r13 = s.regs.r8 ∧
    (findInput s).flags.df = s.flags.df := by
  simp [findInput, enteredFind, prepared, afterPush, Regs.get, Regs.set,
    spillAddress, Flags.sub, Flags.fromResult, BitVec.sub_sub]


theorem spills_read_away (s : Cpu) (n : Nat) (q : Address)
    (outside : ∀ k < n, ∀ j < 8, q ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j) :
    (Discv5.Bucket.X86_64.spills s n).read q = s.mem.read q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Discv5.Bucket.X86_64.spills Mem.writeSize
    rw [Discv5.Bucket.X86_64.writeN_outside]
    · exact ih (fun k hk j hj => outside k (by omega) j hj)
    · intro j hj
      exact outside n (by omega) j hj

theorem find_input_memory (s : Cpu) :
    (findInput s).mem = (Discv5.Bucket.X86_64.spills s 6).writeSize .q
      (spillAddress s 8) (sitePC s.rip (13 : Site)) := by
  simp [findInput, enteredFind, prepared, afterPush, Regs.get, Regs.set,
    spillAddress, BitVec.sub_sub]

theorem find_input_read_away (s : Cpu) (q : Address)
    (outside : ∀ k < 8, ∀ j < 8, q ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j) :
    (findInput s).mem.read q = s.mem.read q := by
  rw [find_input_memory, Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  · exact spills_read_away s 6 q (fun k hk j hj => outside k (by omega) j hj)
  · intro j hj
    exact outside 7 (by omega) j hj

theorem find_input_resume (s : Cpu) :
    Discv5.SessionFind.X86_64.continuation (findInput s) = sitePC s.rip (13 : Site) := by
  unfold Discv5.SessionFind.X86_64.continuation findInput enteredFind
  simp only [Regs.set]
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem invoke_find {stop : Address} {authority : Discv5.SessionFind.X86_64.Authority} {s : Cpu}
    (live : s.ms = none) (loaded : ImageLoaded s.rip s.mem)
    (apart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j)
    (away : ∀ i : Site, sitePC s.rip i ≠ stop)
    (canonicalTarget : canonical (findTarget s.rip) = true)
    (entry : Discv5.SessionFind.X86_64.Entry authority (findInput s))
    (stopOutside : ¬Discv5.SessionFind.X86_64.CodeRegion (findInput s) stop) :
    ∃ final events childEvents,
      Replay s.rip stop s events final ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) final childEvents ∧
      final.rip = sitePC s.rip (13 : Site) ∧
      final.regs.rax = Discv5.SessionFind.X86_64.resultAddress (findInput s) ∧
      Discv5.SessionFind.X86_64.ABI (findInput s) final ∧
      (∀ e ∈ childEvents, Discv5.SessionFind.X86_64.Granted authority (findInput s) e) ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) final.mem := by
  obtain ⟨before, reach⟩ := reaches_find live loaded apart away canonicalTarget
  change Replay s.rip stop s before (findInput s) at reach
  obtain ⟨final, childEvents, run, complete, result, abi, grants, frame⟩ :=
    find_checked_call_at_stop entry (base := s.rip) rfl stopOutside
  refine ⟨final, before ++ childEvents, childEvents, reach.append run, complete, ?_, result, abi, grants, frame⟩
  exact complete.2.trans (find_input_resume s)

end Discv5.SessionPut.X86_64
