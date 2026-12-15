import Proofs.Discv5ShellReceiveMacOSX86GuardTrace
import Proofs.Discv5ShellReceiveMacOSX86ArrivalUnique

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

namespace Timer

structure BeforeWait (s : Cpu) (a : Val) : Prop where
  code : Binding.CodeApart a s.rip linkedBody.length
  saves : SpillApart s a
  link : WordApart (s.regs.rsp - 272) a
  clock : Clock.Elsewhere (clockChild s) a
  deadline : WordApart s.regs.rsi a

private theorem no_data {base a : Val} {n : Nat} (h : Binding.CodeApart a base n) :
    Independent a ⟨base,n,none,none⟩ := ⟨h,by simp [ReadOutside],by simp [WriteOutside]⟩

theorem BeforeWait.guard {a : Val} (h : BeforeWait s a) :
    ∀ o ∈ guardTrace s, Independent a o := by
  intro o mem
  rcases List.mem_append.mp mem with front | last
  · simp only [deadlineTrace,horizonTrace,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at front
    rcases front with rfl | rfl | rfl | rfl
    · refine ⟨h.code.slice 31 4 (by decide +kernel),?_,by simp [WriteOutside]⟩
      intro p n eq
      cases eq
      exact h.deadline
    · exact no_data (h.code.slice 35 10 (by decide +kernel))
    · exact no_data (h.code.slice 45 3 (by decide +kernel))
    · exact no_data (h.code.slice 48 6 (by decide +kernel))
  split at last
  · contradiction
  simp only [compareTrace,List.mem_cons,List.not_mem_nil,or_false] at last
  rcases last with rfl | rfl
  · exact no_data (h.code.slice 54 3 (by decide +kernel))
  · exact no_data (h.code.slice 57 6 (by decide +kernel))

theorem Execution.separate_after_guard {tr : Trace} {a : Val}
    (r : Execution s exports api c tr actions t) (e : EntryLoans s exports)
    (pre : BeforeWait s a) {rest : List Access} (eq : tr.body = guardTrace s ++ rest)
    (safe : ∀ o ∈ rest, Independent a o) (acts : ∀ x ∈ actions, x.apart s.rip a) :
    Separate s tr actions a := by
  refine ⟨r.entry_apart e pre.code pre.saves pre.link,pre.clock,?_,acts⟩
  rw [eq]
  intro o mem
  exact (List.mem_append.mp mem).elim (pre.guard o) (safe o)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
