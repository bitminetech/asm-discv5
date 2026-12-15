import Proofs.Discv5ShellReceiveMacOSX86PollTrace

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellReceive.MacOSWait (WaitPlan)

namespace Timer

structure UntilSlot (s : Cpu) (a : Val) : Prop extends BeforeWait s a where
  socket : ApartBytes s.regs.rdi a 4
  record : PollApart (sp s) a

structure FirstApart (s : Cpu) (a : Val) : Prop extends UntilSlot s a where
  imports : ∀ i ∈ intelImages, Binding.StubApart s.rip i a

variable {a : Val}

theorem independent_fetch {pc : Val} {n : Nat} (h : Binding.CodeApart a pc n) :
    Independent a ⟨pc,n,none,none⟩ := ⟨h,by simp [ReadOutside],by simp [WriteOutside]⟩

theorem independent_read {pc p : Val} {n k : Nat} (h : Binding.CodeApart a pc n)
    (d : ApartBytes p a k) : Independent a ⟨pc,n,some (p,k),none⟩ := by
  refine ⟨h,?_,by simp [WriteOutside]⟩
  intro b l eq
  cases eq
  exact d

theorem independent_write {pc p : Val} {n k : Nat} (h : Binding.CodeApart a pc n)
    (d : ApartBytes p a k) : Independent a ⟨pc,n,none,some (p,k)⟩ := by
  refine ⟨h,by simp [ReadOutside],?_⟩
  intro b l eq
  cases eq
  exact d

theorem UntilSlot.linkWord (h : UntilSlot s a) : ApartBytes (sp s - 8) a 8 := by
  unfold sp
  rw [BitVec.sub_sub]
  exact h.link

theorem UntilSlot.timer (h : UntilSlot s a) :
    ∀ o ∈ toDisable s, Independent a o := by
  intro o mem
  rw [toDisable,List.append_assoc] at mem
  rcases List.mem_append.mp mem with front | last
  · exact h.toBeforeWait.guard o front
  simp only [disableTrace,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at last
  rcases last with rfl | rfl | rfl | rfl
  · exact independent_fetch (h.code.slice 63 7 (by decide +kernel))
  · exact independent_fetch (h.code.slice 70 2 (by decide +kernel))
  · exact independent_fetch (h.code.slice 72 8 (by decide +kernel))
  · exact independent_write (h.code.slice 80 5 (by decide +kernel)) h.linkWord

theorem UntilSlot.poll (h : UntilSlot s a) (mode : WaitPlan) :
    ∀ o ∈ toPoll s mode, Independent a o := by
  intro o mem
  rcases List.mem_append.mp mem with pre | call
  · rcases List.mem_append.mp pre with front | setup
    · exact h.toBeforeWait.guard o front
    rcases List.mem_append.mp setup with choice | record
    · unfold timeoutTrace at choice
      split at choice
      · rw [List.mem_singleton] at choice
        rw [choice]
        exact independent_fetch (h.code.slice 684 2 (by decide +kernel))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
      rcases choice with rfl | rfl
      · exact independent_fetch (h.code.slice 677 5 (by decide +kernel))
      · exact independent_fetch (h.code.slice 682 2 (by decide +kernel))
    simp only [recordTrace,List.mem_cons,List.not_mem_nil,or_false] at record
    rcases record with rfl | rfl | rfl | rfl | rfl
    · exact independent_read (h.code.slice 686 2 (by decide +kernel)) h.socket
    · exact independent_write (h.code.slice 688 7 (by decide +kernel)) h.record.descriptor
    · exact independent_write (h.code.slice 695 11 (by decide +kernel)) h.record.flags
    · exact independent_fetch (h.code.slice 706 8 (by decide +kernel))
    · exact independent_fetch (h.code.slice 714 5 (by decide +kernel))
  rw [List.mem_singleton] at call
  rw [call]
  exact independent_write (h.code.slice 719 5 (by decide +kernel)) h.linkWord

theorem FirstApart.timer (h : FirstApart s a) :
    ∀ o ∈ timerTrace s, Independent a o := by
  have eq : timerTrace s = toDisable s ++ [Binding.trampolineTrace s.rip Site.disable.image] := by
    simp only [timerTrace,toDisable,callTrace,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  rw [eq]
  intro o mem
  rcases List.mem_append.mp mem with left | right
  · exact h.toUntilSlot.timer o left
  · rw [List.mem_singleton] at right
    rw [right]
    exact (h.imports _ Site.disable.member).safe

theorem FirstApart.poll (h : FirstApart s a) (mode : WaitPlan) :
    ∀ o ∈ pollTrace s mode, Independent a o := by
  have eq : pollTrace s mode = toPoll s mode ++ [Binding.trampolineTrace s.rip pollImport] := by
    simp only [pollTrace,toPoll,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq]
  intro o mem
  rcases List.mem_append.mp mem with left | right
  · exact h.toUntilSlot.poll mode o left
  · rw [List.mem_singleton] at right
    rw [right]
    exact (h.imports _ poll_member).safe

end Timer

end Discv5.ShellReceive.MacOS.X86_64
