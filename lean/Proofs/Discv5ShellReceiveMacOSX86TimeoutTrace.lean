import Proofs.Discv5ShellReceiveMacOSX86FirstRequest

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOSWait (WaitPlan)

def timeoutTrace (base : Val) (mode : WaitPlan) : List Access :=
  if mode = .immediate then [⟨base+684,2,none,none⟩] else
    [⟨base+677,5,none,none⟩,⟨base+682,2,none,none⟩]

theorem Segment.empty (h : Segment base stop s xs t) (k : xs.length = 0) : t = s := by
  cases h with
  | done => rfl
  | ordinary => simp at k

theorem timeout_trace (d : Decision s exports c u) (select : NoTimer (waitPlan s c))
    (run : Segment s.rip (continuation s) u xs v) (k : xs.length ≤ 2)
    (dest : v.rip = s.rip + 686) : xs = timeoutTrace s.rip (waitPlan s c) := by
  have pc := d.next
  rcases select with now | forever
  · rw [now] at pc ⊢
    change u.rip = s.rip + 684 at pc
    have op : instruction 135 = ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩ := by decide +kernel
    have n : xs.length = 1 := by
      rcases (show xs.length = 0 ∨ xs.length = 1 ∨ xs.length = 2 by omega) with h | h | h
      · rw [run.empty h,pc,BitVec.add_right_inj] at dest
        exact (by decide : (684 : Val) ≠ 686) dest |>.elim
      · exact h
      · obtain ⟨_,_,m,tail⟩ := run.uncons 135 pc (n := 1) h
        rw [op] at tail
        change Segment s.rip (continuation s) (Timer.clearReg u .rdx 2) _ v at tail
        have f := Timer.clear_reg d.live .rdx 2
        have mid : (Timer.clearReg u .rdx 2).rip = s.rip + 686 := by
          rw [f.next,pc,BitVec.add_assoc];rfl
        obtain ⟨_,_,b,afterLoad⟩ := tail.uncons 136 mid (n := 0) m
        rw [afterLoad.empty b,(poll_setup_execution _ f.active).1] at dest
        change (Timer.clearReg u .rdx 2).rip + 2 = _ at dest
        rw [mid,BitVec.add_assoc,BitVec.add_right_inj] at dest
        exact (by decide : (686 : Val)+2 ≠ 686) dest |>.elim
    obtain ⟨_,rfl,b,_⟩ := run.uncons 135 pc (n := 0) n
    rw [List.eq_nil_of_length_eq_zero b,op]
    change [Access.mk u.rip 2 none none] = _
    rw [pc];rfl
  · rw [forever] at pc ⊢
    change u.rip = s.rip + 677 at pc
    have first : instruction 133 = ⟨.mov .d (.reg .rdx) (.imm 0xffffffff),5⟩ := by decide +kernel
    have second : instruction 134 = ⟨.jmp (.rel 2),2⟩ := by decide +kernel
    have mid : (step (instruction 133) u).rip = s.rip + 682 := by
      rw [first,argument_immediate32 _ _ _ _ d.live]
      change u.rip + 5#64 = _
      rw [pc,BitVec.add_assoc];rfl
    have n : xs.length = 2 := by
      rcases (show xs.length = 0 ∨ xs.length = 1 ∨ xs.length = 2 by omega) with h | h | h
      · rw [run.empty h,pc,BitVec.add_right_inj] at dest
        exact (by decide : (677 : Val) ≠ 686) dest |>.elim
      · obtain ⟨_,_,b,tail⟩ := run.uncons 133 pc (n := 0) h
        rw [tail.empty b,mid,BitVec.add_right_inj] at dest
        exact (by decide : (682 : Val) ≠ 686) dest |>.elim
      · exact h
    rw [run.two 133 134 pc mid n,second]
    change [observe u (instruction 133),⟨(step (instruction 133) u).rip,2,none,none⟩] = _
    rw [mid,first]
    change [Access.mk u.rip 5 none none,⟨s.rip+682,2,none,none⟩] = _
    rw [pc];rfl

end Discv5.ShellReceive.MacOS.X86_64
