import Proofs.Discv5ShellReceiveMacOSX86Disable

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


theorem At.jump (h : At s exports u pc) (outside : ReturnOutside s)
    (slot : Slot) (atPC : offset slot = pc) (cc : Cc) (disp : Val) (len yes no : Nat)
    (code : instruction slot = ⟨.jcc cc disp,len⟩)
    (landing : BitVec.ofNat 64 pc + BitVec.ofNat 64 len + disp = BitVec.ofNat 64 yes)
    (next : pc + len = no) (valid : canonical (s.rip + BitVec.ofNat 64 yes) = true)
    (take : Bool) (test : cc.eval u.flags = take) :
    let dest := if take then yes else no
    let v := u.setRip (s.rip + BitVec.ofNat 64 dest)
    ∃ trace, trace.length = 1 ∧ Segment s.rip (continuation s) u trace v ∧ At s exports v dest := by
  have run := h.retire outside slot atPC _ code
  have d : u.rip + BitVec.ofNat 64 len + disp = s.rip + BitVec.ofNat 64 yes := by
    rw [h.site,BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc (BitVec.ofNat 64 pc),landing]
  have n : u.rip + BitVec.ofNat 64 len = s.rip + BitVec.ofNat 64 no := by
    rw [h.site,← next,BitVec.ofNat_add,BitVec.add_assoc]
  rw [step_jcc (s := u) (len := len) cc disp h.live (by intro;rw [d];exact valid),test,d,n] at run
  cases take <;> exact ⟨_,rfl,run,⟨⟨h.live,h.forward,h.stable,h.stack,h.socket,h.event,h.descriptor⟩,rfl⟩⟩

theorem At.sign (h : At s exports u pc) (outside : ReturnOutside s)
    (i j : Slot) (first : offset i = pc) (second : offset j = pc+2)
    (disp : Val) (len yes no : Nat)
    (a : instruction i = ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩)
    (b : instruction j = ⟨.jcc .s disp,len⟩)
    (landing : BitVec.ofNat 64 (pc+2) + BitVec.ofNat 64 len + disp = BitVec.ofNat 64 yes)
    (next : pc+2+len = no) (valid : canonical (s.rip + BitVec.ofNat 64 yes) = true) :
    ∃ trace v, trace.length = 2 ∧ Segment s.rip (continuation s) u trace v ∧
      At s exports v (if errorBit u then yes else no) ∧ v.mem = u.mem ∧ v.regs = u.regs := by
  have test := h.retire outside i first _ a
  rw [test_retired _ _ _ _ h.live] at test
  have f : Pure u (testRet u .d .rax 2) 2 u.regs := ⟨h.live,rfl,rfl,rfl,rfl⟩
  obtain ⟨tr,k,branch,active⟩ := (f.advance h rfl rfl rfl).jump outside j second .s disp len yes no
    b landing next valid (errorBit u) (result_sign u)
  exact ⟨_,_,by simp [k],test.append branch,active,rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
