import Proofs.Discv5ShellReceiveMacOSX86RestoreMode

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


open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)

theorem At.branch (h : At s exports u pc) (outside : ReturnOutside s)
    (i : Slot) (start : offset i = pc) (disp : Val) (len dest : Nat)
    (code : instruction i = ⟨.jmp (.rel disp),len⟩)
    (landing : BitVec.ofNat 64 pc + BitVec.ofNat 64 len + disp = BitVec.ofNat 64 dest)
    (valid : canonical (s.rip + BitVec.ofNat 64 dest) = true) :
    let v := u.setRip (s.rip + BitVec.ofNat 64 dest)
    ∃ tr, tr.length = 1 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v dest := by
  have run := h.retire outside i start _ code
  have d : u.rip + BitVec.ofNat 64 len + disp = s.rip + BitVec.ofNat 64 dest := by
    rw [h.site,BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc (BitVec.ofNat 64 pc),landing]
  rw [step_jmp_rel disp h.live (by rw [d]; exact valid),d] at run
  exact ⟨_,rfl,run,⟨⟨h.live,h.forward,h.stable,h.stack,h.socket,h.event,h.descriptor⟩,rfl⟩⟩

theorem after_restore (h : At s exports u 654) (outside : ReturnOutside s)
    (landing : canonical (s.rip+741) = true) :
    ∃ tr v, tr.length = 2 ∧ Segment s.rip (continuation s) u tr v ∧
      At s exports v (if pairSocketReady u then 741 else 659) ∧ v.mem = u.mem ∧ v.regs = u.regs := by
  have first := h.retire outside 126 (by decide +kernel)
    ⟨.bin .test .d (.reg .r14) (.reg .r14),3⟩ (by decide +kernel)
  rw [test_retired _ _ _ _ h.live] at first
  have f : Pure u (testRet u .d .r14 3) 3 u.regs := ⟨h.live,rfl,rfl,rfl,rfl⟩
  have cond : Cc.ne.eval (testRet u .d .r14 3).flags = pairSocketReady u := by
    simp [testRet,pairSocketReady,Regs.get,Cc.eval,Flags.logic,Flags.fromResult,
      Value.isZero,Value.trunc,BitVec.and_assoc]
  obtain ⟨tail,k,run,endAt⟩ := (f.advance h rfl rfl rfl).jump outside 127 (by decide +kernel) .ne
    82 2 741 659 (by decide +kernel) (by decide) rfl landing _ cond
  exact ⟨_,_,by simp [k],first.append run,endAt,rfl,rfl⟩

theorem finish_idle (h : At s exports u 654) (space : ReceiveSpace s process)
    (landing : canonical (s.rip+741) = true) (empty : pairSocketReady u = false)
    (code : UInt64) (err : u.regs.r13 = code.toBitVec) :
    ∃ tr t, tr.length = 15 ∧ Segment s.rip (continuation s) u tr t ∧ Restored s t ∧
      EventImage s t (.idle code) := by
  obtain ⟨front,v,n,run,atV,_,regs⟩ := after_restore h space.outside landing
  rw [empty] at atV
  have x : At s exports v 659 := atV
  obtain ⟨mid,k,path,y⟩ := x.branch space.outside 128 (by decide +kernel) 210 5 874
    (by decide +kernel) (by decide) space.idle
  obtain ⟨loans,_⟩ := y.toContext.receive_loans space
  obtain ⟨tail,j,ret,restored,mem⟩ :=
    idle_return (s := s) (u := v.setRip (s.rip+874)) y.site y.stack y.live y.stable.image
      space.outside loans.code loans.stack y.stable.saved space.valid
  have value : (v.setRip (s.rip+874)).regs.r13 = code.toBitVec :=
    (congrArg Regs.r13 regs).trans err
  rw [show (v.setRip (s.rip+874)).regs.r12 = _ from y.event,value] at mem
  exact ⟨_,_,by simp [n,k,j],(run.append path).append ret,restored,idle_header_image s _ _ code.toBitVec mem⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
