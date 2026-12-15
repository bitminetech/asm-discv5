import Proofs.Discv5ShellReceiveMacOSX86IdleData

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)
variable {process : ProcessView}

theorem idle_return_stage (h : At s exports u 874) (space : ReceiveSpace s process)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) (output : IdleArea watch s) :
    Stage watch s exports u (returned s (epilogueState (idleWritten u))) l l 12 [] := by
  obtain ⟨loans,_⟩ := h.toContext.receive_loans space
  obtain ⟨run,loaded,pc⟩ := idle_segment_exact (s := s) (u := u)
    h.site h.live h.stable.image space.outside loans.code
  have final := idle_step u h.live
  have stack : (idleWritten u).regs.rsp = s.regs.rsp-264 := by rw [final];exact h.stack
  have live : (idleWritten u).ms = none := by rw [final];exact h.live
  have saved : SavedFrame s (idleWritten u).mem := by rw [final];exact h.stable.saved.header loans.stack _
  have tail := epilogue_segment_exact pc stack live loaded space.outside saved.link space.valid
  obtain ⟨_,_,_,_,bytes⟩ := epilogue_return pc stack live loaded space.outside saved space.valid
  rw [final] at bytes
  have same : (returned s (epilogueState (idleWritten u))).mem =
      idleMemory u.mem s.regs.rdx u.regs.r13 := by
    rw [final,← h.event];exact bytes
  apply Stage.segment (run.append tail) current (current.idle output same) area
  intro addr m o ho
  rcases List.mem_append.mp ho with left|right
  · exact idle_data (by rw [h.event];exact output.output addr m) h.live o left
  · exact return_data (output.spills addr m) pc stack live o right

theorem restore_silent (h : At s exports u 654) (run : Segment s.rip (continuation s) u xs v)
    (len : xs.length = 2) : Silent xs := by
  have test : instruction 126 = ⟨.bin .test .d (.reg .r14) (.reg .r14),3⟩ := by decide +kernel
  have jump : instruction 127 = ⟨.jcc .ne 82,2⟩ := by decide +kernel
  have next : (step (instruction 126) u).rip = pcAt s.rip 127 := by
    rw [test,test_retired _ _ _ _ h.live]
    change u.rip + 3 = s.rip + 657
    rw [h.site,BitVec.add_assoc];rfl
  rw [run.two 126 127 h.site next len,test,jump]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem finish_idle_stage (h : At s exports u 654) (space : ReceiveSpace s process)
    (landing : canonical (s.rip+741) = true) (empty : pairSocketReady u = false)
    (code : UInt64) (err : u.regs.r13 = code.toBitVec)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) (output : IdleArea watch s) :
    ∃ tr t, tr.length = 15 ∧ Segment s.rip (continuation s) u tr t ∧ Restored s t ∧
      EventImage s t (.idle code) ∧ Stage watch s exports u t l l 15 [] := by
  obtain ⟨front,v,n,run,atV,same,regs⟩ := after_restore h space.outside landing
  rw [empty] at atV
  have x : At s exports v 659 := atV
  obtain ⟨mid,k,path,y⟩ := x.branch space.outside 128 (by decide +kernel) 210 5 874
    (by decide +kernel) (by decide) space.idle
  have first := Stage.silent run current area same n (restore_silent h run n)
  have middle : Stage watch s exports v (v.setRip (s.rip+874)) l l 1 [] := by
    apply Stage.silent path first.loaded area rfl k
    obtain ⟨rest,rfl,zero,_⟩ := path.uncons 128 x.site (n := 0) k
    rw [List.eq_nil_of_length_eq_zero zero]
    intro o m
    obtain rfl := List.mem_singleton.mp m
    rw [show instruction 128 = ⟨.jmp (.rel 210),5⟩ by decide +kernel]
    exact ⟨rfl,rfl⟩
  have last := idle_return_stage y space middle.loaded area output
  obtain ⟨loans,_⟩ := y.toContext.receive_loans space
  obtain ⟨tail,j,ret,restored,mem⟩ :=
    idle_return (s := s) (u := v.setRip (s.rip+874)) y.site y.stack y.live y.stable.image
      space.outside loans.code loans.stack y.stable.saved space.valid
  have value : (v.setRip (s.rip+874)).regs.r13 = code.toBitVec :=
    (congrArg Regs.r13 regs).trans err
  rw [show (v.setRip (s.rip+874)).regs.r12 = _ from y.event,value] at mem
  exact ⟨_,_,by simp [n,k,j],(run.append path).append ret,restored,idle_header_image s _ _ code.toBitVec mem,
    (first.append middle).append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
