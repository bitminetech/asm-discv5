import Proofs.Discv5ShellReceiveMacOSX86PairCallStage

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

theorem pair_sign_silent (h : At s exports u 388) (run : Segment s.rip (continuation s) u xs v)
    (len : xs.length = 2) : Silent xs := by
  have test : instruction 69 = ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩ := by decide +kernel
  have jump : instruction 70 = ⟨.jcc .s 194,6⟩ := by decide +kernel
  have next : (step (instruction 69) u).rip = pcAt s.rip 70 := by
    rw [test,test_retired _ _ _ _ h.live]
    change u.rip + 2 = s.rip + 390
    rw [h.site,BitVec.add_assoc];rfl
  rw [run.two 69 70 h.site next len,test,jump]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem socket_stage (h : At s exports u 396)
    (run : Segment s.rip (continuation s) u xs v) (len : xs.length = 3)
    (mem : v.mem = u.mem) (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Stage watch s exports u v l l 3 [] := by
  rw [← len]
  apply Stage.segment run current (current.same mem) area
  obtain ⟨tail,rfl,count,back⟩ := run.uncons 71 h.site (n := 2) len
  have load : instruction 71 = pairFlagLoad := by decide +kernel
  have test : instruction 72 = ⟨.bin .test .d (.reg .r14) (.reg .r14),3⟩ := by decide +kernel
  have jump : instruction 73 = ⟨.jcc .ne 184,6⟩ := by decide +kernel
  rw [load,pair_flag_load _ h.live] at back
  let x := {u with rip := u.rip+9,regs := {u.regs with r14 := Value.trunc .w (u.mem.readSize .w (u.regs.rsp+158))}}
  have pos : x.rip = pcAt s.rip 72 := by
    change u.rip + 9 = s.rip + 405
    rw [h.site,BitVec.add_assoc];rfl
  have next : (step (instruction 72) x).rip = pcAt s.rip 73 := by
    rw [test,test_retired _ _ _ _ (show x.ms = none from h.live)]
    change u.rip + 9 + 3 = s.rip + 408
    rw [h.site,BitVec.add_assoc,BitVec.add_assoc];rfl
  rw [back.two 72 73 pos next count,load,test,jump]
  intro addr allowed o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · change DataApart addr _
    simp [pairFlagLoad,observe,atStack,Ea.addr,Ea.offset,Regs.get,h.stack,Size.bytes]
    exact DataApart.load (part_frame (area.data _ allowed).2.1 158 2 (by decide))
  · exact DataApart.quiet
  · exact DataApart.quiet

theorem timer_stage (h : At s exports u 414)
    (run : Segment s.rip (continuation s) u xs v) (len : xs.length = 2)
    (mem : v.mem = u.mem) (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Stage watch s exports u v l l 2 [] := by
  rw [← len]
  apply Stage.segment run current (current.same mem) area
  have compare : instruction 74 = timerFlagCompare := by decide +kernel
  have jump : instruction 75 = ⟨.jcc .e 169,6⟩ := by decide +kernel
  have f : Pure u (step timerFlagCompare u) 9 u.regs := by
    constructor <;> simp [timerFlagCompare,step,Cpu.stopped,h.live,wellFormed2,Operand.isMem,
      Cpu.setRip,Cpu.setFlags,Flags.sub,Flags.fromResult,atStack]
  have next : (step (instruction 74) u).rip = pcAt s.rip 75 := by
    rw [compare];exact (f.advance h rfl rfl rfl).site
  rw [run.two 74 75 h.site next len,compare,jump]
  intro addr allowed o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · change DataApart addr _
    simp [timerFlagCompare,observe,atStack,Ea.addr,Ea.offset,Regs.get,h.stack,Size.bytes]
    exact DataApart.load (part_frame (area.data _ allowed).2.1 166 2 (by decide))
  · exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.X86_64
