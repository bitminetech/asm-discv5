import Proofs.Discv5ShellReceiveMacOSX86RegisterStage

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

theorem Stage.widen {k : Loader} {f : List Contract} {m n : Nat}
    (h : Stage watch s exports u v l k n f) (fit : n ≤ m) : Stage watch s exports u v l k m f := by
  obtain ⟨xs,events,bound,run⟩ := h.path
  exact ⟨h.binder,h.loaded,xs,events,Nat.le_trans bound fit,run⟩

theorem receipt_sign_stage (h : At s exports u 309)
    (run : Segment s.rip (continuation s) u xs v) (len : xs.length = 3) (mem : v.mem = u.mem)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) : Stage watch s exports u v l l 3 [] := by
  apply Stage.silent run current area mem len
  obtain ⟨tail,rfl,count,back⟩ := run.uncons 55 h.site (n := 2) len
  have clear : instruction 55 = ⟨.bin .xor .d (.reg .r14) (.reg .r14),3⟩ := by decide +kernel
  have test : instruction 56 = ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩ := by decide +kernel
  have jump : instruction 57 = ⟨.jcc .s 270,6⟩ := by decide +kernel
  rw [clear] at back ⊢
  have f := clear_reg h.live .r14 3
  have point : At s exports (clearReg u .r14 3) 312 := f.advance h rfl rfl rfl
  have next : (step (instruction 56) (clearReg u .r14 3)).rip = pcAt s.rip 57 := by
    rw [test,test_retired _ _ _ _ point.live]
    change (clearReg u .r14 3).rip + 2 = s.rip + 314
    rw [point.site,BitVec.add_assoc];rfl
  rw [back.two 56 57 point.site next count,test,jump]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem receipt_read_stage (h : At s exports u 320)
    (run : Segment s.rip (continuation s) u xs v) (len : xs.length = 3) (mem : v.mem = u.mem)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) : Stage watch s exports u v l l 3 [] := by
  rw [← len]
  apply Stage.segment run current (current.same mem) area
  obtain ⟨tail,rfl,count,back⟩ := run.uncons 58 h.site (n := 2) len
  have read : instruction 58 = ⟨.mov .q (.reg .r13) (.mem (atStack 80)),5⟩ := by decide +kernel
  have test : instruction 59 = ⟨.bin .test .q (.reg .r13) (.reg .r13),3⟩ := by decide +kernel
  have jump : instruction 60 = ⟨.jcc .ne 264,6⟩ := by decide +kernel
  rw [read,stack_load64 _ _ _ _ h.live] at back
  let x := {u with rip := u.rip+5,regs := u.regs.set .r13 (u.mem.readSize .q (u.regs.rsp+80))}
  have pos : x.rip = pcAt s.rip 59 := by
    change u.rip + 5 = s.rip + 325
    rw [h.site,BitVec.add_assoc];rfl
  have next : (step (instruction 59) x).rip = pcAt s.rip 60 := by
    rw [test,test_retired _ _ _ _ (show x.ms = none from h.live)]
    change u.rip + 5 + 3 = s.rip + 328
    rw [h.site,BitVec.add_assoc,BitVec.add_assoc];rfl
  rw [back.two 59 60 pos next count,read,test,jump]
  intro addr allowed o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · change DataApart addr _
    simp [observe,atStack,Ea.addr,Ea.offset,Regs.get,h.stack,Size.bytes]
    exact DataApart.load (part_frame (area.data _ allowed).2.1 80 8 (by decide))
  · exact DataApart.quiet
  · exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.X86_64
