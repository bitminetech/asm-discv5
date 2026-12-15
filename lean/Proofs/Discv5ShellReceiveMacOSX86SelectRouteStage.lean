import Proofs.Discv5ShellReceiveMacOSX86SelectedReadStage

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


variable {process : ProcessView} {p x y : Val} {old : CancelState} {q : Queue} {size : Nat}

variable {m : Mem} {fdReady timerReady : Bool} {origin due : Nat} {result : SelectCompletion due origin}

theorem select_silent (h : At s exports u 552) (run : Segment s.rip (continuation s) u xs v)
    (len : xs.length = 2) : Silent xs := by
  have test : instruction 103 = ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩ := by decide +kernel
  have jump : instruction 104 = ⟨.jcc .s 34,2⟩ := by decide +kernel
  have next : (step (instruction 103) u).rip = pcAt s.rip 104 := by
    rw [test,test_retired _ _ _ _ h.live]
    change u.rip + 2 = s.rip + 554
    rw [h.site,BitVec.add_assoc];rfl
  rw [run.two 103 104 h.site next len,test,jump]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem read_set_stage (a : Layout s process) (t : Targets s) (h : At s exports u 552)
    (after : AfterSet s process old q p x u.mem) (b : PairBounds x q.fd.toBitVec size)
    (space : SetSpace s process p x q.fd.toBitVec)
    (sign : errorBit u = false) (zero : u.regs.r14 = 0)
    (mem : u.mem = selected m p x q.fd.toBitVec fdReady timerReady)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (heap : BitmapArea watch s process p x q.fd.toBitVec) :
    ∃ tr v, tr.length = 7 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 598 ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = (if fdReady then 1 else 0) ∧
      Stage watch s exports u v l l 7 [] := by
  obtain ⟨pre,w,k,run,point,same,regs⟩ := h.sign a.outside 103 104 (by decide +kernel)
    (by decide +kernel) 34 2 590 556 (by decide +kernel) (by decide +kernel) (by decide) rfl t.lookup
  rw [sign] at point
  have keep : AfterSet s process old q p x w.mem := by rw [same];exact after
  have lead := Stage.silent run current area same k (select_silent h run k)
  obtain ⟨mid,z,n,body,site,write,e,f,ptr,word,middle⟩ :=
    load_bits_stage point a keep b lead.loaded area
  obtain ⟨tail,v,j,branch,post,d,err,ready,last⟩ := socket_bit_stage a t site b space ptr word
    (write.trans (same.trans mem)) (by rw [f,regs,zero]) middle.loaded area heap
  exact ⟨_,v,by simp [k,n,j],(run.append body).append branch,post,
    d.trans (write.trans same),by rw [err,e,regs],ready,(lead.append middle).append last⟩

theorem select_route_stage (a : Layout s process) (t : Targets s) (h : At s exports u 552)
    (after : AfterSet s process old q p x u.mem) (b : PairBounds x q.fd.toBitVec size)
    (space : SetSpace s process p x q.fd.toBitVec) (zero : u.regs.r14 = 0)
    (out : SelectOutput result) (value : u.regs.rax = out.value)
    (mem : u.mem = selectedMem process m p x q.fd.toBitVec result)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (heap : BitmapArea watch s process p x q.fd.toBitVec) :
    ∃ tr v, tr.length ≤ 7 ∧ Segment s.rip (continuation s) u tr v ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ SelectRoute s exports process v result ∧
      Stage watch s exports u v l l 7 [] := by
  have low : errorBit u = (out.value.truncate 32).getLsbD 31 := by
    rw [errorBit,value,BitVec.truncate,BitVec.getLsbD_setWidth];rfl
  have word := out.low
  cases result with
  | allocationError | pending | canceled => cases word
  | error err _ =>
    have sign : errorBit u = true := by rw [low,← Option.some.inj word];rfl
    obtain ⟨tr,v,n,run,point,same,regs⟩ := h.sign a.outside 103 104 (by decide +kernel)
      (by decide +kernel) 34 2 590 556 (by decide +kernel) (by decide +kernel) (by decide) rfl t.lookup
    rw [sign] at point
    exact ⟨_,v,by omega,run,same,by rw [regs],⟨point,by rw [regs,zero],
      by rw [same,mem];exact read_errno _ _ err⟩,
      (Stage.silent run current area same n (select_silent h run n)).widen (by decide)⟩
  | socket timer =>
    have sign : errorBit u = false := by rw [low,← Option.some.inj word];cases timer <;> rfl
    obtain ⟨tr,v,n,run,post,same,e,f,stage⟩ := read_set_stage (m := m) (fdReady := true) (timerReady := timer)
      a t h after b space sign zero mem current area heap
    exact ⟨tr,v,by omega,run,same,e,⟨post,f⟩,stage⟩
  | queue =>
    have sign : errorBit u = false := by rw [low,← Option.some.inj word];rfl
    obtain ⟨tr,v,n,run,post,same,e,f,stage⟩ := read_set_stage (m := m) (fdReady := false) (timerReady := true)
      a t h after b space sign zero mem current area heap
    exact ⟨tr,v,by omega,run,same,e,⟨post,f⟩,stage⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
