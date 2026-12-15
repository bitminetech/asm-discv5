import Proofs.Discv5ShellReceiveMacOSX86SelectCut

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

variable {m : Mem} {fdReady timerReady : Bool}

theorem load_bits_stage (h : At s exports u 556) (a : Layout s process)
    (after : AfterSet s process old q p x u.mem) (b : PairBounds x q.fd.toBitVec size)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, tr.length = 2 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 571 ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      v.regs.rax = p ∧ v.regs.rcx = x ∧ Stage watch s exports u v l l 2 [] := by
  have first := h.retire a.outside 105 (by decide +kernel)
    ⟨.mov .q (.reg .rax) (.mem (atStack 208)),8⟩ (by decide +kernel)
  rw [stack_load64 _ _ _ _ h.live,show u.regs.rsp = sp s from h.stack,after.queue.handler.pointer] at first
  let w := {u with rip := u.rip+8,regs := u.regs.set .rax p}
  have f : Pure u w 8 (u.regs.set .rax p) := ⟨h.live,rfl,rfl,rfl,rfl⟩
  have point : At s exports w 564 := f.advance h rfl rfl rfl
  have second := point.retire a.outside 106 (by decide +kernel)
    ⟨.mov .d (.reg .rcx) (.mem (atStack 152)),7⟩ (by decide +kernel)
  rw [stack_load32 _ _ _ _ point.live,show w.regs.rsp = sp s from point.stack,
    show w.mem = u.mem from rfl,after.socket,trunc_fd (Nat.lt_trans b.socket b.limit)] at second
  let v := {w with rip := w.rip+7,regs := w.regs.set .rcx x}
  have g : Pure w v 7 (w.regs.set .rcx x) := ⟨point.live,rfl,rfl,rfl,rfl⟩
  refine ⟨_,v,rfl,first.append second,g.advance point rfl rfl rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  refine Stage.segment (first.append second) current (current.same rfl) area ?_
  intro addr m o j
  have frame : ApartBytes u.regs.rsp addr 216 := by rw [h.stack];exact (area.data _ m).2.1
  simp only [List.mem_append,List.mem_singleton] at j
  rcases j with rfl | rfl
  · simp [observe,atStack,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    exact DataApart.load (part_frame frame 208 8 (by decide))
  · simp [observe,atStack,Ea.addr,Ea.offset,Regs.get,Size.bytes,w,Regs.set]
    exact DataApart.load (part_frame frame 152 4 (by decide))

theorem socket_bit_stage (a : Layout s process) (t : Targets s) (h : At s exports u 571)
    (b : PairBounds x y size) (space : SetSpace s process p x y)
    (ptr : u.regs.rax = p) (word : u.regs.rcx = x)
    (mem : u.mem = selected m p x y fdReady timerReady) (zero : u.regs.r14 = 0)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) (heap : BitmapArea watch s process p x y) :
    ∃ tr v, tr.length = 3 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 598 ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = (if fdReady then 1 else 0) ∧
      Stage watch s exports u v l l 3 [] := by
  have test := h.retire a.outside 107 (by decide +kernel) (bitsetAccess .bt) (by decide +kernel)
  obtain ⟨grant,cf⟩ := selected_bit b space h.live ptr word mem
  obtain ⟨kept,regs,pc,_⟩ := bt_effect u h.live grant
  obtain ⟨live,df⟩ := bt_live u h.live grant
  let w := step (bitsetAccess .bt) u
  have f : Pure u w 3 u.regs := ⟨live,df,kept,pc,regs⟩
  have point : At s exports w 574 := f.advance h rfl rfl rfl
  have next := point.retire a.outside 108 (by decide +kernel)
    ⟨.setcc .b (.reg .r14),4⟩ (by decide +kernel)
  have g := set_ready point.live (by rw [f.result,zero]) cf
  obtain ⟨tail,k,branch,post⟩ := (g.advance point rfl rfl rfl).branch a.outside 109
    (by decide +kernel) 18 2 598 (by decide +kernel) (by decide) t.release
  have tailStage := Stage.silent branch (current.same (g.mem.trans f.mem)) area rfl k (by
    obtain ⟨rest,rfl,empty,_⟩ := branch.uncons 109 (g.advance point rfl rfl rfl).site (n := 0) k
    rw [List.eq_nil_of_length_eq_zero empty]
    intro o j
    obtain rfl := List.mem_singleton.mp j
    rw [show instruction 109 = ⟨.jmp (.rel 18),2⟩ by decide +kernel]
    exact ⟨rfl,rfl⟩)
  have lead := Stage.segment (test.append next) current (current.same (g.mem.trans f.mem)) area (by
    intro addr m o j
    simp only [List.mem_append,List.mem_singleton] at j
    rcases j with rfl | rfl
    · have wordAddr := bitmap_word ptr word (Nat.lt_trans b.socket b.limit)
      have fit : 4*(x.toNat/32)+4 ≤ bitmapBytes x y := by
        have := Nat.le_max_left x.toNat y.toNat
        unfold bitmapBytes selectWords
        omega
      have sep := part_frame (heap.data addr m) _ 4 fit
      rw [← wordAddr] at sep
      exact DataApart.load sep
    · exact DataApart.quiet)
  refine ⟨_,_,by simp [k],(test.append next).append branch,post,g.mem.trans f.mem,?_,?_,lead.append tailStage⟩
  · change (setReady w).regs.r13 = _
    rw [g.result,f.result];rfl
  · change (setReady w).regs.r14 = _
    rw [g.result];rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
