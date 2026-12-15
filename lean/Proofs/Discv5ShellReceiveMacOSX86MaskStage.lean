import Proofs.Discv5ShellReceiveMacOSX86LookupStage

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


variable {process : ProcessView} {q : Queue} {old : CancelState} {bitmap : Val}

def maskCheck (s : Cpu) (p : ProcessView) (old : CancelState) (abi : NativeVolatile) : Contract :=
  expects .cancellationState (.cancelState 0 0) (sp s-8) (s.rip+607) abi
    (fun dest reply => Binding.SameReply reply (setCancelReturn p dest.mem 0 (cancelWord old)))

theorem mask_stage (a : Layout s process) (h : At s exports u 598)
    (held : Held s process old q bitmap u.mem) (abi : NativeVolatile)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, MaskRun s u exports process old abi tr v ∧ tr.length = 4 ∧ At s exports v 607 ∧
      Held s process old q bitmap v.mem ∧ v.mem = pushed s 602 u.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      Stage watch s exports u v l (l.advance s exports Site.disableRelease.image) 9
        [maskCheck s process old abi] := by
  have first := h.retire a.outside 115 (by decide +kernel)
    ⟨.bin .xor .d (.reg .rdi) (.reg .rdi),2⟩ (by decide +kernel)
  have f := clear_reg h.live .rdi 2
  have x : At s exports (clearReg u .rdi 2) 600 := f.advance h rfl rfl rfl
  have second := x.retire a.outside 116 (by decide +kernel)
    ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩ (by decide +kernel)
  let w := clearReg (clearReg u .rdi 2) .rsi 2
  have g := clear_reg x.live .rsi 2
  have point : At s exports w 602 := g.advance x rfl rfl rfl
  have args : stackRequest .cancellationState w = .cancelState 0 0 := by
    simp only [w,stackRequest,request,g.result,f.result];rfl
  obtain ⟨tail,v,call,k,post⟩ := invoke point a Site.disableRelease _ args abi
    (setCancelReturn process (pushed s 602 w.mem) 0 (cancelWord old)) (pushed_frame s 602 w.mem process)
  have mem : v.mem = pushed s 602 u.mem :=
    post.memory.trans (congrArg (pushed s 602) (g.mem.trans f.mem))
  have lead : Stage watch s exports u w l l 2 [] := by
    apply Stage.silent (first.append second) current area (g.mem.trans f.mem) rfl
    intro o m
    simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩
  have last := Invocation.cancel_visit (old := old) (ptr := 0) (mode := 0)
    call point a lead.loaded area (.inl rfl)
  refine ⟨_,v,⟨_,w,tail,rfl,first.append second,call⟩,by simp [k],post.active,?_,mem,?_,?_,lead.append last.stage⟩
  · rw [mem];exact held.keep ((QueueFrame.refl _ _ _).push a 602)
  · rw [post.error,show w.regs = _ from g.result,f.result];rfl
  · rw [post.ready,show w.regs = _ from g.result,f.result];rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
