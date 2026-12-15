import Proofs.Discv5ShellReceiveMacOSX86PairCut
import Proofs.Discv5ShellReceiveMacOSX86SelectAllocate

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

def allocateMaskCheck (s : Cpu) (p : ProcessView) (old : CancelState) (abi : NativeVolatile) : Contract :=
  expects .cancellationState (.cancelState 0 0) (sp s-8) (s.rip+438) abi
    (fun dest reply => Binding.SameReply reply (setCancelReturn p dest.mem 0 (cancelWord old)))

theorem allocate_mask_stage (a : Layout s process) (h : At s exports u 429)
    (held : Held s process old q bitmap u.mem) (abi : NativeVolatile)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, DisableSet s u exports process old abi tr v ∧ tr.length = 4 ∧ At s exports v 438 ∧
      Held s process old q bitmap v.mem ∧ v.mem = pushed s 433 u.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      Stage watch s exports u v l (l.advance s exports Site.disableAllocate.image) 9
        [allocateMaskCheck s process old abi] := by
  have first := h.retire a.outside 76 (by decide +kernel)
    ⟨.bin .xor .d (.reg .rdi) (.reg .rdi),2⟩ (by decide +kernel)
  have f := clear_reg h.live .rdi 2
  have x : At s exports (clearReg u .rdi 2) 431 := f.advance h rfl rfl rfl
  have second := x.retire a.outside 77 (by decide +kernel)
    ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩ (by decide +kernel)
  let w := clearReg (clearReg u .rdi 2) .rsi 2
  have g := clear_reg x.live .rsi 2
  have point : At s exports w 433 := g.advance x rfl rfl rfl
  have args : stackRequest .cancellationState w = .cancelState 0 0 := by
    simp only [w,stackRequest,request,g.result,f.result];rfl
  obtain ⟨tail,v,call,k,post⟩ := invoke point a Site.disableAllocate _ args abi
    (setCancelReturn process (pushed s 433 w.mem) 0 (cancelWord old)) (pushed_frame s 433 w.mem process)
  have mem : v.mem = pushed s 433 u.mem :=
    post.memory.trans (congrArg (pushed s 433) (g.mem.trans f.mem))
  have lead : Stage watch s exports u w l l 2 [] := by
    apply Stage.silent (first.append second) current area (g.mem.trans f.mem) rfl
    intro o m
    simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩
  have last := Invocation.cancel_visit (old := old) (ptr := 0) (mode := 0)
    call point a lead.loaded area (.inl rfl)
  refine ⟨_,v,⟨_,w,tail,rfl,first.append second,call⟩,by simp [k],post.active,?_,mem,?_,?_,lead.append last.stage⟩
  · rw [mem];exact held.keep ((QueueFrame.refl _ _ _).push a 433)
  · rw [post.error,show w.regs = _ from g.result,f.result];rfl
  · rw [post.ready,show w.regs = _ from g.result,f.result];rfl


theorem allocate_data {a : Val} (live : u.ms = none) (frame : ApartBytes u.regs.rsp a 216)
    (i : Fin allocateSelect.length) :
    DataApart a (observe (prefixState u allocateSelect i.val) allocateSelect[i.val]) := by
  rcases i with ⟨n,fit⟩
  change n < 7 at fit
  have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases slots with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [prefixState,allocateSelect,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil]
    simp [observe,step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cpu.writeOperand,atStack,
      wellFormed2,Operand.isMem,Ea.addr,Ea.offset,Regs.get,Size.bytes,Flags.shiftCount]
  · exact DataApart.load (part_frame frame 152 4 (by decide))
  · exact DataApart.load (part_frame frame 160 4 (by decide))
  · exact DataApart.load (part_frame frame 160 4 (by decide))
  all_goals exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.X86_64
