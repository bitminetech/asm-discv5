import Proofs.Discv5ShellReceiveMacOSX86FreeCallStage
import Proofs.Discv5ShellReceiveMacOSX86FreeClose
import Proofs.Discv5ShellReceiveMacOSX86InstallStage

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


namespace Cleanup

open Timer
variable {process : ProcessView} {bitmap : Val} {l : Loader}

theorem free_body_stage (a : Code s.rip (continuation s)) (h : Point s.rip exports u 927)
    (scratch : Scratch s.rip process u.regs.rsp) (ptr : u.regs.rax = bitmap) (abi : FreeABI)
    (pos : u.regs.rsp = sp s-8) (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (room : NestedArea s) :
    ∃ tr v, FreeBody s.rip (continuation s) exports process u bitmap abi tr v ∧ tr.length = 5 ∧
      Point s.rip exports v 937 ∧ Saved u v ∧ v.regs.rsp = u.regs.rsp ∧
      descriptor v = descriptor u ∧ v.mem = afterFree s.rip process u abi ∧
      v.mem.readSize .q v.regs.rsp = u.mem.readSize .q u.regs.rsp ∧
      Stage watch s exports u v l (l.nested s exports freeImage) 10 [freeCheck s process bitmap abi] := by
  obtain ⟨front,n,run,point⟩ := free_args a h scratch
  obtain ⟨call,w,body,k,save,live,dest,stack,write⟩ := free_call a point scratch.disjoint process abi
  have mem : w.mem = afterFree s.rip process u abi := write
  have changed : Changes process u.regs.rsp u.mem w.mem := by rw [mem];exact free_delta _ _ _ _
  have post : Point s.rip exports w 936 := h.after scratch changed live dest
  have pop := post.retire a 195 (by decide +kernel) ⟨.pop .q (.reg .rdi),1⟩ (by decide +kernel)
  rw [pop_fd w live] at pop
  obtain ⟨word,link⟩ := recover scratch abi
  have sptr : w.regs.rsp = u.regs.rsp-8 := stack
  have back : (popped w).regs.rsp = u.regs.rsp := by
    change w.regs.rsp+8 = _
    rw [sptr,BitVec.sub_add_cancel]
  have arg : (popped w).regs.rdi = u.regs.rdi := by
    change w.mem.readSize .q w.regs.rsp = _
    rw [mem,sptr,word]
  have endAt : (popped w).rip = s.rip+937 := by
    change w.rip+1 = _
    rw [dest,BitVec.add_assoc];rfl
  rw [show (freeArgs u).regs.rdi = bitmap from ptr] at body
  have first := free_call_stage a h pos scratch body current area room
  have last := LinkedRun.changes pop.block (edits := (l.nested s exports freeImage).writes) (by
    intro z m o ho
    obtain rfl := List.mem_singleton.mp ho
    change Independent z.1 ⟨w.rip,1,some (w.regs.rsp,8),none⟩
    rw [dest,sptr,pos]
    exact independent_read ((area.code _ (first.loaded.support z m)).slice 936 1 (by decide +kernel))
      (area.nested_clear l exports free_member
        (fun lazy => ((current.table _ free_member).mapping lazy).lazySlot) z m).2)
  refine ⟨_,popped w,⟨front,call,_,w,rfl,run,body,pop⟩,by simp [n,k],
    ⟨live,post.image,post.imports,endAt⟩,?_,back,by rw [descriptor,arg];rfl,mem,?_,?_⟩
  · exact ⟨save.bx,save.bp,save.event,save.error,save.ready,save.tick,save.df⟩
  · rw [back,show (popped w).mem = _ from mem,link]

  obtain ⟨ys,es,len,steps⟩ := first.path
  refine ⟨rfl,first.loaded.same rfl,_,_,?_,.join steps (.block last ?_)⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  intro o ho d hd
  obtain rfl := List.mem_singleton.mp ho
  change Independent d ⟨w.rip,1,some (w.regs.rsp,8),none⟩
  rw [dest,sptr,pos]
  exact independent_read ((area.guardCode _ hd).slice 936 1 (by decide +kernel))
    (area.routes.ordinary _ hd _ free_member).index

end Cleanup

end Discv5.ShellReceive.MacOS.X86_64
