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

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

def restoreCheck (s : Cpu) (p : ProcessView) (pc : Nat) (old : CancelState)
    (abi : NativeVolatile) : Contract :=
  expects .cancellationState (.cancelState (cancelWord old) 0)
    (sp s-8) (s.rip+BitVec.ofNat 64 (pc+14)) abi
    (fun dest reply => Binding.SameReply reply (setCancelReturn p dest.mem 0 (cancelWord .disabled)))

theorem restore_lead (h : At s exports u pc) (r : RestoreAt pc)
    (path : Segment s.rip (continuation s) u xs v) (len : xs.length = 2)
    (mem : v.mem = u.mem) (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Stage watch s exports u v l l 2 [] := by
  rw [← len]
  apply Stage.segment path current (current.same mem) area
  have pos : u.rip = pcAt s.rip r.first := by rw [pcAt,r.firstPC];exact h.site
  have next : (step (instruction r.first) u).rip = pcAt s.rip r.second := by
    rw [r.load,stack_load32 _ _ _ _ h.live,pcAt,r.secondPC]
    change u.rip + 7 = _
    rw [h.site,BitVec.ofNat_add,BitVec.add_assoc];rfl
  rw [path.two r.first r.second pos next len,r.load,r.clear]
  intro addr allowed o ho
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl
  · change DataApart addr _
    simp [observe,atStack,Ea.addr,Ea.offset,Regs.get,h.stack,Size.bytes]
    exact DataApart.load (part_frame (area.data _ allowed).2.1 168 4 (by decide))
  · exact DataApart.quiet

variable {old : CancelState} {process : ProcessView}

theorem restore_stage (h : At s exports u pc) (a : Layout s process)
    (r : RestoreAt pc) (saved : SavedMode s old u.mem) (abi : NativeVolatile)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, RestoreRun s u exports process r old abi tr v ∧ tr.length = 4 ∧ At s exports v (pc+14) ∧
      v.mem = pushed s (pc+9) u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      v.regs.r15 = u.regs.r15 ∧
      Stage watch s exports u v l (l.advance s exports r.site.image) 9 [restoreCheck s process pc old abi] := by
  obtain ⟨front,w,k,init,point,mem,err,ready,tick,args⟩ := restore_setup h a r saved
  obtain ⟨tail,v,call,n,post⟩ := invoke point a r.site _ args abi (modeReply s w pc process)
    (pushed_frame s (pc+9) w.mem process)
  have lead := restore_lead h r init k mem current area
  have resumed := Invocation.cancel_visit (old := .disabled) (ptr := 0) (mode := cancelWord old)
    call point a lead.loaded area (.inl rfl)
  exact ⟨_,v,⟨front,w,tail,rfl,init,call⟩,by simp [k,n],post.active,
    post.memory.trans (congrArg (pushed s (pc+9)) mem),post.error.trans err,
    post.ready.trans ready,post.tick.trans tick,lead.append resumed.stage⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
