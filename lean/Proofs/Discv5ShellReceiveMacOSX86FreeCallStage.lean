import Proofs.Discv5ShellReceiveMacOSX86FreeStub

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


open Cleanup (freeImage freeArgs free_member free_link FreeABI FreeRun)

def freeCheck (s : Cpu) (p : ProcessView) (ptr : Val) (free : FreeABI) : Contract :=
  expects .releaseSet (.release ptr) (sp s-8-16) (s.rip+936) free.abi
    (fun dest reply => Binding.SameReply reply (free.reply p dest.mem))

theorem free_stub_slot (code : Cleanup.Code s.rip (continuation s))
    (e : Cleanup.Point s.rip exports u 927) (stack : u.regs.rsp = sp s-8)
    (current : LoadedAt s u exports l) (a : LoadArea watch s p) (room : NestedArea s)
    {w : Cpu} (same : Binding.SameBytes
      (Binding.overlay (Binding.trim u.regs.rsp l.writes) (freeStub u).mem) w.mem) :
    Binding.SlotMemory s.rip (freeStub u).regs.rsp l.binder (exports freeImage.symbol)
      freeImage w.mem (l.flags freeImage.pointerSlot) := by
  have delta : Cleanup.Changes p (sp s-8) u.mem (freeStub u).mem := by
    rw [← stack,free_stub code e.live e.site]
    exact fun z h => (h.link.read (Cleanup.savedFD u) (s.rip+936)).trans (Cleanup.before_delta p u z h)
  have start := ((current.spilled a delta).trimmed a).lower a room free_member
  have pos : (freeStub u).regs.rsp = sp s-8-16 := by
    rw [free_stub code e.live e.site]
    change u.regs.rsp-8-8 = _
    rw [← stack,BitVec.sub_sub];rfl
  rw [pos]
  rw [stack] at same
  exact start.move (a.stack _ free_member _ (fun lazy => (start.mapping lazy).lazySlot))
    (fun z _ => (same z).symm)

theorem free_links (code : Cleanup.Code s.rip (continuation s))
    (e : Cleanup.Point s.rip exports u 927) (stack : u.regs.rsp = sp s-8) :
    let w := serviceState freeImage exports (freeArgs u)
    (freeStub u).regs.rsp = sp s-8-16 ∧ w.regs.rsp = sp s-8-16 ∧
      Discv5.ShellEndpoint.X86_64.continuation w = s.rip+936 := by
  have pos : (freeStub u).regs.rsp = sp s-8-16 := by
    rw [free_stub code e.live e.site]
    change u.regs.rsp-8-8 = _
    rw [← stack,BitVec.sub_sub];rfl
  refine ⟨pos,pos,?_⟩
  change (freeStub u).mem.readSize .q (freeStub u).regs.rsp = _
  rw [free_stub code e.live e.site]
  exact Discv5.Bucket.X86_64.read_write_word (Cleanup.savedFD u) (u.regs.rsp-8-8) (s.rip+936)

theorem free_call_stage {ptr : Val} {free : FreeABI}
    (code : Cleanup.Code s.rip (continuation s))
    (e : Cleanup.Point s.rip exports u 927) (stack : u.regs.rsp = sp s-8)
    (space : Cleanup.Scratch s.rip p u.regs.rsp)
    (h : FreeRun s.rip (continuation s) exports p (freeArgs u) ptr free xs v)
    (current : LoadedAt s u exports l) (a : LoadArea watch s p) (room : NestedArea s) :
    Stage watch s exports u v l (l.nested s exports freeImage) 9 [freeCheck s p ptr free] := by
  obtain ⟨front,n,frontSafe,lead⟩ := free_lead code e space current a stack
  obtain ⟨live,source,same,mem⟩ := free_stub_overlay code e l.writes
  have ready := free_stub_ready code e space
  have slot := free_stub_slot code e stack current a room (w := freeStub (changeBytes l.writes u)) mem
  have name : serviceAt freeImage.callOffset = some .releaseSet := by decide +kernel
  obtain ⟨run,args,memory,reply⟩ := Binding.SlotMemory.nested_dispatch (exports := exports)
    ready slot name (continuation s) live source same mem
  have after : LoadedAt s v exports (l.nested s exports freeImage) := by
    apply (current.nested a room free_member).spilled a
    rw [← stack,h.returned]
    change Cleanup.Changes p u.regs.rsp u.mem (free.reply p (freeStub u).mem).memory
    rw [free_stub code e.live e.site]
    exact Cleanup.free_delta s.rip p u free
  obtain ⟨pos,rsp,link⟩ := free_links code e stack
  have path := Series.prepend lead run
  have done := Series.prepend lead (reply free.abi (free.reply p (freeStub u).mem))
  have argEq := h.call
  have final := h.returned
  unfold serviceState at argEq final rsp link
  unfold freeStub at done pos path memory
  rw [pos] at path memory done
  rw [stack] at memory done
  rw [show ((beforeService freeImage (freeArgs u)).setRip (exports freeImage.symbol)).mem =
    (beforeService freeImage (freeArgs u)).mem from rfl] at final
  rw [argEq,rsp,link,← final] at done
  have inArg := Binding.stub_arguments (exports freeImage.symbol) (freeStub u) .releaseSet
  refine ⟨rfl,after,_,_,?_,⟨.call ?_ path ⟨args.args.trans (inArg.args.symm.trans h.call),_,rfl,?_⟩ done,?_,?_⟩⟩
  · simp only [List.length_append,n,Binding.route_length]
    split <;> decide
  · unfold Binding.events
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  · refine ⟨rfl,?_⟩
    have support := after.support
    dsimp only [Loader.nested] at support
    let value := free.errno.toBitVec.zeroExtend 64
    have write := Binding.overlay_write _ p.errnoAddress value 4 (freeStub u).mem
      (fun w m => (a.data _ (.inl (support w m))).2.2)
    have result := memory.writeN p.errnoAddress value 4
    unfold freeStub at write
    rw [write] at result
    exact result
  · intro o m
    rcases List.mem_append.mp m with first | memberPath
    · exact frontSafe o first
    have atStub : (freeStub (changeBytes l.writes u)).regs.rsp = sp s-8-16 := same.stack.trans pos
    exact safe_route (fun a₀ ha => a.routes.nested a₀ ha _ free_member) atStub _ memberPath
  · intro ev he
    rcases List.mem_append.mp he with binding | last
    · exact safe_resolve (fun a₀ ha => a.routes.nested a₀ ha _ free_member) _ binding
    obtain rfl := List.mem_singleton.mp last
    exact fun a₀ ha => ⟨a.routes.inner _ ha,fun eq => by contradiction⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
