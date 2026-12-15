import Proofs.Discv5ShellReceiveMacOSX86UnlinkStage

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


open Cleanup (closeImage close_member CloseResult)

def closeCheck (s : Cpu) (p : ProcessView) (fd : UInt32) (link : Val)
    (abi : NativeVolatile) (r : CloseResult) : Contract :=
  expects .closeQueue (.close fd) (sp s-8) link abi
    (fun dest reply => Binding.SameReply reply (r.reply p dest.mem))

theorem close_tail_stage {fd : UInt32} {res : CloseResult}
    (e : Cleanup.Point s.rip exports u 937) (code : Cleanup.Code s.rip (continuation s))
    (stack : u.regs.rsp = sp s-8)
    (h : Cleanup.CloseRun s.rip (continuation s) exports p u fd abi res xs v)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Stage watch s exports u v l (l.advance s exports closeImage) 7
      [closeCheck s p fd (continuation u) abi res] := by
  have stepEq : beforeService closeImage u = u.setRip (rebaseAddress s.rip closeImage.trampoline) := by
    rw [beforeService,import_execution s.rip closeImage u e.live e.site
      (code.target _ close_member),if_pos (by rfl)]
  have ready : Binding.Ready s.rip (exports closeImage.symbol) closeImage (beforeService closeImage u) := by
    rw [stepEq]
    simp only [Cpu.setRip]
    exact ⟨close_member,e.live,e.imports.callable _ close_member,rfl,
      e.imports.trampoline _ close_member,e.imports.pointer _ close_member⟩
  have pos : (beforeService closeImage u).regs.rsp = sp s-8 := by rw [stepEq];exact stack
  have slot : Binding.SlotMemory s.rip (beforeService closeImage u).regs.rsp l.binder
      (exports closeImage.symbol) closeImage (changeBytes l.writes (beforeService closeImage u)).mem
      (l.flags closeImage.pointerSlot) := by
    rw [pos,Binding.edited_memory,stepEq]
    generalize rebaseAddress s.rip closeImage.trampoline = pc
    exact current.table _ close_member
  have after : LoadedAt s v exports (l.advance s exports closeImage) := by
    refine ⟨current.table.after_call (Binding.table_space _ _ area.stack) close_member area.keep ?_,
      current.support.step close_member _ _ (fun lazy => ((current.table _ close_member).mapping lazy).lazySlot)⟩
    rw [h.returned,serviceState,stepEq]
    generalize rebaseAddress s.rip closeImage.trampoline = pc
    generalize exports closeImage.symbol = addr
    exact (Preserves.refl s p u.mem).errno res.errno
  have lead := LinkedRun.changes h.transfer.block (edits := l.writes) (by
    intro d m o ho
    obtain rfl := List.mem_singleton.mp ho
    rw [invocation_access,if_pos (by rfl),e.site]
    have bound := (slot_geometry (importSlot closeImage close_member)).2.1
    obtain ⟨ins,offset⟩ := import_instruction closeImage close_member
    rw [offset,ins] at bound
    exact independent_fetch ((area.code _ (current.support d m)).slice 937 5 bound))
  have name : serviceAt closeImage.callOffset = some .closeQueue := by decide +kernel
  obtain ⟨run,_,args,memory,_,reply⟩ :=
    Binding.SlotMemory.dispatch (exports := exports) ready slot name (continuation s)
      (fun _ eq => by contradiction) (by
        rw [pos]
        exact fun w m => ⟨(area.data _ (.inl (current.support w m))).1,fun eq => by contradiction⟩)
  have path := Series.prepend lead run
  have done := Series.prepend lead (reply abi (res.reply p (serviceState closeImage exports u).mem))
  have argEq := h.call
  have final := h.returned
  have link : Discv5.ShellEndpoint.X86_64.continuation (serviceState closeImage exports u) = continuation u := by
    rw [serviceState,stepEq]
    generalize rebaseAddress s.rip closeImage.trampoline = pc
    generalize exports closeImage.symbol = addr
    rfl
  have mem : (serviceState closeImage exports u).mem = u.mem := by
    rw [serviceState,stepEq]
    generalize rebaseAddress s.rip closeImage.trampoline = pc
    generalize exports closeImage.symbol = addr
    rfl
  have rsp : (serviceState closeImage exports u).regs.rsp = sp s-8 := pos
  unfold serviceState at argEq final link mem rsp done
  rw [pos] at path memory done
  rw [mem] at memory
  rw [argEq,rsp,link,← final,mem] at done
  refine ⟨rfl,after,_,_,?_,⟨.call ?_ path ⟨args.args.trans h.call,_,rfl,?_⟩ done,?_,?_⟩⟩
  · simp only [List.length_append,List.length_cons,List.length_nil,Binding.route_length]
    split <;> decide
  · unfold Binding.events
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  · refine ⟨rfl,?_⟩
    have supported := after.support
    dsimp only [Loader.advance] at supported
    let value := res.errno.toBitVec.zeroExtend 64
    have write := Binding.overlay_write _ p.errnoAddress value 4 u.mem
      (fun w m => (area.data _ (.inl (supported w m))).2.2)
    have result := memory.writeN p.errnoAddress value 4
    rw [write] at result
    exact result
  · intro o m
    rcases List.mem_append.mp m with first | memberPath
    · obtain rfl := List.mem_singleton.mp first
      rw [invocation_access,if_pos (by rfl),e.site]
      exact fun a ha => independent_fetch ((area.guardCode _ ha).slice 937 5 (by decide +kernel))
    have atStub : (changeBytes l.writes (beforeService closeImage u)).regs.rsp = sp s-8 := by
      exact ByteEdits.preserve (put := patch) (P := fun v : Cpu => v.regs.rsp = sp s-8)
        pos (fun _ eq _ _ => eq)
    exact safe_route (fun a₀ ha => area.routes.ordinary a₀ ha _ close_member) atStub _ memberPath
  · intro ev he
    rcases List.mem_append.mp he with binding | last
    · exact safe_resolve (fun a₀ ha => area.routes.ordinary a₀ ha _ close_member) _ binding
    obtain rfl := List.mem_singleton.mp last
    exact fun a₀ ha => ⟨area.routes.link _ ha,fun eq => by contradiction⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
