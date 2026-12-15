import Proofs.Discv5ShellReceiveMacOSArm64RestoreStage
import Proofs.Discv5ShellReceiveMacOSArm64UnlinkStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Cleanup (closeImage CloseResult)

def closeCheck (c : Context) (fd : UInt32) (link : Address) (abi : ABICompletion)
    (r : CloseResult) : Contract :=
  expects (.common .closeQueue) (.common (.close fd)) c.sp link abi
    (fun dest reply => reply = r.reply c dest)

theorem close_tail_stage {fd : UInt32} {res : CloseResult}
    (e : Cleanup.Entry c s) (pc : s.pc = sitePC c.base 231) (stack : s.sp = c.sp)
    (h : Cleanup.CloseRun c s fd abi (res.reply c s) tr t)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    Stage watch c s t l (l.advance c closeImage) 12 [closeCheck c fd (s.readReg64 .lr) abi res] := by
  have member : closeImage ∈ armImages := List.getElem_mem (by decide : 21 < armImages.length)
  have ready := invocation_ready member e.imports e.slide
    (show s.pc = c.base + BitVec.ofNat 64 closeImage.callOffset from pc) e.live
  obtain ⟨_,_,_,_,_,sp0,mem0,_⟩ := invocation_transfer member e.image e.imports e.slide
    (show s.pc = c.base + BitVec.ofNat 64 closeImage.callOffset from pc) e.live
    (pc ▸ e.outside ⟨231,by decide⟩)
  have sp : (Cleanup.closeAPI c s).sp = c.sp := by unfold Cleanup.closeAPI Cleanup.jump; exact sp0.trans stack
  have mApi : (Cleanup.closeAPI c s).mem = s.mem := by unfold Cleanup.closeAPI Cleanup.jump; exact mem0
  unfold Cleanup.closeAPI at sp mApi
  have aux (i : Image (BitVec 32)) (u : State) :
      (atPlatform i c.exports u).sp = u.sp ∧ (atPlatform i c.exports u).mem = u.mem := ⟨rfl,rfl⟩
  have pos := (aux closeImage (Cleanup.jump c s)).1.symm.trans sp
  have mem := (aux closeImage (Cleanup.jump c s)).2.symm.trans mApi
  have slot : Binding.SlotMemory (c.base-Linked.base) (Cleanup.jump c s).sp l.binder
      (c.exports closeImage.symbol) closeImage (changeBytes l.writes (Cleanup.jump c s))
      (l.flags closeImage.pointerSlot) := by
    rw [pos]
    exact (current.table _ member).same (by rw [Binding.edited_memory,Binding.edited_memory,mem])
  have after : LoadedAt c t (l.advance c closeImage) := by
    refine ⟨current.table.after_call (Binding.table_space _ _ area.stack) member area.keep ?_,
      current.support.step member _ _ (fun lazy => ((current.table _ member).mapping lazy).lazySlot)⟩
    rw [h.resume]
    change Changes _ s.mem (s.mem.write32 c.process.errnoAddress res.errno)
    exact (Changes.refl _ _).word _ (fun j hj => .inr ⟨j,hj,rfl⟩)
  have lead := LinkedRun.changes h.transfer.block (edits := l.writes) (by
    intro d m o ho
    obtain rfl := List.mem_singleton.mp ho
    rw [invocation_no_data,pc]
    exact ⟨area.code _ (current.support d m) ⟨231,by decide⟩,by simp,by simp⟩)
  have name : serviceAt closeImage.callOffset = some (.common .closeQueue) := by decide +kernel
  obtain ⟨run,_,args,memory,_,reply⟩ :=
    Binding.SlotMemory.dispatch (s := Cleanup.jump c s) (exports := c.exports) ready slot name c.stop
  have path := Series.prepend lead run
  have done := Series.prepend lead (reply abi (res.reply c s))
  have argEq := h.argument
  have lr := h.link
  unfold Cleanup.closeAPI at argEq lr
  rw [pos] at path memory done
  rw [mApi] at memory
  rw [argEq,sp,Discv5.ShellEndpoint.ARM64.continuation,lr] at done
  have final := h.resume
  unfold Cleanup.closeAPI at final
  rw [← final] at done
  refine ⟨rfl,after,_,_,?_,⟨.call ?_ path ⟨(args.args _).trans h.argument,_,rfl,?_⟩ done,?_,?_⟩⟩
  · simp only [List.length_append,List.length_cons,List.length_nil,Binding.route_length]
    split <;> decide
  · unfold Binding.events
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  · dsimp only [CloseResult.reply]
    have support := after.support
    dsimp only [Loader.advance] at support
    rw [memory,Binding.overlay_dword _ _ _ _ (fun w m => (area.data _ (.inl (support w m))).2)]
    rfl
  · intro o m
    rcases List.mem_cons.mp m with rfl | memberPath
    · rw [invocation_no_data,pc]
      exact fun a ha => ⟨area.guardCode _ ha ⟨231,by decide⟩,by simp,by simp⟩
    have atStub : (changeBytes l.writes (Cleanup.jump c s)).sp = c.sp :=
      ByteEdits.preserve (put := patch) (P := fun v : State => v.sp = c.sp)
        pos (fun _ eq _ _ => eq)
    exact safe_route (fun a₀ ha => area.routes.ordinary a₀ ha _ member) atStub _ memberPath
  · intro ev he
    rcases List.mem_append.mp he with binding | last
    · exact safe_resolve (fun a₀ ha => area.routes.ordinary a₀ ha _ member) _ binding
    obtain rfl := List.mem_singleton.mp last
    exact fun _ _ => trivial

end Timer

end Discv5.ShellReceive.MacOS.ARM64
