import Proofs.Discv5ShellReceiveMacOSArm64BitmapStoreStage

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


open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Zero.ARM64 (fill)
variable {p : Address} {x y : BitVec 32} {old : CancelState} {q : Queue}

theorem attach_stage (a : Area c) (point : WritePoint c s 109) (ptr : s.readReg64 .x0 = p)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ tr t, tr.length = 2 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base 111 ∧ Kept s t ∧ t.mem = s.mem.write64 (c.sp+264) p ∧
      t.readReg64 (.gpr 11) = p ∧ t.readReg32 (.gpr 24) = s.readReg32 (.gpr 24) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      Stage watch c s t l l 2 [] := by
  have h := point.active
  have e : (linkedProgram c.base).evalInst (.str .X64 .x0 (.Offset .sp 264)) s =
      (s.setMem (s.mem.write64 (c.sp+264) p)).advancePC := by
    rw [← h.stack,← ptr]
    exact localStore c.base s .X64 .x0 264 h.aligned (point.grant 264 8 (by decide))
  have first := h.step point.pc (.str .X64 .x0 (.Offset .sp 264)) (by decide) (by decide +kernel)
  rw [e] at first
  let v := (s.setMem (s.mem.write64 (c.sp+264) p)).advancePC
  have access : Access c s.mem := ⟨h.loans,point.write⟩
  have live : Active c v := h.replace rfl (Kept.of_regs rfl) h.live
    (access.store p (a.frame.subspan 264 8 (by decide))).loans
  have site : v.pc = sitePC c.base 110 := advance point.pc
  have second := live.step site keepPointer (by decide) (by decide +kernel)
  rw [copy_pointer,show v.readReg64 .x0 = p from ptr] at second
  let t := (v.writeReg64 (.gpr 11) p).advancePC
  have f : Frame v t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,t,rfl,first.append second,live.keep f live.live,advance site,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,?_⟩
  have change : Changes (localWrite c) s.mem t.mem :=
    quad (Changes.refl _ s.mem) p (p := c.sp+264) ((local_stack c).part 264 8 (by decide))
  refine Stage.segment (first.append second) current (current.frame area change) area ?_
  intro addr m o j
  have frame : Apart addr s.sp 272 := by rw [h.stack];exact (area.data _ m).1
  simp only [List.mem_append,List.mem_singleton] at j
  rcases j with rfl | rfl
  · exact DataApart.store (frame.subspan 264 8 (by decide))
  · exact DataApart.quiet

theorem insert_bits_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 111)
    (space : SetSpace c s.mem p x y) (ptr : s.readReg64 (.gpr 11) = p)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true)
    (socket : s.mem.read32 (c.sp+200) = x) (queue : s.mem.read32 (c.sp+208) = y)
    (current : LoadedAt c s l) (area : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    ∃ tr t, tr.length = 12 ∧ Segment c.base c.stop s tr t ∧ t.pc = sitePC c.base 123 ∧
      SetStep c s t p x y ∧ t.mem = setBits s.mem p x.toNat y.toNat ∧
      Stage watch c s t l l 12 [] := by
  obtain ⟨front,v,n,path,site,d,mem,lead⟩ :=
    store_socket_stage h pc space ptr first socket current area heap
  have fd := (set_frame32 a space (bitmap_change c d.delta) 208 (by decide)).trans queue
  obtain ⟨tail,t,k,run,dest,f,writes,tailStage⟩ := store_queue_stage d.live site (space.keep d.delta)
    (d.pointer.trans ptr) (d.delta.readable _ _ second) fd lead.loaded area heap
  refine ⟨_,t,by simp [n,k],path.append run,dest,d.trans f,?_,lead.append tailStage⟩
  rw [writes,mem]; rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
