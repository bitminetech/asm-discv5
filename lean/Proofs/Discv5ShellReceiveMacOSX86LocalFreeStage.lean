import Proofs.Discv5ShellReceiveMacOSX86FreeCloseStage
import Proofs.Discv5ShellReceiveMacOSX86FreeSpace

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}

variable {fd : Val} {bytes : Nat → BitVec 8}

variable {result : SelectCompletion due origin} {fdReady timerReady : Bool}


variable {l : Loader}

theorem buffer_call_stage (a : Layout s process) (t : CleanupTargets s) (area : FreeSpace s process)
    (h : At s exports u 635) (d : Detached s process old q p u.mem) (nonzero : p ≠ 0)
    (arg : u.regs.rdi = sp s+160) (free : Cleanup.FreeABI) (abi : ReleaseABI)
    (current : LoadedAt s u exports l) (load : LoadArea watch s process) (room : NestedArea s) :
    ∃ tr v, BufferCall s u exports process q p free abi tr v ∧ tr.length = 12 ∧
      At s exports v 640 ∧ Detached s process old q p v.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      Stage watch s exports u v l ((l.nested s exports Cleanup.freeImage).advance s exports Cleanup.closeImage) 22
        [freeCheck s process p free,closeCheck s process q.fd.toUInt32 (s.rip+640) abi.close abi.result] := by
  obtain ⟨pre,k,run,point,ptr,fd,ret,mem⟩ := cleanup_child a t h d arg
  have top : (cleanupChild s u).regs.rsp = sp s-8 := congrArg (fun z => z-8) h.stack
  have scratch : Cleanup.Scratch s.rip process (cleanupChild s u).regs.rsp := by
    rw [top];exact free_space a area
  have lead : Stage watch s exports u (cleanupChild s u) l l 1 [] := by
    rw [← k]
    apply Stage.segment run current (current.frame load (by rw [mem];exact pushed_frame _ _ _ _)) load
    obtain ⟨rest,rfl,zero,_⟩ := run.uncons 122 h.site (n := 0) k
    have ins : instruction 122 = ⟨.call (.rel 276),5⟩ := by decide +kernel
    rw [List.eq_nil_of_length_eq_zero zero,ins]
    intro addr m o ho
    obtain rfl := List.mem_singleton.mp ho
    change DataApart addr _
    have away := (load.data _ m).1
    rw [← (show u.regs.rsp = sp s from h.stack)] at away
    exact DataApart.store away
  obtain ⟨tail,v,body,n,post,write,last⟩ :=
    Cleanup.free_close_stage point ⟨a.outside,t.close,a.target⟩ scratch ptr nonzero fd free abi.close abi.result
      (parcel_frame load arg) top lead.loaded load room
  have link : continuation (cleanupChild s u) = s.rip+640 := ret
  rw [link] at last
  rw [top,mem] at write
  have delta := free_frame a area write
  have frame := (pushed_frame s 635 u.mem process).trans delta.outside
  have stack : v.regs.rsp = u.regs.rsp := post.stack.trans (BitVec.sub_add_cancel _ _)
  have ctx := preserved_context a h.toContext frame post.live post.df stack post.bx post.event
  exact ⟨_,v,⟨pre,tail,rfl,run,body⟩,by simp [k,n],⟨ctx,post.pc.trans ret⟩,
    (d.keep ((QueueFrame.refl _ _ _).push a 635)).keep delta.queue,post.error,post.ready,lead.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
