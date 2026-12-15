import Proofs.Discv5ShellReceiveMacOSArm64InsertStage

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

open Discv5.Bucket.ARM64 (read64_write64)

theorem set_run_stage (a : Area c) (point : WritePoint c s 97)
    (space : SetSpace c s.mem p x y) (socket : socketFD c s = x) (queue : queueFD c s = y)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true)
    (old : CancelState) (abi : SetABI) (current : LoadedAt c s l)
    (load : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    ∃ trace t, SetRun c s old abi p trace t ∧ trace.length = 32 ∧ PreparedSet c s t p x y ∧
      Stage watch c s t l (l.allocating c) 48 (setAllocationChecks c old abi p x y) := by
  obtain ⟨front,v,path,n,live,kept,mem,val,high,ready,err,lead⟩ :=
    got_set_stage point space socket queue first second old abi current load heap
  have changed : Changes (Within p (bitmapBytes x y)) s.mem v.mem := by
    rw [mem]; exact zero_changes ..
  obtain ⟨mid,w,k,run,awake,atMask,args,copy,ptr,reg,flags,code,middle⟩ :=
    attach_stage a live val lead.loaded load
  have init : Changes (setWrites c p x y) s.mem w.mem := by
    rw [copy]; exact (bitmap_change c changed).trans (pointer_change ..)
  have one := (set_frame32 a space init 200 (by decide)).trans socket
  have two := (set_frame32 a space init 208 (by decide)).trans queue
  have area := space.keep init
  obtain ⟨tail,t,j,body,dest,f,writes,last⟩ := insert_bits_stage a awake atMask area ptr
    (init.readable _ _ first) (init.readable _ _ second) one two middle.loaded load heap
  refine ⟨_,t,⟨front,v,_,rfl,path,run.append body⟩,by simp [n,k,j],
    ⟨f.live,dest,(kept.trans args).trans f.kept,f.ready.trans (flags.trans ready),
    f.err.trans (code.trans err),f.high.trans (reg.trans high),?_,?_,
    init.trans (bitmap_change c f.delta)⟩,(lead.append middle).append last⟩
  · refine (heap_stack area f.delta 264 (by decide)).trans ?_
    rw [copy]; exact read64_write64 _ _ _
  · rw [writes,copy,mem]
    exact set_image _ _ _ _ (bitmap_limit x y) (attached_zero space)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
