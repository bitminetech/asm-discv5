import Proofs.Discv5ShellReceiveMacOSArm64SelectRouteStage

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

variable {origin due : Nat} {result : SelectCompletion due origin}

def Loader.selected (l : Loader) (c : Context) :=
  (l.prepared c).advance c Service.selectWait.image

def selectChecks (c : Context) (old : CancelState) (abi : SelectABI)
    (p : Address) (x y : BitVec 32) (out : SelectOutput result) :=
  prepareChecks c old abi p x y ++ [selectCheck c p x y abi.wait out]

theorem select_run_stage (a : Area c) (point : WritePoint c s 97)
    (space : SetSpace c s.mem p x y) (socket : socketFD c s = x) (queue : queueFD c s = y)
    (first : s.mem.canRead (c.sp+200) 4 = true) (release : ReleaseSpace c s.mem old q)
    (clear : s.readReg64 (.gpr 22) = 0) {limit : Nat} (bounds : PairBounds x y limit)
    (abi : SelectABI) (r : SelectCompletion due origin) (out : SelectOutput r)
    (current : LoadedAt c s l) (load : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    ∃ tr t, SelectRun c s old abi p x y r out tr t ∧ tr.length ≤ 55 ∧
      AfterSelect c s t p x y ∧ SelectRoute c t r ∧
      Stage watch c s t l (l.selected c) 87 (selectChecks c old abi p x y out) := by
  obtain ⟨front,u,path,n,pre,lead⟩ :=
    to_select_stage a point space socket queue first release abi current load heap
  obtain ⟨stub,v,k,call,post⟩ :=
    invoke Service.selectWait pre.live pre.site _ pre.args abi.wait (waitReply c u p x y r out)
  have area := space.keep pre.delta
  have live := pre.live.post post (select_loans a area pre.live r)
  have mem : v.mem = selectedMem c u.mem p x y r := post.memory
  have d : Changes (setWrites c p x y) s.mem v.mem := by
    rw [mem]; exact pre.delta.trans (select_delta ..)
  have pointer : v.mem.read64 (c.sp+264) = p := by
    rw [mem,select_pointer a area r,pre.pointer]
  have access : AccessSet c v p x y :=
    ⟨space.keep d,d.readable _ _ release.close.bitmap,pointer,d.readable _ _ first,
      (set_frame32 a space d 200 (by decide)).trans socket,bounds.distinct⟩
  have native := call.select_stage pre.live pre.image area lead.loaded load heap
  obtain ⟨tail,t,j,run,active,frame,err,route,last⟩ :=
    select_route_stage live post.pc (post.ready.trans (pre.ready.trans clear)) access r out post.value mem
      native.loaded load heap
  have effect : Changes (setWrites c p x y) s.mem t.mem := by rw [frame.memory]; exact d
  refine ⟨_,t,⟨front,u,stub,v,tail,rfl,path,pre.image,call,run⟩,?_,
    ⟨active,(pre.kept.trans post.args).trans frame.args,set_saved a point.active active space effect,
      by rw [frame.memory,pointer],effect,err.trans (post.error.trans pre.err)⟩,route,
    (lead.append native).append last⟩
  simp only [List.length_append,List.length_singleton]; omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
