import Proofs.Discv5ShellReceiveMacOSArm64SelectRoute

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Discv5.ShellReceive.MacOS.X86_64 (selectByte)

def SelectRun (c : Context) (s : State) (old : CancelState) (abi : SelectABI) (p : Address)
    (x y : BitVec 32) (r : SelectCompletion due origin) (out : SelectOutput r)
    (tr : List Observation) (t : State) :=
  ∃ front u stub v tail, tr = front ++ [observe (invocationInstruction Service.selectWait.image) u] ++
    stub ++ tail ∧ ToSelect c s old abi p front u ∧ SetImage u.mem p x.toNat y.toNat ∧
    Invocation c Service.selectWait u (waitSet p x y) abi.wait (waitReply c u p x y r out) stub v ∧
    Segment c.base c.stop v tail t

structure AfterSelect (c : Context) (s t : State) (p : Address) (x y : BitVec 32) : Prop where
  live : Active c t
  kept : Kept s t
  saved : SavedFrame s t
  pointer : t.mem.read64 (c.sp+264) = p
  delta : Changes (setWrites c p x y) s.mem t.mem
  err : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)

theorem select_run (a : Area c) (point : WritePoint c s 97)
    (space : SetSpace c s.mem p x y) (socket : socketFD c s = x) (queue : queueFD c s = y)
    (first : s.mem.canRead (c.sp+200) 4 = true) (release : ReleaseSpace c s.mem old q)
    (clear : s.readReg64 (.gpr 22) = 0) {limit : Nat} (bounds : PairBounds x y limit)
    (abi : SelectABI) (r : SelectCompletion due origin) (out : SelectOutput r) :
    ∃ tr t, SelectRun c s old abi p x y r out tr t ∧ tr.length ≤ 55 ∧
      AfterSelect c s t p x y ∧ SelectRoute c t r := by
  obtain ⟨front,u,path,n,pre⟩ := to_select a point space socket queue first release abi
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
  obtain ⟨tail,t,j,run,active,frame,err,route⟩ :=
    select_route live post.pc (post.ready.trans (pre.ready.trans clear)) access r out post.value mem
  have effect : Changes (setWrites c p x y) s.mem t.mem := by rw [frame.memory]; exact d
  refine ⟨_,t,⟨front,u,stub,v,tail,rfl,path,pre.image,call,run⟩,?_,
    ⟨active,(pre.kept.trans post.args).trans frame.args,set_saved a point.active active space effect,
      by rw [frame.memory,pointer],effect,err.trans (post.error.trans pre.err)⟩,route⟩
  simp only [List.length_append,List.length_singleton]; omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
