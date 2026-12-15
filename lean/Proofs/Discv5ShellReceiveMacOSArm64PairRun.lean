import Proofs.Discv5ShellReceiveMacOSArm64PairLayout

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

def PairRun (c : Context) (s : State) (r : PairPollResult due origin) (out : PairOutput r)
    (abi : ABICompletion) (trace : List Observation) (t : State) :=
  ∃ front stub tail u v,
    trace = front ++ [observe (invocationInstruction Service.pairPoll.image) u] ++ stub ++ tail ∧
    Segment c.base c.stop s front u ∧
    PollArray c.sp (pollSocket s) (s.mem.read32 (c.sp+208)) u.mem ∧
    Invocation c Service.pairPoll u (.common (.poll (c.sp+200) 2 0xffffffff)) abi
      (pairReply c u r out) stub v ∧ Segment c.base c.stop v tail t ∧
    t.mem = pairMemory c u.mem r

theorem pair_run (a : Area c) (x : WritePoint c s 82)
    (fd : s.mem.canRead (s.readReg64 (.gpr 19)) 8 = true)
    (read : s.mem.canRead c.sp 272 = true)
    (zero : s.readReg64 (.gpr 22) = 0) (clean : s.readReg64 (.gpr 23) = 0)
    (r : PairPollResult due origin) (out : PairOutput r) (abi : ABICompletion) :
    ∃ tr t, PairRun c s r out abi tr t ∧ tr.length ≤ 18 ∧ Active c t ∧
      SavedFrame s t ∧ Kept s t ∧ PairRoute c t r ∧ t.readReg64 (.gpr 23) = 0 ∧
      Changes (working c) s.mem t.mem := by
  obtain ⟨front,n,init,y,k,mem,f,g,args⟩ := pair_setup a x fd
  let u := pollArgs s 8
  obtain ⟨stub,v,m,call,post⟩ := invoke Service.pairPoll y.active y.pc _ args abi (pairReply c u r out)
  have mapped := pair_access (m := u.mem) a ⟨y.active.loans,y.write⟩ r
  have live := y.active.post post mapped.loans
  have writes : v.mem = pairMemory c u.mem r := post.memory
  have changes : Changes (working c) s.mem v.mem := by
    rw [writes]
    exact Changes.trans (by rw [show u.mem = _ from mem]; exact poll_work ..) (pair_work c u.mem r)
  have load (off : Nat) (fit : off+2 ≤ 272) :=
    changes.readable _ _ (Discv5.ENREndpoint.ARM64.canRead_slice _ c.sp off 2 272 fit read)
  have count : v.readReg64 (.gpr 22) = 0 :=
    (post.kept 22 (by decide) (by decide)).trans (f.trans zero)
  have err : v.readReg64 (.gpr 23) = 0 :=
    (post.kept 23 (by decide) (by decide)).trans (g.trans clean)
  obtain ⟨tail,t,j,path,b,frame,route,ok⟩ := pair_route live post.pc count (load 206 (by decide))
    (load 214 (by decide)) r out post.value writes
  have delta : Changes (working c) s.mem t.mem := by rw [frame.memory]; exact changes
  have layout : PollArray c.sp (pollSocket s) (s.mem.read32 (c.sp+208)) u.mem := by
    rw [show u.mem = _ from mem]; exact poll_array a _ _
  refine ⟨_,t,⟨front,stub,tail,u,v,rfl,init,layout,call,path,frame.memory.trans writes⟩,?_,b,working_saved a x.active b delta,
    (k.trans post.args).trans frame.args,route,ok.trans err,delta⟩
  simp only [List.length_append,List.length_singleton]; omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
