import Proofs.Discv5ShellReceiveMacOSArm64PairRouteStage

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

variable {due origin : Nat}

theorem pair_stage (a : Area c) (x : WritePoint c s 82)
    (fd : s.mem.canRead (s.readReg64 (.gpr 19)) 8 = true)
    (read : s.mem.canRead c.sp 272 = true)
    (zero : s.readReg64 (.gpr 22) = 0) (clean : s.readReg64 (.gpr 23) = 0)
    (r : PairPollResult due origin) (out : PairOutput r) (abi : ABICompletion)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s) :
    ∃ tr t, PairRun c s r out abi tr t ∧ tr.length ≤ 18 ∧ Active c t ∧
      SavedFrame s t ∧ Kept s t ∧ PairRoute c t r ∧ t.readReg64 (.gpr 23) = 0 ∧
      Changes (working c) s.mem t.mem ∧
      Stage watch c s t l (l.advance c Service.pairPoll.image) 26 [pairCheck c out abi] := by
  obtain ⟨front,stub,v,init,layout,call,len,live,site,k,value,count,err,writes,changes,first⟩ :=
    pair_call_stage a x fd abi out current area socket
  have load (off : Nat) (fit : off+2 ≤ 272) :=
    changes.readable _ _ (Discv5.ENREndpoint.ARM64.canRead_slice _ c.sp off 2 272 fit read)
  obtain ⟨tail,t,j,path,b,frame,route,ok,last⟩ :=
    pair_route_stage live site (count.trans zero) (load 206 (by decide)) (load 214 (by decide))
      r out value writes first.loaded area
  have delta : Changes (working c) s.mem t.mem := by rw [frame.memory]; exact changes
  refine ⟨_,t,⟨front,stub,tail,pollArgs s 8,v,rfl,init,layout,call,path,frame.memory.trans writes⟩,?_,
    b,working_saved a x.active b delta,k.trans frame.args,route,(ok.trans err).trans clean,
    delta,first.append last⟩
  simp only [List.length_append,List.length_singleton];omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
