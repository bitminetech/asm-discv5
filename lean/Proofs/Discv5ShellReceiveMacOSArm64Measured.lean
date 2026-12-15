import Proofs.Discv5ShellReceiveMacOSArm64ReplayBound

namespace Discv5.ShellReceive.MacOS.ARM64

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


namespace Timer

variable {s t u : State} {api : Address} {exports : String → Address}
    {samples : ClockSamples} {actions : List Action} {process : ProcessView}

variable {tr more : Trace}

def Measured (s : State) (exports : String → Address) (api : Address)
    (samples : ClockSamples) (tr : Trace) (t : State) (limit : Nat) :=
  tr.length ≤ limit ∧ ∃ actions, Execution s exports api samples tr actions t ∧
    (∀ other v, Execution s exports api samples other actions v → ExternalPC s.pc v.pc →
      v = t ∧ other.length = tr.length) ∧
    (∀ prefixTrace used v, Execution s exports api samples prefixTrace used v →
      (∃ remaining, actions = used ++ remaining) → prefixTrace.length ≤ limit ∧
      ∃ remaining tail, actions = used ++ remaining ∧ Replay s.pc (s.readReg64 .lr) exports v tail remaining t)

theorem measure (e : WaitLoans s api exports process)
    (layout : ExportLayout s.pc exports) {limit : Nat} (n : tr.length ≤ limit)
    (run : ∃ actions, Execution s exports api samples tr actions t) (last : ExternalPC s.pc t.pc) :
    Measured s exports api samples tr t limit := by
  obtain ⟨schedule,path⟩ := run
  refine ⟨n,schedule,path,?_,?_⟩
  · intro other v alternative outside
    have eq := Execution.unique e layout alternative path outside last
    refine ⟨eq.2.2.2,Nat.le_antisymm ?_ ?_⟩
    · exact (Execution.bounded e layout path last alternative ⟨[],(List.append_nil _).symm⟩).1
    · exact (Execution.bounded e layout alternative outside path ⟨[],(List.append_nil _).symm⟩).1
  · intro seen used v part fits
    obtain ⟨k,_,_,suffix,rest,_,inputs,back⟩ := Execution.bounded e layout path last part fits
    exact ⟨Nat.le_trans k n,rest,suffix,inputs,back⟩

namespace Exchange

variable {i : Input}

theorem completed_replay (g : Grants i) (layout : ExportLayout i.s.pc i.exports)
    (outside : ExternalPC i.s.pc (i.s.readReg64 .lr)) (r : Response i samples) :
    ∃ tr v event, r.run tr v ∧ r.finish = .returned event ∧ Final i samples tr v event ∧
      r.resources ∧ ReturnABI i.s v ∧ StartSafe i.s i.api tr.start v ∧
      Measured i.s i.exports i.api samples tr v 318 := by
  obtain ⟨tr,v,event,path,finish,final,res,abi,safe⟩ := completed_abi g r
  exact ⟨tr,v,event,path,finish,final,res,abi,safe,
    measure g.entry.wait layout final.bound (execution_of_begun (response_begun r path))
      (by rw [abi.pc]; exact outside)⟩

theorem paused_replay (g : Grants i) (layout : ExportLayout i.s.pc i.exports)
    (p : Pause i samples) :
    ∃ tr v, p.path tr v ∧ Measured i.s i.exports i.api samples tr v 240 ∧ p.ownership v ∧
      StartSafe i.s i.api tr.start v := by
  obtain ⟨tr,v,path,n,owner,safe⟩ := paused_abi g p
  obtain ⟨op,pc⟩ := pause_target p path
  exact ⟨tr,v,path,measure g.entry.wait layout n
    (execution_of_begun (pause_begun p path)) (by rw [pc]; exact layout op),owner,safe⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
