import ImportedProofs.Discv5SendMessage.ARM64Exit
import ImportedProofs.Discv5SendMessage.Routed
import Proofs.Discv5SendMessageARM64Route
import Proofs.Discv5SendMessageARM64FinalCalls

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

def Routed (s : State) (l : Layout) (i : Input) :=
  s.readReg64 .x2 = secretPtr l i ∧ s.readReg64 .x3 = bodyPtr l i

theorem hit_route (base : Address) (hit : selected i = some j)
    (slot : s.readReg64 (.gpr 21) = (l.slot j).base)
    (work : s.readReg64 (.gpr 28) = l.scratch.base) : Routed (matched base s) l i := by
  obtain ⟨key,msg⟩ := hit_ptrs l hit
  exact ⟨(congrArg (fun r => r+72) slot).trans key.symm,
    (congrArg (fun r => r+5472) work).trans msg.symm⟩

theorem miss_route (base : Address) (miss : selected i = none)
    (buf : s.readReg64 (.gpr 24) = l.probeData.base)
    (work : s.readReg64 (.gpr 28) = l.scratch.base) : Routed (unmatched base s) l i := by
  obtain ⟨key,msg⟩ := miss_ptrs l miss
  exact ⟨(congrArg (fun r => r+13064) work).trans key.symm,buf.trans msg.symm⟩

end Discv5.SendMessage.ARM64
