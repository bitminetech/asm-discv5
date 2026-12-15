import Proofs.Discv5ShellReceiveMacOSArm64EntryApart
import Proofs.Discv5ShellReceiveMacOSSeriesCut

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

open Discv5.ShellNow.ARM64.System (sitePC Loaded)
variable {s t : State} {base stop : Address} {xs : List Observation}

theorem Segment.uncons (run : Segment base stop s xs t) (i : Slot)
    (site : s.pc = sitePC base i.val) (image : Loaded Linked.words base s.mem)
    {ins : Instr} (decoded : decode Linked.words[i.val] = some ins)
    {n : Nat} (count : xs.length = n + 1) :
    ∃ rest, xs = observe ins s :: rest ∧ rest.length = n ∧
      Segment base stop ((linkedProgram base).evalInst ins s) rest t := by
  have known := (fetch_linked image i site).trans decoded
  cases run with
  | done => simp at count
  | step j live away pc dec fetched tail =>
    obtain rfl := Option.some.inj (fetched.symm.trans known)
    exact ⟨_, rfl, Nat.succ.inj count, tail⟩

end Discv5.ShellReceive.MacOS.ARM64
