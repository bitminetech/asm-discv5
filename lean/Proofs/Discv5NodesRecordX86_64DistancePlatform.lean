import Proofs.Discv5NodesRecordX86_64DistanceLoan
import Proofs.Discv5NodeAddX86_64PlatformImage

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (platformState supported_platform distance_supported)
open Discv5.LogDistance.X86_64 (Retires)

/-- LogDistance's protectedState erases the oracle. Recover the preservation
of the oracle bits from the actual retired instructions. -/
theorem distance_platform {base : Address} {s t : Cpu} {events : List LogDistance.X86_64.Access}
    (run : Retires base s events t) (clear : s.flags.df = false) :
    platformState t = platformState s := by
  induction run with
  | done => rfl
  | @next state next final tail instr live _ member effect _ _ ih =>
    have keep := supported_platform state instr (distance_supported _ member) live clear
    rw [effect] at keep
    have df : next.flags.df = false := (congrArg (fun x => x.2.2.1) keep).trans clear
    exact (ih df).trans keep

end Discv5.NodesRecord.X86_64
