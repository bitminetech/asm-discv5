import ImportedProofs.Discv5NodesRecord.ARM64ScalarSlot

namespace Discv5.ENRDecode.ARM64.Architectural
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked

set_option maxRecDepth 20000
set_option maxHeartbeats 2600000


theorem observe {op : Instr} (ok : scalarOpcode op = true) (s : State) :
    instructionObservation op (clean s) = instructionObservation op s := by
  have accesses : dataAccesses op (clean s) = dataAccesses op s := by
    cases op <;> simp only [dataAccesses,address]
  have after : execInstWithSvc noSyscalls op (clean s) =
      clean (execInstWithSvc noSyscalls op s) := step op ok s
  unfold instructionObservation
  rw [accesses,after]
  rfl

theorem clean_trace {prog s trace out} (run : ScalarTrace prog s trace out)
    (loaded : PlatformImage prog s.mem) :
    ScalarTrace prog (clean s) trace (clean out) := by
  induction run with
  | done _ live => exact .done _ live
  | @next s out op trace ok live fetch tail ih =>
    have good := loaded _ _ fetch
    rw [← observe good s]
    apply ScalarTrace.next (s := clean s) (op := op) ok live fetch
    rw [step op good]
    exact ih (loaded.stable ok tail.live)

end Discv5.ENRDecode.ARM64.Architectural
