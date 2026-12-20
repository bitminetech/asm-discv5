import ImportedProofs.Secp256k1Sign.RecordChangeCache
import Equal.Discv5EmitRecordARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Discv5.Baseline
open Discv5.EmitRecord.ARM64
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Cached action_fits)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {s t : State} {bs : ByteArray} {record : EthLib.Networking.Enr.Enr}
    {actual : Nat} {trace : Transcript}

theorem cache (bytes : Cached (stateAt s.mem (stateAddress s)) bs)
    (encoded : record.encode = .ok bs) : Cache s record := by
  refine ⟨bs,encoded,?_,fun i hi => bytes.byte i hi⟩
  have word := bytes.word
  exact (congrArg BitVec.toNat word |>.trans bytes.size).symm

theorem emit_completed (entry : Entry actual s) (run : Completed s t trace)
    (bytes : Cached (stateAt s.mem (stateAddress s)) bs)
    (encoded : record.encode = .ok bs)
    (space : 328 ≤ Action.ARM64.capacity s - 24 - Action.ARM64.used s) :
    Published s (action (Action.ARM64.used s) bs) t ∧
    ∀ a, ¬ LocalWrite s a → ¬ (actionBytes s).Contains a → ¬ (usedWord s).Contains a →
      t.mem.cells a = s.mem.cells a := by
  have done := _root_.ARM64.discv5_emit_record.equal.reference actual s t trace record
    entry (cache bytes encoded) run
  unfold Result at done
  rw [action_fits space bytes.small encoded] at done
  exact done

end Discv5.RecordChange.ARM64
