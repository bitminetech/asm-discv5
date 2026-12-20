import ImportedProofs.Secp256k1Sign.RecordChangeCache
import ImportedProofs.Secp256k1Sign.RecordAdvanceX86_64
import Equal.Discv5EmitRecordX86_64

namespace Discv5.RecordChange.X86_64

open X86 Discv5.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.EmitRecord.X86_64
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Cached action_fits)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {s t : Cpu} {bs : ByteArray} {record : EthLib.Networking.Enr.Enr}
    {actual : Nat} {trace : Transcript} {g : Grants}

theorem cache (bytes : Cached (stateAt (byteView s.mem) (stateAddress s)) bs)
    (encoded : record.encode = .ok bs) : Cache s record := by
  refine ⟨bs,encoded,?_,fun i hi => bytes.byte i hi⟩
  have word := bytes.word
  rw [cachedLength,byteView_read64]
  exact (congrArg BitVec.toNat word |>.trans bytes.size).symm

theorem emit_completed (entry : Entry g actual s) (run : Completed s t trace)
    (bytes : Cached (stateAt (byteView s.mem) (stateAddress s)) bs)
    (encoded : record.encode = .ok bs)
    (space : 328 ≤ Action.X86_64.capacity s - 24 - Action.X86_64.used s) :
    Published s (action (Action.X86_64.used s) bs) t ∧
    ∀ a, ¬ LocalWrite s a → ¬ (actionBytes s).Contains a → ¬ (usedWord s).Contains a →
      t.mem.read a = s.mem.read a := by
  have done := _root_.X86_64.discv5_emit_record.equal.reference g actual s t trace record
    entry (cache bytes encoded) run
  unfold Result at done
  rw [action_fits space bytes.small encoded] at done
  exact done

end Discv5.RecordChange.X86_64
