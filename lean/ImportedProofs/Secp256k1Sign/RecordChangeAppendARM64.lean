import ImportedProofs.Secp256k1Sign.RecordChangeAction
import ImportedProofs.Secp256k1Sign.RecordChangeEmitRunsARM64

namespace Discv5.RecordChange.ARM64

open Arm64
open Discv5.Baseline (Address)
open Discv5.EmitRecord.ARM64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {actual : Nat} {s u : State}

theorem Publication.Done.appended {t : State} {tr : Transcript}
    {a : Publication actual s} (h : a.Done t tr) :
    ∃ bs, Appended t.mem.read8 (Action.ARM64.buffer s) (Action.ARM64.used s) bs ∧
      Outcome a.x a.req a.sk a.key a.before (stateAt t.mem (stateAddress s))
        (Action.ARM64.used s) (some (action (Action.ARM64.used s) bs)) := by
  obtain ⟨_,_,bs,⟨count,header,size,bytes,pad⟩,outcome⟩ := h
  refine ⟨bs,?_,outcome⟩
  apply RecordBuild.Change.appended (actionBytes s).base rfl
  · intro j hj
    have byte := read_count t.mem (usedWord s).base j hj
    rw [count] at byte
    exact byte
  · exact header
  · intro j hj
    have byte := read_count t.mem ((actionBytes s).base + BitVec.ofNat 64 EmitRecord.lengthOffset) j hj
    rw [size] at byte
    exact byte
  · exact bytes
  · exact pad

end Discv5.RecordChange.ARM64
