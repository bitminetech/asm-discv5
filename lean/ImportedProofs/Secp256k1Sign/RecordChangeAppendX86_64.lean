import ImportedProofs.Secp256k1Sign.RecordChangeAction
import ImportedProofs.Secp256k1Sign.RecordChangeEmitRunsX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Discv5.EmitRecord.X86_64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {g : Grants} {actual : Nat} {s u : Cpu}

open Crypto.X86_64 (byteView_read64)

theorem Publication.Done.appended {t : Cpu} {tr : Transcript}
    {a : Publication g actual s} (h : a.Done t tr) :
    ∃ bs, Appended t.mem.read (Action.X86_64.buffer s) (Action.X86_64.used s) bs ∧
      Outcome a.x a.req a.sk a.key a.before (stateAt (byteView t.mem) (stateAddress s))
        (Action.X86_64.used s) (some (action (Action.X86_64.used s) bs)) := by
  obtain ⟨_,_,bs,⟨count,header,size,bytes,pad⟩,outcome⟩ := h
  refine ⟨bs,?_,outcome⟩
  apply RecordBuild.Change.appended (actionBytes s).base rfl
  · intro j hj
    have byte := read_count (byteView t.mem) (usedWord s).base j hj
    rw [← byteView_read64,count] at byte
    exact byte
  · exact header
  · intro j hj
    have byte := read_count (byteView t.mem) ((actionBytes s).base + BitVec.ofNat 64 EmitRecord.lengthOffset) j hj
    rw [← byteView_read64,size] at byte
    exact byte
  · exact bytes
  · exact pad

end Discv5.RecordChange.X86_64
