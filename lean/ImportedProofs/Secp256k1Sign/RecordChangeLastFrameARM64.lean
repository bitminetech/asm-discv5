import ImportedProofs.Secp256k1Sign.RecordChangeClosingARM64
import ImportedProofs.Secp256k1Sign.RecordChangeCarryARM64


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

variable {initial second : State} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {key alt : Fn} {buffer : Address} {used : Nat}
    {a : Publication actual s} {b : Publication actual u}

open Crypto.ARM64.Imported


variable {live : Address → Prop} {r v : State}

theorem Issued.retains {t tr}
    (h : Issued actual initial s x req sk key buffer used a) (done : a.Done t tr)
    (off : ∀ q, live q → ¬LocalWrite s q ∧ ¬(actionBytes s).Contains q ∧ ¬(usedWord s).Contains q)
    (prior : Retained live r.mem.read8 s.mem.read8) :
    Closing initial (skipRestore t) ∧ Retained live r.mem.read8 (skipRestore t).mem.read8 := by
  obtain ⟨_,_,last,mem⟩ := h.closing done
  rw [mem]
  refine ⟨last,prior.trans ?_⟩
  exact publish_retains a done off

theorem Recovery.Restored.retains {tr}
    (bad : Recovery.Failed initial r x req sk)
    (grant : Recovery.Grant initial.pc r)
    (run : Recovery.Restored initial.pc r v tr)
    (off : ∀ q, live q → ∀ j < 1544, q ≠ rootPtr initial + 496 + BitVec.ofNat 64 j) :
    Closing initial v ∧ Retained live r.mem.read8 v.mem.read8 := by
  refine ⟨run.closing bad,?_⟩
  have h := Recovery.ready grant
  have transfer := run.1.2.2
  rw [h.dst,bad.state,h.memory] at transfer
  intro q hq
  exact transfer.frame q (off q hq)

end Discv5.RecordChange.ARM64
