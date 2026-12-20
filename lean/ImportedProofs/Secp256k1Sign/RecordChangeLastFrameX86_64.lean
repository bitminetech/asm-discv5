import ImportedProofs.Secp256k1Sign.RecordChangeClosingX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeCarryX86_64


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

variable {initial second : Cpu} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {key alt : Fn} {buffer : Address} {used : Nat}
    {a : Publication g actual s} {b : Publication g actual u}

open Crypto.ChaCha20.X86_64 (execute)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)


variable {live : Address → Prop} {r v : Cpu}

theorem Issued.retains {t tr}
    (h : Issued g actual initial s x req sk key buffer used a) (done : a.Done t tr)
    (off : ∀ q, live q → ¬LocalWrite s q ∧ ¬(actionBytes s).Contains q ∧ ¬(usedWord s).Contains q)
    (target : canonical (initial.rip + 152) = true)
    (prior : Retained live r.mem.read s.mem.read) :
    Closing initial (skipRestore t) ∧ Retained live r.mem.read (skipRestore t).mem.read := by
  obtain ⟨_,_,_,last,mem⟩ := h.closing done target
  rw [mem]
  refine ⟨last,prior.trans ?_⟩
  exact publish_retains a done off

theorem Recovery.Restored.retains {tr} {grants : Copy.X86_64.Grants}
    (bad : Recovery.Failed initial r x req sk)
    (grant : Recovery.Grant grants initial.rip r)
    (run : Recovery.Restored initial.rip r v tr)
    (off : ∀ q, live q → ∀ j < 1544, q ≠ rootPtr initial + 496 + BitVec.ofNat 64 j)
    (push : ∀ q, live q → 8 ≤ (q - (initial.regs.rsp - 56 - 8)).toNat) :
    Closing initial v ∧ Retained live r.mem.read v.mem.read := by
  refine ⟨run.closing bad grant,?_⟩
  have h := Recovery.ready grant
  have transfer := run.1.2.2
  rw [h.dst,bad.state,h.memory] at transfer
  intro q hq
  refine (transfer.frame q (off q hq)).trans ?_
  unfold Recovery.pushed
  rw [bad.stack]
  exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ (push q hq)

end Discv5.RecordChange.X86_64
