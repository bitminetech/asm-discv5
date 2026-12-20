import ImportedProofs.Secp256k1Sign.RecordChangeClosingRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeCarryRISCV64


namespace Discv5.RecordChange.RISCV64

open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Baseline (Address)
open Discv5.EmitRecord.RISCV64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

variable {p : Placement} {base : Address} {actual : Nat} {s u : Machine}

variable {initial second : Crypto.RISCV64.CPU} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {key alt : Fn} {buffer : Address} {used : Nat}
    {a : Publication p base actual s} {b : Publication p base actual u}

open LeanRV64D Crypto.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
variable {layout : TranslatedMemory}


variable {live : Address → Prop} {r v : CPU}

theorem Issued.retains {t tr} {z : CPU}
    (h : Issued p base actual initial s x req sk key buffer used a) (done : a.Done t tr)
    (one : VirtualState layout s z) (two : VirtualState layout t v)
    (physical : ∀ q, p.physical q = layout.backing q)
    (seen : ∀ q, live q → layout.observed q)
    (off : ∀ q, live q → ¬privatePhysical p s (p.physical q) ∧ ¬outputPhysical p s (p.physical q))
    (prior : Retained live r.mem.read8 z.mem.read8) :
    Closing initial (skipRestore v) ∧ Retained live r.mem.read8 (skipRestore v).mem.read8 := by
  obtain ⟨_,_,last,mem⟩ := h.closing done two
  rw [mem]
  refine ⟨last,prior.trans ?_⟩
  intro q hq
  have eq := publish_retains a done off q hq
  simp only [view,physical] at eq
  exact (two.ram _ (seen q hq)).symm.trans (eq.trans (one.ram _ (seen q hq)))

theorem Recovery.Restored.retains {tr} {p : Copy.RISCV64.Placement} {m n : Machine}
    (bad : Recovery.Failed initial r x req sk)
    (grant : Recovery.Grant layout p initial.pc r m)
    (run : Recovery.Restored p initial.pc r m n tr)
    (mapped : VirtualState layout n v) (seen : ∀ q, live q → layout.observed q)
    (off : ∀ q, live q → ∀ j < 1544, p.physical q ≠ p.physical (rootPtr initial + 496 + BitVec.ofNat 64 j)) :
    Closing initial v ∧ Retained live r.mem.read8 v.mem.read8 := by
  refine ⟨run.closing bad mapped,?_⟩
  have h := Recovery.ready grant
  have transfer := run.1.2.2
  rw [Copy.RISCV64.pointer,h.dst,Option.getD_some,bad.state] at transfer
  intro q hq
  have eq := transfer.frame q (off q hq)
  simp only [Copy.RISCV64.virtualMemory,grant.physical] at eq
  have first := grant.mapped.ram _ (seen q hq)
  rw [(enter_restore bad.ip).2.2.2.2.2.2] at first
  exact (mapped.ram _ (seen q hq)).symm.trans (eq.trans first)

end Discv5.RecordChange.RISCV64
