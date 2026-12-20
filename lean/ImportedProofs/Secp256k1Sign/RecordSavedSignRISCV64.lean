import ImportedProofs.Secp256k1Sign.RecordSavedHashRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open Discv5.IDSign.RISCV64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Copy.RISCV64 (Placement)

variable {s t : CPU} {n v : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {env : Policy layout p} {tick : Nat} {seen : List Access}
    {c d : Nested (linkedAddress l + relative l .sign)}
open Crypto.Baseline (BorrowScope)
open Crypto.Secp256k1.Sign.RISCV64 (Published borrowScope)
open Discv5.IDSign.RISCV64 (Preserved)
open Discv5.Imported.Secp256k1Sign.Supplier (remap)

variable {scope : BorrowScope}

theorem Issued.saved {initial : CPU} (h : Issued l state (workPtr initial) x sk m s c)
    (post : Published (linkedAddress l + relative l .sign) c.cpu t)
    (kept : Preserved c scope t)
    (protectedAt : ∀ q, savedAt initial q → scope.protected q ∧
      ¬(borrowScope (linkedAddress l + relative l .sign) c.cpu).exclusive q)
    (prior : Saved initial s) :
    Saved initial (afterSign t) := by
  apply prior.keep ((h.registers post).trans (InPlace.status t))
  intro q hit
  have preserved := kept q (protectedAt q hit).1 (protectedAt q hit).2
  have pc : t.pc = linkedAddress l + 0xaa := post.pc.trans h.back
  have ram := (status_branch pc).2.1
  have basic_step (i : Instruction) (s : CPU) : (ordinary i).step s = i.step s := rfl
  have mem : (signCall l s).mem = s.mem := by
    simp (config := {decide := true}) [signCall,entryState,execute,signArgs,basic_step,
      Instruction.step,CPU.advance,CPU.put]
  rw [afterSign,ram,preserved,h.call,mem]

end Discv5.RecordBuild.RISCV64
