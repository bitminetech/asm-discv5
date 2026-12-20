import ImportedProofs.Secp256k1Sign.RecordPayloadBoundRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (linkedText)
open Discv5.IDSign.RISCV64 (Nested SignText)
attribute [local irreducible] reference signature wire


def tailCalls : Option TailEvents → Nat
  | none => 0
  | some e => e.header.length + e.signatureBytes.length + e.body.length + e.publish.length

theorem Publication.bound {sig out last events}
    (h : Publication layout p l state work x sig plan tick s m out last events) :
    events.length ≤ 2102 := by
  cases h with
  | reject _ _ => exact Nat.zero_le _
  | release small _ _ _ _ _ copy _ _ _ _ _ _ _ =>
    have steps := copy.steps
    omega

theorem RecordTail.bound {sk before out last e}
    (h : RecordTail layout p l state work x sk before initial entered plan tick s m out last e) :
    tailCalls e ≤ 4336 := by
  cases h with
  | failed => exact Nat.zero_le _
  | built _ run pub =>
    have published := pub.bound
    cases run with
    | run _ header _ encoded _ copy _ _ _ _ _ _ =>
      have head := header.done.bound
      have bytes := encoded.called.done.bound
      rw [encoded.called.pos.size,show (64#64).toNat = 64 from rfl] at bytes
      have small := encoded.fits
      have steps := copy.transfer.steps
      simp only [tailCalls]
      omega

end Discv5.RecordBuild.RISCV64
