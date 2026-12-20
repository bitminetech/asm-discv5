import ImportedProofs.Secp256k1Sign.RecordFrontEventsRISCV64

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


def tailSites (l : LinkLayout) (s t u v : CPU) :=
  (wrapperObservations s (listBlock l .record) ++ fetches Envelope.record.edge l (linkedAddress l),
   wrapperObservations t (slice l 63 2) ++ fetches .signature l (linkedAddress l),
   wrapperObservations u (bodyBlock l .record) ++ fetches Envelope.record.bodyEdge l (linkedAddress l),
   wrapperObservations v (slice l 69 5))

theorem tail_sites_public {a b c d a' b' c' d' : CPU}
    (start : a.pc = a'.pc) (next : b.pc = b'.pc) (body : c.pc = c'.pc) (guardPc : d.pc = d'.pc) :
    tailSites l a b c d = tailSites l a' b' c' d' := by
  rw [tailSites,tailSites,list_events l .record start,signature_events,signature_events,next,
    body_events l .record body,record_events,record_events,guardPc]

end Discv5.RecordBuild.RISCV64
