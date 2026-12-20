import Proofs.Discv5DeriveKeysRISCV64SupplierLift

namespace Discv5.DeriveKeys.RISCV64
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Secp256k1.ECDH.RISCV64 (imagesAt keeps_platform acceptedBound)
open Supplier.RISCV64 (Nested Boundary Returned)

set_option maxRecDepth 28000
set_option maxHeartbeats 2500000

structure ECDHCall (base : Addr) (s t : CPU) (events : List (List Access)) : Prop where
  entry : Nested base s
  boundary : Boundary base (s.reg 1#5)
  fetch : ∀ i, s.mem.canExec (Crypto.Secp256k1.ECDH.RISCV64.codeRegion base i).base
    (Crypto.Secp256k1.ECDH.RISCV64.codeRegion base i).bytes = true
  run : Replay (imagesAt base) s events t
  result : Supplier.RISCV64.Returned s t
  bound : events.length ≤ acceptedBound

theorem ECDHCall.platform {base : Addr} {s t : CPU} {events}
    (c : ECDHCall base s t events) (reg : Reg) (abi : reg = 3#5 ∨ reg = 4#5) :
    t.reg reg = s.reg reg :=
  keeps_platform c.run c.entry.entry.loaded reg abi

theorem Entered.call {layout : LinkLayout} {s t : CPU} (e : Entered s t)
    (h : Layout s) (g : Grants layout s) (host : ECDHPlatform layout s) :
    ∃ out events, ECDHCall (ecdhBase layout s) (ecdhEntry layout s t) out events := by
  have atCall := e.dispatch h layout
  have entry := atCall.nested h g host (e.forward layout)
  obtain ⟨out,events,run,result,bound⟩ := entry.serial
  change ∃ out events, ECDHCall (s.pc + BitVec.ofInt 64 (ecdhOffset layout)) (ecdhEntry layout s t) out events
  rw [← atCall.pc]
  exact ⟨out,events,entry,atCall.boundary host,(atCall.executable host (e.forward layout)).fetch,
    run,result,bound⟩

end Discv5.DeriveKeys.RISCV64
