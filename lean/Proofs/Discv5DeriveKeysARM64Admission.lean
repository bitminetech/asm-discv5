import Proofs.Discv5DeriveKeysARM64SupplierLoader

namespace Discv5.DeriveKeys.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1.ECDH.ARM64 (imagesAt platform_frame)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Supplier.ARM64 (Nested Boundary Returned Mapped)

set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

structure ECDHCall (base : BitVec 64) (s t : State) (events : List InstructionObservation) : Prop where
  entry : Nested base s
  boundary : Boundary base (s.readReg64 .lr)
  run : LinkedExecution (imagesAt base) s events t
  result : Returned s t
  bound : events.length ≤ Supplier.ARM64.limit

theorem ECDHCall.platform {base : BitVec 64} {s t : State} {events}
    (c : ECDHCall base s t events) : SystemFrame s t := by
  have f := platform_frame c.run
  refine ⟨?_,f.vectors,f.fpsr,f.tls⟩
  intro r keep
  have eq : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
  subst r
  exact f.platform

theorem Entered.call {layout : LinkLayout} {s t : State} (e : Entered s t)
    (h : Layout s) (g : Grants layout s) (loader : Mapped layout s) (live : s.status = .Running) :
    ∃ out events, ECDHCall (ecdhBase layout s) (ecdhEntry layout s t) out events := by
  have atCall := e.dispatch h layout
  have entry := loader.nested atCall h g (e.forward layout) (e.live.trans live)
  obtain ⟨out,events,run,result,bound⟩ := entry.serial
  refine ⟨out,events,entry,?_,run,result,bound⟩
  rw [atCall.link]
  exact loader.bounds

end Discv5.DeriveKeys.ARM64
