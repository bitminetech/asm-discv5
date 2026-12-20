import ImportedProofs.Secp256k1Sign.RecordOpeningRISCV64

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


def frontSites (l : LinkLayout) (s t u v : CPU) :=
  (wrapperObservations s (listBlock l .content) ++ fetches Envelope.content.edge l (linkedAddress l),
   wrapperObservations t (bodyBlock l .content) ++ fetches Envelope.content.bodyEdge l (linkedAddress l),
   wrapperObservations u (slice l 45 5) ++ fetches .digest l (linkedAddress l),
   wrapperObservations v (slice l 51 3) ++ fetches .sign l (linkedAddress l))

theorem Enclosed.sites_public {sk sk' j entered' plan' tick' s' m' n u' t' xs xs' v w r r' ys ys' n' v' w'} {a b : CPU}
    (one : Enclosed layout p l state work x sk initial entered plan tick s m n u t xs v w r ys)
    (two : Enclosed layout p l state work x sk' j entered' plan' tick' s' m' n' u' t' xs' v' w' r' ys')
    (ip : a.pc = b.pc) :
    frontSites l s t r a = frontSites l s' t' r' b := by
  have pc := one.header.start.trans two.header.start.symm
  have step := one.body.start.trans two.body.start.symm
  rw [frontSites,frontSites,list_events l .content pc,body_events l .content step,
    digest_events,digest_events,one.body.pc,two.body.pc,step,sign_events,sign_events,ip]

end Discv5.RecordBuild.RISCV64
