import Proofs.Discv5DeriveKeysX86_64SupplierLift

namespace Discv5.DeriveKeys.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1.ECDH.X86_64 (Initial Placement LiftRequirements TableValues
  NativeResult borrowScope nativeBound native_execution codeRegion)
open Crypto.Secp256k1.ECDH.X86_64 renaming family → familyAt
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

structure Ready (base : Val) (s : Cpu) (a : Authority) : Prop where
  entry : Initial base (restrict (borrowScope base s) a) s
  loader : LiftRequirements base (restrict (borrowScope base s) a) s
  placement : Placement base (restrict (borrowScope base s) a) s
  literals : TableValues base s
  valid : ∀ i, (codeRegion base i).Valid

def Ready.asCall {base : Val} {s : Cpu} {a : Authority} (c : Ready base s a) :
    Crypto.Secp256k1.ECDH.X86_64.Call base :=
  ⟨s,_,c.entry,c.loader,c.placement,c.literals,c.valid,restrict_scoped _ _⟩

structure ECDHCall (base : Val) (s t : Cpu) (a : Authority) (events : List Event) : Prop where
  ready : Ready base s a
  run : LinkedReplay (familyAt base) (restrict (borrowScope base s) a) s events t
  result : NativeResult s t
  bound : events.length ≤ nativeBound

variable {layout : LinkLayout} {s u : Cpu} {a : Authority}

theorem AtECDH.ready (e : AtECDH layout s u)
    (h : Layout s) (g : Grants layout s a) (host : ECDHPlatform layout s a)
    (live : u.ms = none) : Ready (ecdhBase layout s) u a := by
  have start := e.initial h g host live
  have loc := e.placement h host start
  have valid : (linked u).Valid := e.region.symm ▸ host.image.valid
  have pc : u.rip = ecdhBase layout s := e.pc
  rw [← pc]
  exact ⟨start,e.lift h host.image start loc,loc,e.tables host.image,
    fun i => (routineBound_of_valid (s := u) valid i).1⟩

theorem Entered.call {t : Cpu} (e : Entered s t)
    (h : Layout s) (g : Grants layout s a) (host : ECDHPlatform layout s a) :
    ∃ out events, ECDHCall (ecdhBase layout s) (ecdhEntry layout s t) out a events := by
  have c := (e.dispatch h layout).ready h g host e.live
  obtain ⟨out,events,run,result,bound⟩ := native_execution c.asCall
  exact ⟨out,events,c,run,result,bound⟩

end Discv5.DeriveKeys.X86_64
