import ImportedProofs.Discv5ENRDecode.X86ParserOverlay

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace Parser
open Rlp.X86_64 (Access Event permits permit_byte stepLoaded runUntilReturn stepLoaded_replay
  AccessWithin CpuAgrees sequential coreState scheduledRun scheduledRun_idle runUntilReturn_permits)
variable {outer : BorrowScope} {a : Authority}

def Scheduled (base : Val) (a : Authority) (env : Environment outer) (start fuel : Nat)
    (s : Cpu) (obs : List Rlp.Baseline.Event) (out : Cpu) : Prop :=
  ∃ events, runUntilReturn base (permits a) env.memory fuel 0 start s = some (out, events) ∧
    events.map Event.public = obs

theorem schedule {place : Rlp.Baseline.Placement} {s out : Cpu} {trace : List Rlp.Baseline.Event}
    {fuel : Nat} (g : ScopedAuthority outer a)
    (path : Discv5.RLPDecode.X86.target.run place a idle fuel s = some (out, trace))
    (env : Environment outer) (tick : Nat) (actual : Mem)
    (same : KeepsBorrowed outer s.mem.read actual.read) :
    ∃ final : Mem, Scheduled place.code.base a env tick fuel {s with mem := actual} trace
      {out with mem := final} ∧ KeepsBorrowed outer out.mem.read final.read := by
  change scheduledRun place a (fun _ m => m) fuel s = some (out, trace) at path
  rw [scheduledRun_idle] at path
  change (runUntilReturn place.code.base (permits a) sequential fuel 0 0 s).map _ = _ at path
  obtain ⟨⟨last, events⟩, serial, eq⟩ := Option.map_eq_some_iff.mp path
  change (last, events.map Event.public) = (out, trace) at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have ready : CpuAgrees outer.protected s {s with mem := actual} :=
    ⟨rfl, fun p hit => (same p hit).symm⟩
  obtain ⟨after, run, core, atBytes⟩ := replay env serial
    (fun e h => within g (runUntilReturn_permits serial e h)) ready tick
  have swapped : ({last with mem := after.mem} : Cpu) = after :=
    by
      have h := congrArg (fun s : Cpu => ({s with mem := after.mem} : Cpu)) core
      exact h
  refine ⟨after.mem, ⟨events, ?_, rfl⟩, fun p h => (atBytes p h).symm⟩
  rw [swapped]
  exact run

end Parser

end Discv5.ENRDecode.X86_64
