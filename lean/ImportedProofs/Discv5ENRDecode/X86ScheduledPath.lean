import ImportedProofs.Discv5ENRDecode.X86LinkedLifts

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

open Crypto.Baseline (BorrowScope KeepsBorrowed CallAccess DataRace)
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDVerify.X86_64 (CopySchedule)

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {outer : BorrowScope} {env : Environment outer} {base sha keccak : Val} {layout : LinkLayout}
  {a pointAuth verifyAuth : Authority} {s t u v : Cpu} {left right : List Observation}
  {ops : List Event} {sw kw : UInt32} {extent off n : Nat} {wire : ByteArray}

theorem Execution.lift (g : DecoderGrants outer a pointAuth verifyAuth)
    (code : CodeAuthority (chunks layout) base a)
    (path : Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t left u)
    (env : Environment outer) : Lift env base layout a pointAuth verifyAuth sha keccak t left u := by
  have parent {x y : Cpu} {events : List Event} (p : LinkedReplay (family base layout) a x events y) :
      Lift env base layout a pointAuth verifyAuth sha keccak x (events.map Observation.scalar) y := lift_parent g.caller code p env
  induction path with
  | parent run => exact parent run
  | clear run =>
    refine (parent run.replay).append ?_
    intro tick actual same
    obtain ⟨last, leaf, kept⟩ :=
      Fill.schedule g.caller run.entry run.complete run.granted env tick actual same
    exact ⟨last, .clear leaf, kept⟩
  | parse run =>
    refine (parent run.replay).append ?_
    intro tick actual same
    obtain ⟨last, child, kept⟩ := Parser.schedule g.caller run.scheduled env tick actual same
    exact ⟨last, .parse child, kept⟩
  | load _ run =>
    refine (parent run.call).append ?_
    intro tick actual same
    obtain ⟨last, leaf, kept⟩ :=
      ReadBigEndian.schedule g.caller run.entry run.run run.granted env tick actual same
    exact ⟨last, .load leaf, kept⟩
  | copy run =>
    exact (parent run.call).append (lift_copy g.caller run.entry run.run run.granted env)
  | header run =>
    refine (parent run.call).append ?_
    intro tick actual same
    obtain ⟨last, leaf, kept⟩ :=
      WriteHeader.schedule g.caller run.entry run.completed run.grants env tick actual same
    exact ⟨last, .header leaf, kept⟩
  | hash run =>
    refine (parent run.call).append ?_
    intro tick actual same
    obtain ⟨last, hash, kept⟩ :=
      run.run.schedule run.boundary.selector g.caller env tick actual same
    exact ⟨last, .hash hash, kept⟩
  | point run =>
    rw [List.map_append]
    exact (parent (run.setup.append run.call)).append
      (lift_point g.point run.boundary.start run.execution env)
  | verify run =>
    rw [List.map_append]
    exact (parent (run.setup.append run.call)).append
      (lift_verify g.verify run.boundary.ip run.run env)
  | trans _ _ first last => exact first.append last

end Discv5.ENRDecode.X86_64
