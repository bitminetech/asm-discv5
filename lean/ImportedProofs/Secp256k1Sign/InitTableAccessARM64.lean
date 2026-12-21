import ImportedProofs.Secp256k1Sign.InitSequenceARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.ARM64

set_option maxRecDepth 40000
set_option maxHeartbeats 2900000

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn} {e : Edge}

theorem Space.fits (space : Space f) : f.stage.toNat + 2096 ≤ 2^64 := by
  have bound := space.high
  rw [Frame.stage,BitVec.toNat_add,show (64 : Address).toNat = 64 from rfl,Nat.mod_eq_of_lt (by omega)]
  exact bound

theorem At.entry_apart (h : At f s (site e)) (space : Space f) (i : Nat) (hi : i < 2096) :
    ¬ (stack (invoke l f e s)).Contains (f.stage + BitVec.ofNat 64 i) := by
  rw [stack,show (invoke l f e s).sp = f.sp from h.stack]
  exact space.outside (k := 96) (size := 96) (by decide) (by decide) hi

theorem At.endpoint_apart (h : At f s (site e)) (space : Space f) (i : Nat) (hi : i < 2096) :
    ¬ (SetEndpoint.ARM64.stack (invoke l f e s)).Contains (f.stage + BitVec.ofNat 64 i) := by
  rw [SetEndpoint.ARM64.stack,show (invoke l f e s).sp = f.sp from h.stack]
  exact space.outside (k := 208) (size := 208) (by decide) (by decide) hi


end Discv5.Init.ARM64
