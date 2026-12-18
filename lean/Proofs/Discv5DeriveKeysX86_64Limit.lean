import Proofs.Discv5DeriveKeysX86_64Native

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

open Crypto.X86_64 (Environment platformState ReportedAccess)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority LinkedExecution)
open Crypto.X86_64.FieldReplay (fetch)
open Discv5.Imported.Secp256k1ECDH.X86_64 (familyAt key_fetch_unique)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Copy.X86_64 (Observation observe)

variable {b : BorrowScope} {env : Environment b} {tick : Nat}

open Crypto.P256.PointLoad.X86_64 (parent_trace_length)
open Crypto.HMACSHA256.X86_64 (entryStepBound)
open Crypto.HKDFSHA256.X86_64 (expandStepBound)
open Discv5.Imported.Secp256k1ECDH.X86_64 (instructionLimit)

attribute [local irreducible] entryStepBound expandStepBound instructionLimit

variable {h : Resources layout s a}

def limit := instructionLimit + entryStepBound 63 33 + expandStepBound 32 90 + 247

theorem Success.bound (y : Success h t) :
    y.events.length ≤ entryStepBound 63 33 + expandStepBound 32 90 + 228 := by
  have first := y.extractRun.bound
  change y.extractEvents.length ≤ entryStepBound (inputs s).challenge.toArray.size
    (shared s t).size + 4 at first
  rw [(inputs s).challenge.size_toArray, y.extractReady.length] at first
  have second := y.count
  simp only [Success.events, linkedTrace, copyTrace, List.length_map, List.length_append, dispatchTrace,
    callTrace, finishTrace, parent_trace_length, List.length_singleton,
    y.saltMove.native.length, y.labelMove.native.length, y.idMove.native.length]
  change 2 + (6 + 1 + 67) + (8 + 1 + y.extractEvents.length) + (6 + 1 + 30) + (3 + 1 + 68) +
    (11 + 1 + y.expandEvents.length) + (9 + 1 + 8) ≤ _
  omega

theorem Sequence.bound (m : Sequence h t) : m.events.length ≤ limit := by
  have first := m.ecdh.bound
  simp only [limit, Sequence.events, linkedTrace, List.length_map, List.length_append, front,
    callTrace, parent_trace_length, List.length_singleton]
  change 18 + 1 + m.ecdhEvents.length + m.route.events.length ≤ _
  cases m.route with
  | reject =>
    simp only [Route.events, linkedTrace, List.length_map, failureTrace, List.length_append,
      parent_trace_length]
    change 18 + 1 + m.ecdhEvents.length + (2 + 1 + 8) ≤ _
    omega
  | publish y =>
    rw [Route.events]
    have success := y.bound
    omega

end Discv5.DeriveKeys.X86_64
