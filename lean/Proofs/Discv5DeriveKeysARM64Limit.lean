import Proofs.Discv5DeriveKeysARM64First

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length entryStepBound)
open Crypto.HKDFSHA256.ARM64 (expandStepBound)
open Discv5.Imported.Secp256k1ECDH.ARM64 (instructionLimit)

attribute [local irreducible] entryStepBound expandStepBound instructionLimit
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

variable {s t : State} {layout : LinkLayout} {h : Resources layout s}

def limit := instructionLimit + entryStepBound 63 33 + expandStepBound 32 90 + 272

theorem Success.bound (y : Success h t) :
    y.events.length ≤ entryStepBound 63 33 + expandStepBound 32 90 + 246 := by
  have first := y.extractRun.bound
  change y.extractEvents.length ≤ entryStepBound (inputs s).challenge.toArray.size
    (shared s t).size + 5 at first
  rw [(inputs s).challenge.size_toArray, y.extractReady.length] at first
  have second := y.count
  simp only [Success.events, List.length_append, Setup.observations, copyEvents_length,
    y.saltMove.native.length, y.labelMove.native.length, y.idMove.native.length,
    ending_length, decodedEvents_length, List.length_singleton]
  change 9 + 1 + 81 + (12 + 1) + y.extractEvents.length + (9 + 1) + 32 + (2 + 1) +
    52 + (15 + 1) + y.expandEvents.length + 14 ≤ _
  omega

theorem Sequence.bound (m : Sequence h t) : m.events.length ≤ limit := by
  have first := m.ecdh.bound
  simp only [limit, Sequence.events, startEvents, branchEvents, List.length_append,
    decodedEvents_length, List.length_singleton]
  change 22 + 1 + m.ecdhEvents.length + (2 + 1) + m.route.events.length ≤ _
  cases m.route with
  | reject =>
    rw [Route.events, decodedEvents_length, show leave.length = 8 by rfl]
    omega
  | publish y =>
    rw [Route.events]
    have success := y.bound
    omega

end Discv5.DeriveKeys.ARM64
