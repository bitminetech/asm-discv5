import ImportedProofs.Secp256k1ECDH.ARM64.PublicScalar

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.ARM64.Imported (InstructionObservation)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ValidationTrace.stack {s u : State} {events : List InstructionObservation}
    (h : ValidationTrace s u events) :
    u.sp = s.sp - 384#64 ∧ u.status = .Running := by
  cases h with
  | invalidPeer _ ready _ => exact ⟨ready.stack, ready.live⟩
  | scalar _ _ _ checked _ => exact ⟨checked.sp, checked.active⟩

theorem ValidationTrace.public {s t u v : State} {left right : List InstructionObservation}
    (l : ValidationTrace s u left) (k : ValidationTrace t v right)
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t) :
    left = right := by
  cases l with
  | invalidPeer bad first path =>
    cases k with
    | invalidPeer _ second other =>
      exact path.public other first second p hs ht
    | scalar valid => rw [← p.peer, bad] at valid; contradiction
  | @scalar first _ _ valid ready path =>
    cases k with
    | invalidPeer bad => rw [p.peer, bad] at valid; contradiction
    | @scalar second _ _ ok peer other =>
      have start := path.public other ready peer p hs ht
      rw [start, scalar_public p hs ht ready peer path other valid ok]

end Discv5.Imported.Secp256k1ECDH.ARM64
