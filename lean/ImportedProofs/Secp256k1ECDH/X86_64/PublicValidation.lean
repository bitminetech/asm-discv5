import ImportedProofs.Secp256k1ECDH.X86_64.PublicScalar

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ValidationTrace.stack {s u : Cpu} {a : Authority} {events : List Event}
    (h : ValidationTrace s a u events) :
    u.regs.get .rsp = s.regs.get .rsp - 344#64 ∧ u.ms = none := by
  cases h with
  | invalidPeer _ ready _ => exact ⟨ready.stack, ready.live⟩
  | scalar _ _ _ checked _ => exact ⟨checked.sp, checked.active⟩

theorem ValidationTrace.public {s t u v : Cpu} {a b : Authority} {left right : List Event}
    (l : ValidationTrace s a u left) (k : ValidationTrace t b v right)
    (p : PublicInputs s t) (hs : Resources s a) (ht : Resources t b) :
    left = right := by
  cases l with
  | invalidPeer bad first path =>
    cases k with
    | invalidPeer _ second other =>
      exact path.public other p hs ht
    | scalar valid => rw [← p.peer, bad] at valid; contradiction
  | @scalar first _ _ valid ready path =>
    cases k with
    | invalidPeer bad => rw [p.peer, bad] at valid; contradiction
    | @scalar second _ _ ok peer other =>
      have start := path.public other p hs ht
      have addr : first.rip = second.rip := by rw [ready.pc, peer.pc, p.peer, p.pc]
      have secret := ready.scalar.trans (p.key.trans peer.scalar.symm)
      rw [start, scalar_public addr secret ready.live peer.live]

end Discv5.Imported.Secp256k1ECDH.X86_64
