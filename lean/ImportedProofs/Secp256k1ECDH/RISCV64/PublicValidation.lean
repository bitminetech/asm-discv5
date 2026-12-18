import ImportedProofs.Secp256k1ECDH.RISCV64.PublicScalar

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64 (Access)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ValidationTrace.stack {s u : CPU} {events : List (List Access)}
    (h : ValidationTrace s u events) :
    u.reg 2 = s.reg 2 - 400#64 := by
  cases h with
  | invalidPeer _ ready _ _ => exact ready.stack
  | scalar _ _ _ _ _ checked _ => exact checked.sp

theorem ValidationTrace.public {s t u v : CPU} {left right : List (List Access)}
    (l : ValidationTrace s u left) (k : ValidationTrace t v right)
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t) :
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
      have addr : first.pc = second.pc := by rw [ready.pc, peer.pc, p.peer, p.pc]
      have secret := ready.scalarKey.trans (p.key.trans peer.scalarKey.symm)
      rw [start, scalar_public addr secret]

end Discv5.Imported.Secp256k1ECDH.RISCV64
