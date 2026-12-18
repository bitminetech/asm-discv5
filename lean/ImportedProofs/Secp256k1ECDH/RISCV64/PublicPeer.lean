import ImportedProofs.Secp256k1ECDH.RISCV64.PublicLift

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.X25519.Invert.RISCV64 (observations)
open Secp256k1LiftX.RISCV64 (fragment_trace)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem PublicInputs.prefix_eq {s t : CPU} (p : PublicInputs s t) : liftEvents s = liftEvents t := by
  have frame : observations enterFrame s = observations enterFrame t := by
    have same : PublicFlow [2] s t := ⟨p.pc, by simpa using p.stack⟩
    exact fragment_trace same (by decide +kernel)
  have jump (u : CPU) : observations callSequence (entered u) =
      [[Access.fetch (u.pc + 28#64) 2], [.fetch (u.pc + 28#64 + 2#64) 2],
       [.fetch (u.pc + 28#64 + 2#64 + 2#64) 2], [.fetch (u.pc + 28#64 + 2#64 + 2#64 + 2#64) 2],
       [.fetch (u.pc + 28#64 + 2#64 + 2#64 + 2#64 + 2#64) 4]] := by
    have shape (q : CPU) : observations callSequence q =
        [[Access.fetch q.pc 2], [.fetch (q.pc + 2#64) 2], [.fetch (q.pc + 2#64 + 2#64) 2],
         [.fetch (q.pc + 2#64 + 2#64 + 2#64) 2],
         [.fetch (q.pc + 2#64 + 2#64 + 2#64 + 2#64) 4]] := rfl
    rw [shape, entered, (enter_effect u).pc]
  rw [liftEvents, liftEvents, frame, jump, jump, p.pc]

private theorem gate_public {s t : CPU} (pc : s.pc = t.pc) :
    observations [gate] s = observations [gate] t := by
  change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
  rw [pc]

theorem PeerTrace.public {s t u v : CPU} {left right : List (List Access)}
    (ls : PeerTrace s u left) (lt : PeerTrace t v right)
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t) :
    left = right := by
  obtain ⟨l, _, resS, childS, formS, _⟩ := ls
  obtain ⟨r, _, resT, childT, formT, _⟩ := lt
  have initial := p.prefix_eq
  have pair := p.lift hs ht initial childS childT resS.pc resT.pc
  have pc : l.pc = r.pc := by rw [resS.pc, resT.pc, p.pc]
  rw [formS, formT, pair, gate_public pc]

end Discv5.Imported.Secp256k1ECDH.RISCV64
