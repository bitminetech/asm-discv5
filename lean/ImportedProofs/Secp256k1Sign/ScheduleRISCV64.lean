import ImportedProofs.Secp256k1Sign.CopiesRunRISCV64
import Proofs.Discv5IDVerifyRISCV64Schedule

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_append peerWindow_length)

private theorem peerWindow_join {α : Type} {env : Nat → α} {tick first next second : Nat}
    (follows : next = tick + first) :
    peerWindow env tick first ++ peerWindow env next second = peerWindow env tick (first + second) :=
  follows ▸ peerWindow_append env tick first second

@[simp] theorem peerWindow_one {α : Type} (env : Nat → α) (tick : Nat) :
    peerWindow env tick 1 = [env tick] := rfl

def CopyEdge.steps (copy : CopyEdge) (linked : LinkLayout) : Nat :=
  (copy.edge.arguments linked).length + 1 + (7 * copy.size + 2)

def CopyEdge.scheduleOffset (copy : CopyEdge) (linked : LinkLayout) : Nat :=
  (entryPrefix linked).length + match copy with
    | .domain => 0
    | .challenge => (CopyEdge.domain).steps linked
    | .ephemeral => (CopyEdge.domain).steps linked + (CopyEdge.challenge).steps linked
    | .destination => (CopyEdge.domain).steps linked + (CopyEdge.challenge).steps linked + (CopyEdge.ephemeral).steps linked

def CopyEdge.peersAt {layout : TranslatedMemory} {ordinary : Addr → Prop} (copy : CopyEdge)
    (linked : LinkLayout) (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    CopyPeers layout ordinary linked copy :=
  let start := tick + copy.scheduleOffset linked
  let branch := start + (copy.edge.arguments linked).length
  ⟨peerWindow env start (copy.edge.arguments linked).length, peerWindow_length ..,
    env branch, peerWindow env (branch + 1) (7 * copy.size + 2), peerWindow_length ..⟩

theorem CopyEdge.peersAt_contiguous {layout : TranslatedMemory} {ordinary : Addr → Prop} (copy : CopyEdge)
    (linked : LinkLayout) (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    let peers := copy.peersAt linked env tick
    peers.arguments ++ [peers.branch] ++ peers.body =
      peerWindow env (tick + copy.scheduleOffset linked) (copy.steps linked) := by
  simp only [CopyEdge.peersAt, CopyEdge.steps]
  rw [← peerWindow_one env, peerWindow_append]
  apply peerWindow_join
  omega

def digestArgumentsTick (linked : LinkLayout) (tick : Nat) : Nat :=
  tick + (CopyEdge.destination).scheduleOffset linked + (CopyEdge.destination).steps linked

theorem copy_schedules_contiguous {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : LinkLayout) (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    let slots (copy : CopyEdge) := let peers := copy.peersAt linked env tick
      peers.arguments ++ [peers.branch] ++ peers.body
    (((peerWindow env tick (entryPrefix linked).length ++ slots .domain) ++ slots .challenge) ++ slots .ephemeral) ++
      slots .destination = peerWindow env tick (digestArgumentsTick linked tick - tick) := by
  dsimp only
  simp only [CopyEdge.peersAt_contiguous]
  unfold digestArgumentsTick
  simp only [CopyEdge.scheduleOffset, Nat.add_zero]
  repeat rw [peerWindow_join] <;> try omega
  congr 1; omega

end Discv5.IDSign.RISCV64
