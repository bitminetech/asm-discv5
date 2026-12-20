import Proofs.Discv5DeriveKeysX86_64PublicInputs
import Proofs.Discv5DeriveKeysSupplierDisclosure
import Proofs.Discv5DeriveKeysX86_64SupplierPair


namespace Crypto.Secp256k1.ECDH.X86_64.Discv5Peer
open X86 Crypto.Baseline
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 26000
set_option maxHeartbeats 7000000
attribute [local irreducible] LiftX.lift initialKey

private theorem code_held {base : Val} (c : Call base) (i : Image) (j : Nat)
    (inside : j < byteLength ((family base).bytes i)) :
    (borrowScope base c.cpu).protected ((family base).address i + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) j inside⟩)

theorem scheduled_pair {base : BitVec 64} (a b : Call base)
    (envA : Call.Environment a) (envB : Call.Environment b)
    (same : PublicEntry a.cpu b.cpu)
    (allowed : (basePoint (initialKey a.cpu)).isSome = true →
      valid (inputValue a.cpu) = valid (inputValue b.cpu)) :
    ∃ u v events cost, specification.costed a envA () events u cost ∧
      specification.costed b envB () events v cost := by
  obtain ⟨_,_,events,pathA,pathB,_,_⟩ := peer_paths a b same allowed
  obtain ⟨memA, runA, _⟩ := pathA.scheduled envA a.permissions (code_held a) 0 a.cpu.mem (KeepsBorrowed.refl _ _)
  obtain ⟨memB, runB, _⟩ := pathB.scheduled envB b.permissions (code_held b) 0 b.cpu.mem (KeepsBorrowed.refl _ _)
  exact ⟨_, _, events, events.length, ⟨by simpa using runA, rfl⟩, ⟨by simpa using runB, rfl⟩⟩

end Crypto.Secp256k1.ECDH.X86_64.Discv5Peer

namespace Discv5.DeriveKeys.Supplier.X86_64
open Crypto.Secp256k1.ECDH.X86_64
open Discv5.DeriveKeys.X86_64

theorem entered_pair {base : BitVec 64} {layout : LinkLayout} {s t}
    (a b : Call base) (envA : Call.Environment a) (envB : Call.Environment b)
    (left : AtECDH layout s a.cpu) (right : AtECDH layout t b.cpu)
    (ls : Layout s) (lt : Layout t)
    (h : Public s t) :
    ∃ u v events cost, specification.costed a envA () events u cost ∧
      specification.costed b envB () events v cost := by
  obtain ⟨pk,sk⟩ := arguments left ls
  obtain ⟨pk2,tk⟩ := arguments right lt
  have publicEntry : Discv5Peer.PublicEntry a.cpu b.cpu := by
    constructor
    · rw [left.stack,right.stack,h.frame]
    · rw [left.publicKey,right.publicKey,h.pointers]
    · rw [left.privateKey,right.privateKey,h.pointers]
    · rw [left.out,right.out,h.workspace]
    · exact pk.trans (h.disclosure.peer.trans pk2.symm)
  apply Discv5Peer.scheduled_pair _ _ _ _ publicEntry
  rw [pk,sk,tk]
  exact after_peer h.disclosure

end Discv5.DeriveKeys.Supplier.X86_64
