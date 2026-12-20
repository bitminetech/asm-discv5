import Proofs.Discv5DeriveKeysRISCV64PeerTrace
import Proofs.Discv5DeriveKeysRISCV64SupplierSerial
import ImportedProofs.Secp256k1Sign.LinuxConsumers
import ImportedProofs.Secp256k1Sign.LinuxUnique

namespace Discv5.DeriveKeys.Supplier.RISCV64
open Crypto.Secp256k1.ECDH.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay Images)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64 (UserDecodeProfile)
open Discv5.DeriveKeys.RISCV64 (LinkLayout AtECDH Layout Public)
open Discv5.IDSign.RISCV64.Linux (ecdh)

set_option maxRecDepth 30000
set_option maxHeartbeats 3600000
attribute [local irreducible] initialKey nativeResult

variable {base : Addr} {s t one two u v : CPU} {m : RegisterMachine}
  {xs ys : List (List Access)}

structure Boundary (base continuation : Addr) : Prop where
  valid : ∀ i, (codeRegion base i).Valid
  away : ∀ i, ¬ (codeRegion base i).Contains continuation

theorem Boundary.done {pc : Addr} (b : Boundary base pc) (last : s.pc = pc) :
    ∀ r op, (imagesAt base).fetch r s ≠ some op := by
  intro r op fetched
  unfold Images.fetch at fetched
  obtain ⟨localOp,d,_⟩ := Option.bind_eq_some_iff.mp fetched
  let start := (imagesAt base).address r
  let off := (s.pc - start).toNat
  have fits : off + localOp.width ≤ byteLength ((imagesAt base).bytes r) :=
    (imagesAt base).decode_extent d
  apply b.away r
  rw [← last]
  have here : start + BitVec.ofNat 64 off = s.pc := address_reconstruct _ _
  exact here ▸ (caller_region_contains_offset (codeRegion base r) (b.valid r) off
    (show off < byteLength ((imagesAt base).bytes r) + 2 by omega))

theorem paired_returns {layout : LinkLayout} (profile : UserDecodeProfile m)
    (a : Nested base one) (b : Nested base two)
    (l : Boundary base (one.reg 1#5)) (r : Boundary base (two.reg 1#5))
    (left : AtECDH layout s one) (right : AtECDH layout t two)
    (ls : Layout s) (lt : Layout t) (h : Public s t)
    (runA : Replay (imagesAt base) one xs u) (outA : Returned one u)
    (runB : Replay (imagesAt base) two ys v) (outB : Returned two v) :
    xs = ys := by
  obtain ⟨pk,sk⟩ := arguments left ls
  obtain ⟨pk2,tk⟩ := arguments right lt
  have publicEntry : Discv5Peer.PublicEntry one two := by
    constructor
    · rw [left.pc,right.pc,h.pc]
    · change one.reg 2 = two.reg 2
      rw [left.stack,right.stack,h.frame]
    · change one.reg 1 = two.reg 1
      rw [left.link,right.link,h.pc]
    · change one.reg 10 = two.reg 10
      rw [left.publicKey,right.publicKey,h.pointers]
    · change one.reg 11 = two.reg 11
      rw [left.privateKey,right.privateKey,h.pointers]
    · change one.reg 12 = two.reg 12
      rw [left.out,right.out,h.workspace]
    · exact pk.trans (h.disclosure.peer.trans pk2.symm)
  obtain ⟨_,_,_,first,second,hx,hy⟩ := Discv5Peer.peer_paths a.entry b.entry
    a.loader b.loader publicEntry (by rw [pk,sk,tk];exact after_peer h.disclosure)
    a.padding b.padding
  exact ((ecdh base).unique profile a.entry.loaded runA first (l.done outA.pc) (l.done hx)).1.trans
    ((ecdh base).unique profile b.entry.loaded second runB (r.done hy) (r.done outB.pc)).1

end Discv5.DeriveKeys.Supplier.RISCV64
