import Proofs.Discv5DeriveKeysX86_64Loader
import Proofs.P256ModPow.X86Invocation

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.Secp256k1.ECDH.X86_64 (borrowScope constants)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

private theorem readSlice {r : Region} {a : Authority} (h : Readable r a) (off size : Nat)
    (fits : off + size ≤ r.bytes) : Readable (regionSlice r off size) a :=
  ⟨regionSlice_valid _ _ _ h.extent fits, fun p hit => h.read p (regionSlice_inside _ _ _ h.extent fits p hit)⟩

private theorem writeSlice {r : Region} {a : Authority} (h : Writable r a) (off size : Nat)
    (fits : off + size ≤ r.bytes) : Writable (regionSlice r off size) a :=
  ⟨regionSlice_valid _ _ _ h.extent fits, fun p hit => h.write p (regionSlice_inside _ _ _ h.extent fits p hit)⟩

structure Grants (layout : LinkLayout) (s : Cpu) (a : Authority) : Prop where
  stackRead : Readable (stack s) a
  stackWrite : Writable (stack s) a
  peer : Readable (buffers s).publicKey a
  scalar : Readable (buffers s).privateKey a
  challenge : Readable (buffers s).salt a
  ids : Readable (buffers s).parties a
  output : Writable (buffers s).output a
  image : Readable (ecdhImage layout s) a

def restrict (b : BorrowScope) (a : Authority) : Authority where
  readable p := a.readable p ∧ b.protected p
  writable p := a.writable p ∧ b.exclusive p
  executable p := a.executable p ∧ b.protected p

theorem restrict_scoped (b : BorrowScope) (a : Authority) : ScopedAuthority b (restrict b a) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

theorem restrict_read {b : BorrowScope} {a : Authority} {r : Region}
    (h : Readable r a) (inside : ∀ p, r.Contains p → b.protected p) :
    Readable r (restrict b a) :=
  ⟨h.extent, fun p hit => ⟨(h.read p hit).1, (h.read p hit).2, inside p hit⟩⟩

theorem restrict_write {b : BorrowScope} {a : Authority} {r : Region}
    (h : Writable r a) (inside : ∀ p, r.Contains p → b.exclusive p) :
    Writable r (restrict b a) :=
  ⟨h.extent, fun p hit => ⟨(h.write p hit).1, (h.write p hit).2, inside p hit⟩⟩

variable {layout : LinkLayout} {s u : Cpu} {a : Authority}

theorem AtECDH.linkSlot (e : AtECDH layout s u) :
    Crypto.Secp256k1.ECDH.X86_64.returnSlot u = regionSlice (Discv5.DeriveKeys.X86_64.stack s) 1264 8 := by
  rw [Crypto.Secp256k1.ECDH.X86_64.returnSlot, e.stack]
  unfold regionSlice Discv5.DeriveKeys.X86_64.stack
  congr 1
  bv_omega

theorem AtECDH.linkSeparate (e : AtECDH layout s u) (h : Layout s) :
    (Crypto.Secp256k1.ECDH.X86_64.output u).Disjoint (Crypto.Secp256k1.ECDH.X86_64.returnSlot u) := by
  rw [e.linkSlot, e.outputSlice]
  exact fun p pair => regionSlices_disjoint _ 1264 8 1296 33 h.valid
    (by decide) (by change 1296 + 33 ≤ 2088; decide) p ⟨pair.2, pair.1⟩

theorem AtECDH.grants (e : AtECDH layout s u) (g : Grants layout s a) :
    let child := restrict (borrowScope u.rip u) a
    Readable (Crypto.Secp256k1.ECDH.X86_64.frame u) child ∧
    Writable (Crypto.Secp256k1.ECDH.X86_64.frame u) child ∧
    Writable (Crypto.Secp256k1.ECDH.X86_64.output u) child ∧ Readable (Crypto.Secp256k1.ECDH.X86_64.input u) child ∧
    Readable (Crypto.Secp256k1.ECDH.X86_64.peerInput u) child ∧ Readable (Crypto.Secp256k1.ECDH.X86_64.constants u.rip) child ∧ Readable (Crypto.Secp256k1.ECDH.X86_64.returnSlot u) child := by
  have low : 0 + 1264 ≤ (Discv5.DeriveKeys.X86_64.stack s).bytes := by change 1264 ≤ 2088; decide
  refine ⟨restrict_read ?_ (fun _ hp => .inr (.inl hp)),
    restrict_write ?_ (fun _ hp => .inl hp), restrict_write ?_ (fun _ hp => .inr hp),
    restrict_read ?_ (fun _ hp => .inl (.inr (.inr (.inr (.inl hp))))),
    restrict_read ?_ (fun _ hp => .inl (.inr (.inr (.inr (.inr hp))))),
    restrict_read ?_ (fun _ hp => .inl (.inr (.inr (.inl hp)))),
    restrict_read ?_ (fun _ hp => .inl (.inr (.inl hp)))⟩
  · rw [e.stackSlice]; exact readSlice g.stackRead _ _ low
  · rw [e.stackSlice]; exact writeSlice g.stackWrite _ _ low
  · rw [e.outputSlice]; exact writeSlice g.stackWrite _ _ (by change 1296 + 33 ≤ 2088; decide)
  · rw [Crypto.Secp256k1.ECDH.X86_64.input, e.privateKey]; exact g.scalar
  · rw [Crypto.Secp256k1.ECDH.X86_64.peerInput, e.publicKey]; exact g.peer
  · have grant : Readable (linked u) a := e.region.symm ▸ g.image
    exact readSlice grant 0x2228 400 (by change 0x2228 + 400 ≤ 0x23b8; decide)
  · rw [e.linkSlot]; exact readSlice g.stackRead _ _ (by change 1264 + 8 ≤ 2088; decide)

end Discv5.DeriveKeys.X86_64
