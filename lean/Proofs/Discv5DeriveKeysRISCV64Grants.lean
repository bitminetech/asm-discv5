import ImportedProofs.Secp256k1PointAffine.RISCV64.MemoryGrants
import Proofs.Discv5DeriveKeysRISCV64Loader
import Proofs.Discv5DeriveKeysPermissions

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU Memory)
open Crypto.Baseline (Region)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Writable.slice)
open Crypto.Secp256k1.ECDH.RISCV64 (frame peerInput input output)

set_option maxRecDepth 12000

structure Grants (layout : LinkLayout) (s : CPU) : Prop where
  stackRead : Readable s.mem (stack s)
  stackWrite : Writable s.mem (stack s)
  peer : Readable s.mem (buffers s).publicKey
  scalar : Readable s.mem (buffers s).privateKey
  challenge : Readable s.mem (buffers s).salt
  ids : Readable s.mem (buffers s).parties
  output : Writable s.mem (buffers s).output
  image : Readable s.mem (ecdhImage layout s)

theorem Entered.forward {s t : CPU} (e : Entered s t) (layout : LinkLayout) :
    Forward s.mem (ecdhEntry layout s t).mem := by
  change Forward s.mem t.mem
  rw [e.memory]
  have writes (slots : List (Crypto.RISCV64.Reg × Nat)) (m : Memory) :
      Forward m (slots.foldl (Discv5.Reseed.RISCV64.wordFold (frameSP s) s.reg) m) := by
    induction slots generalizing m with
    | nil => exact .refl _
    | cons slot tail ih =>
      rw [List.foldl_cons]
      apply Forward.trans _ (ih _)
      exact (Forward.refl m).store _ _
  have saved : Forward s.mem (saveFrame s) := writes saveLocations s.mem
  exact ((saved.store _ _).store _ _).store _ _

theorem keep_readable {s t : CPU} (kept : Forward s.mem t.mem) {r : Region}
    (read : Readable s.mem r) : Readable t.mem r :=
  ⟨read.extent, read.aligned, fun p hit => kept.read p 1 (read.bytes p hit)⟩

theorem keep_writable {s t : CPU} (kept : Forward s.mem t.mem) {r : Region}
    (write : Writable s.mem r) : Writable t.mem r :=
  ⟨write.extent, write.aligned, fun p hit => (kept.write p 1).trans (write.bytes p hit)⟩

theorem AtECDH.grants {layout : LinkLayout} {s u : CPU} (e : AtECDH layout s u)
    (g : Grants layout s) (kept : Forward s.mem u.mem) :
    Readable u.mem (Crypto.Secp256k1.ECDH.RISCV64.frame u) ∧
    Writable u.mem (Crypto.Secp256k1.ECDH.RISCV64.frame u) ∧
    Writable u.mem (Crypto.Secp256k1.ECDH.RISCV64.output u) ∧ Readable u.mem (Crypto.Secp256k1.ECDH.RISCV64.input u) ∧
    Readable u.mem (Crypto.Secp256k1.ECDH.RISCV64.peerInput u) ∧ Readable u.mem (Supplier.RISCV64.linked u) := by
  rw [e.stackSlice, e.outputSlice, e.region, Crypto.Secp256k1.ECDH.RISCV64.input, Crypto.Secp256k1.ECDH.RISCV64.peerInput,
    show u.reg 11#5 = _ from e.privateKey, show u.reg 10#5 = _ from e.publicKey]
  have low : 0 + 1392 ≤ (Discv5.DeriveKeys.RISCV64.stack s).bytes := by change 1392 ≤ 2256; decide
  have output : 1528 + 33 ≤ (Discv5.DeriveKeys.RISCV64.stack s).bytes := by change 1528 + 33 ≤ 2256; decide
  exact ⟨keep_readable kept (Readable.slice g.stackRead 0 1392 (by decide) low),
    keep_writable kept (Writable.slice g.stackWrite 0 1392 (by decide) low),
    keep_writable kept (Writable.slice g.stackWrite 1528 33 (by decide) output),
    keep_readable kept g.scalar, keep_readable kept g.peer, keep_readable kept g.image⟩

end Discv5.DeriveKeys.RISCV64
