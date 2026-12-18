import Proofs.Discv5DeriveKeysARM64Loader
import Proofs.Discv5DeriveKeysPermissions

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Discv5.Imported.Secp256k1ECDH

structure Grants (layout : LinkLayout) (s : State) : Prop where
  stackWrite : Writable s.mem (stack s)
  peer : Readable s.mem (buffers s).publicKey
  scalar : Readable s.mem (buffers s).privateKey
  challenge : Readable s.mem (buffers s).salt
  ids : Readable s.mem (buffers s).parties
  output : Writable s.mem (buffers s).output
  image : Readable s.mem (ecdhImage layout s)

theorem Entered.forward {s t : State} (e : Entered s t) (layout : LinkLayout) :
    Forward s.mem (ecdhEntry layout s t).mem := by
  change Forward s.mem t.mem
  rw [e.memory]
  exact (Forward.words s.mem (s.sp - 96#64)
    (fun i => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i)) 12).header (frameSP s) 64 33

theorem keep_readable {s t : State} (kept : Forward s.mem t.mem) {r : Region}
    (read : Readable s.mem r) : Readable t.mem r :=
  ⟨read.valid, fun p hit => kept.read p 1 (read.bytes p hit)⟩

theorem grant_slice {s t : State} (kept : Forward s.mem t.mem) {r : Region}
    (write : Writable s.mem r) (off n : Nat) (fit : off + n ≤ r.bytes) :
    Writable t.mem (regionSlice r off n) := by
  have inside := regionSlice_inside r off n write.valid fit
  refine ⟨⟨regionSlice_valid _ _ _ write.valid fit,
    fun p hit => kept.read p 1 (write.bytes p (inside p hit))⟩, ?_⟩
  intro p hit
  rw [kept.write]
  exact write.writes p (inside p hit)

theorem AtECDH.grants {layout : LinkLayout} {s u : State} (e : AtECDH layout s u)
    (g : Grants layout s) (kept : Forward s.mem u.mem) :
    Writable u.mem (Discv5.Imported.Secp256k1ECDH.ARM64.stack u) ∧
    Writable u.mem (ARM64.output u) ∧ Readable u.mem (ARM64.secret u) ∧
    Readable u.mem (ARM64.input u) ∧ Readable u.mem (ARM64.linked u) := by
  rw [e.stackSlice, e.outputSlice, e.region, ARM64.secret, ARM64.input, e.privateKey, e.publicKey]
  exact ⟨grant_slice kept g.stackWrite _ _ (by change 0 + 1312 ≤ 2160; decide),
    grant_slice kept g.stackWrite _ _ (by change 1336 + 33 ≤ 2160; decide),
    keep_readable kept g.scalar, keep_readable kept g.peer, keep_readable kept g.image⟩

end Discv5.DeriveKeys.ARM64
