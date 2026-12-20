import ImportedProofs.Secp256k1Sign.RecordStable
import ImportedProofs.Secp256k1Sign.RecordSignLoaderX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Secp256k1.Sign (Within OutputArea)
open Crypto.Secp256k1.Sign.X86_64 (frame privateStack localBase input messageBuffer resultBuffer CallerLayout spills_base)
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

open Crypto.Baseline (Authority)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.Sign.X86_64 (Initial primePool orderPool returnSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256 (regionSlices_disjoint)

open Crypto.ARM64.Imported (caller_region_read)
open Crypto.Secp256k1.Sign (SourceTable)
open Crypto.Secp256k1.Sign.X86_64 (Loader ScalarContext MacImages destination SameImage macSystem Allowed)


def signLocal (work : Address) := work - 8#64 - 1064#64

structure ImageState (work : Address) (s t : Cpu) : Prop where
  outside : ∀ q, ¬storage work 1992 56 q → (byteView t.mem).cells q = (byteView s.mem).cells q

structure Mounted (a : Authority) (state work base : Address) (s : Cpu) : Prop where
  grant : SignGrant a state work base s
  separate : ∀ q, (literalRegion base).Contains q → ¬storage work 1992 56 q
  constants : SourceTable (byteView s.mem) (primePool base)
  scalar : ∀ t, ImageState work s t → ScalarContext .linux base a (signLocal work) (primePool base + 104#64) t
  mac : ∀ t, ImageState work s t → MacImages false (macSystem .linux) (base + destination .linux .mac) (signLocal work) t a
  hmac : canonical (base + destination .linux .mac) = true
  link : ∀ j, canonical (base + BitVec.ofNat 64
    (Crypto.Secp256k1.Sign.X86_64.site (Crypto.Secp256k1.Sign.X86_64.macSite j)) + 5#64) = true
  target : canonical (base + 0x784#64) = true
  exitTarget : canonical (base + 0x7b6#64) = true
  retry : canonical (base + 0x3ab#64) = true

variable {state work base : Address} {s t u : Cpu} {a : Authority}
    (pos : SignPosition state work t) (room : SignSpace state work 1992)
    (kept : RecordBuild.Stable work 1992 56 (byteView s.mem) (byteView t.mem))

include pos in
theorem SignPosition.local_address : localBase t = signLocal work := by
  rw [localBase,pos.top,signLocal]

include pos room kept in
theorem SignPosition.image_state (same : SameImage t u) : ImageState work s u := by
  have far (q : Address) (off : ¬storage work 1992 56 q) :
      48 ≤ (q - (t.regs.get .rsp - 48#64)).toNat := by
    have lower : 56 ≤ (q - (work - BitVec.ofNat 64 56)).toNat :=
      Nat.le_of_not_gt (fun hit => off (storage_slice room 56 (by decide) q hit))
    rw [pos.top]
    bv_omega
  exact ⟨fun q off => (same q (far q off)).trans (kept.outside q off)⟩

variable (assets : Mounted a state work base s)
include assets kept in
theorem Mounted.table : TableKept (primePool base) (byteView s.mem) (byteView t.mem) :=
  ⟨assets.grant.table.valid,fun q h => kept.outside _ (assets.separate q h)⟩

include assets kept in
theorem Mounted.grants : SignGrant a state work base t := by
  have g := assets.grant
  have table : TableKept (primePool base) (byteView s.mem) (byteView t.mem) := assets.table kept
  exact {g with order := (table.word 104 (by decide)).trans g.order}

include assets kept pos room in
theorem Mounted.images : SignImages a base t := by
  have table : TableKept (primePool base) (byteView s.mem) (byteView t.mem) := assets.table kept
  refine ⟨table.source assets.constants,?_,?_,assets.hmac,assets.link,assets.target,assets.exitTarget,assets.retry⟩
  · rw [pos.local_address]
    exact fun u same => assets.scalar u (pos.image_state room kept same)
  · rw [pos.local_address]
    exact fun u same => assets.mac u (pos.image_state room kept same)

end Discv5.RecordBuild.X86_64
