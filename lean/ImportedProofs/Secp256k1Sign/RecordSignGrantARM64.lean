import ImportedProofs.Secp256k1Sign.RecordSignSiteARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Secp256k1.Sign (Within OutputArea)
open Crypto.Secp256k1.Sign.ARM64 (frame privateStack localBase input messageBuffer resultBuffer CallerLayout)
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

open Crypto.Baseline (Authority)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.Sign.ARM64 (Initial primePool orderPool)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModPow.ARM64 (mask_aligned)

def literalRegion (base : Address) : Region := ⟨primePool base,464⟩

structure SignGrant (state work base : Address) (s : State) : Prop where
  lowerRead : Readable s.mem (stackRegion work 2032)
  lowerWrite : Writable s.mem (stackRegion work 2032)
  key : Readable s.mem (keyRegion state)
  bufferRead : Readable s.mem (workspaceRegion work)
  bufferWrite : Writable s.mem (workspaceRegion work)
  table : Readable s.mem (literalRegion base)
  apart : (stackRegion work 2032).Disjoint (literalRegion base)
  upper : (workspaceRegion work).Disjoint (literalRegion base)
  order : readLimbs s.mem (primePool base + 104#64) = Crypto.Secp256k1.PublicKey.orderWords

theorem order_slice (base : Address) : orderPool base = regionSlice (literalRegion base) 104 32 := by
  simp only [orderPool,regionSlice,literalRegion,primePool,BitVec.add_assoc]
  rfl

variable {state work base : Address} {s : State}
    (pos : SignPosition state work s) (room : SignSpace state work 2032)
    (grants : SignGrant state work base s)

include grants in
theorem SignGrant.clear (k : Nat) (fit : k + 32 ≤ 464) :
    Crypto.Secp256k1.Sign.Clear (primePool base + BitVec.ofNat 64 k) (work+1712) := by
  intro j
  have inside := caller_region_contains_offset _ grants.table.valid (k+j.val) (by change k+j.val < 464;omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at inside
  have resultValid : (resultRegion work).Valid :=
    regionSlice_valid _ 1712 64 grants.bufferWrite.valid (by change 1712 + 64 ≤ 2112;decide)
  have far := caller_outside_delta _ resultValid _ (fun hit => grants.upper _ ⟨regionSlice_inside _ 1712 64
    grants.bufferWrite.valid (by change 1712 + 64 ≤ 2112;decide) _ hit,inside⟩)
  exact Nat.le_trans (by decide : 32 ≤ 64) far

include pos room grants in
theorem SignPosition.initial (pc : s.pc = base) (live : s.status = .Running) :
    Initial base s := by
  have frameValid : (frame s).Valid := by
    rw [pos.frame_window]
    exact regionSlice_valid _ _ _ room.valid (by change 928 + 1104 ≤ 2032;decide)
  have tableValid : (orderPool base).Valid := by
    rw [order_slice]
    exact regionSlice_valid _ 104 32 grants.table.valid (by change 104 + 32 ≤ 464;decide)
  have sub (p : Address) (hp : (orderPool base).Contains p) : (literalRegion base).Contains p := by
    rw [order_slice] at hp
    exact regionSlice_inside _ 104 32 grants.table.valid (by change 104 + 32 ≤ 464;decide) p hp
  have aligned := room.aligned
  rw [← pos.top] at aligned
  refine ⟨pc,live,beq_iff_eq.mpr (mask_aligned _ aligned),?_,
    ⟨frameValid,fun p hp => grants.lowerRead.read p (pos.frame_inside room _ hp)⟩,
    ⟨frameValid,fun p hp => grants.lowerWrite.write p (pos.frame_inside room _ hp)⟩,
    ⟨tableValid,fun p hp => grants.table.read p (sub p hp)⟩,?_,?_,?_⟩
  · rw [pos.key_eq];exact grants.key
  · rw [pos.key_eq];exact (pos.frame_inside room).away room.lower_key
  · exact fun p hit => grants.apart _ ⟨pos.frame_inside room p hit.1,sub p hit.2⟩
  · rw [order_slice]
    exact grants.order

end Discv5.RecordBuild.ARM64
