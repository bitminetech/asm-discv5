import ImportedProofs.Secp256k1Sign.RecordSignSiteX86_64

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

def literalRegion (base : Address) : Region := ⟨primePool base,464⟩

structure SignGrant (a : Authority) (state work base : Address) (s : Cpu) : Prop where
  lowerRead : Readable a (stackRegion work 1992)
  lowerWrite : Writable a (stackRegion work 1992)
  key : Readable a (keyRegion state)
  bufferRead : Readable a (workspaceRegion work)
  bufferWrite : Writable a (workspaceRegion work)
  table : Readable a (literalRegion base)
  apart : (stackRegion work 1992).Disjoint (literalRegion base)
  upper : (workspaceRegion work).Disjoint (literalRegion base)
  order : readLimbs (byteView s.mem) (primePool base + 104#64) = Crypto.Secp256k1.PublicKey.orderWords
  reject : canonical (base + 0x8bb#64) = true

theorem order_slice (base : Address) : orderPool base = regionSlice (literalRegion base) 104 32 := by
  simp only [orderPool,regionSlice,literalRegion,primePool,BitVec.add_assoc]
  rfl

variable {state work base : Address} {s : Cpu} {a : Authority}
    (pos : SignPosition state work s) (room : SignSpace state work 1992)
    (grants : SignGrant a state work base s)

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
theorem SignPosition.initial (pc : s.rip = base) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    Initial base a s := by
  have frameValid : (frame s).Valid := by
    rw [pos.frame_window]
    exact regionSlice_valid _ _ _ room.valid (by change 920 + 1064 ≤ 1992;decide)
  have tableValid : (orderPool base).Valid := by
    rw [order_slice]
    exact regionSlice_valid _ 104 32 grants.table.valid (by change 104 + 32 ≤ 464;decide)
  have sub (p : Address) (hp : (orderPool base).Contains p) : (literalRegion base).Contains p := by
    rw [order_slice] at hp
    exact regionSlice_inside _ 104 32 grants.table.valid (by change 104 + 32 ≤ 464;decide) p hp
  have slot : returnSlot s = regionSlice (stackRegion work 1992) 1984 8 := by
    simp only [returnSlot,regionSlice,stackRegion,pos.top]
    congr 1
    bv_omega
  refine ⟨pc,live,
    ⟨frameValid,fun p hp => grants.lowerRead.grant p (pos.frame_inside room _ hp)⟩,
    ⟨frameValid,fun p hp => grants.lowerWrite.grant p (pos.frame_inside room _ hp)⟩,?_,?_,
    ⟨tableValid,fun p hp => grants.table.grant p (sub p hp)⟩,?_,?_,?_,?_,link,grants.reject⟩
  · rw [pos.key_eq];exact grants.key
  · rw [slot]
    have fit : 1984 + 8 ≤ (stackRegion work 1992).bytes := by change 1984 + 8 ≤ 1992;decide
    exact ⟨regionSlice_valid _ _ _ room.valid fit,
      fun p hp => grants.lowerRead.grant _ (regionSlice_inside _ _ _ room.valid fit _ hp)⟩
  · rw [pos.key_eq];exact (pos.frame_inside room).away room.lower_key
  · rw [pos.frame_window,slot]
    exact regionSlices_disjoint _ _ _ _ _ room.valid (by decide) (by change 1984+8 ≤ 1992;decide)
  · exact fun p hit => grants.apart _ ⟨pos.frame_inside room p hit.1,sub p hit.2⟩
  · rw [order_slice]
    simp only [Crypto.P256.ModAdd.X86_64.readLimbs]
    exact grants.order

end Discv5.RecordBuild.X86_64
