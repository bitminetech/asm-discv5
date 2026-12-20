import Proofs.Discv5DeriveKeysX86_64Grants

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.Secp256k1.ECDH.X86_64 renaming family → familyAt
open Crypto.Secp256k1.ECDH.X86_64 (Initial Placement TableValues borrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Secp256k1.ECDHImage.X86_64 (affineTarget)

set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

structure ECDHPlatform (layout : LinkLayout) (s : Cpu) (a : Authority) : Prop where
  image : ECDHImage layout s
  code : ∀ i, CodeAuthority ((familyAt (ecdhBase layout s)).bytes i)
    ((familyAt (ecdhBase layout s)).address i) a
  link : canonical (s.rip + 0x4a#64) = true
  address : ∀ off : Nat, off ≤ affineTarget + 0x1600 →
    canonical (ecdhBase layout s + BitVec.ofNat 64 off) = true

theorem limb_view (m : Mem) (p : Val) :
    readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
  simp only [readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]

variable {layout : LinkLayout} {s u : Cpu} {a : Authority}

theorem AtECDH.executable (e : AtECDH layout s u) (host : ECDHPlatform layout s a)
    (i : Crypto.Secp256k1.ECDH.X86_64.Image) : CodeAuthority ((familyAt u.rip).bytes i)
      ((familyAt u.rip).address i) (restrict (borrowScope u.rip u) a) := by
  have original : CodeAuthority ((familyAt u.rip).bytes i) ((familyAt u.rip).address i) a := by
    rw [e.pc]; exact host.code i
  have valid : (X86_64.linked u).Valid := e.region.symm ▸ host.image.valid
  have inside := routineBound_of_valid (s := u) valid i
  constructor
  · intro j hj
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ inside.1 j hj
    exact ⟨(original.code j hj).1, (original.code j hj).2, .inl (.inl ⟨i,hit⟩)⟩
  · exact fun p executable write => original.separate p executable.1 write.1

theorem AtECDH.initial (e : AtECDH layout s u) (h : Layout s)
    (g : Grants layout s a) (host : ECDHPlatform layout s a) (live : u.ms = none) :
    Initial u.rip (restrict (borrowScope u.rip u) a) u := by
  obtain ⟨read,write,dst,key,peer,table,link⟩ := e.grants g
  obtain ⟨so,sk,sp,ok,op⟩ := e.separated h
  have valid : (linked u).Valid := e.region.symm ▸ host.image.valid
  have tableIn := regionSlice_inside _ 0x2228 400 valid (by change 0x2228 + 400 ≤ 0x23b8;decide)
  have apart : (Discv5.DeriveKeys.X86_64.stack s).Disjoint (linked u) := e.region.symm ▸ host.image.apart
  have stackIn := regionSlice_inside _ 0 1264 h.valid (by change 1264 ≤ 2088; decide)
  have outIn := regionSlice_inside _ 1296 33 h.valid (by change 1296 + 33 ≤ 2088; decide)
  refine ⟨rfl,live,⟨read.extent,read.read⟩,⟨write.extent,write.write⟩,⟨peer.extent,peer.read⟩,
    sp,op,⟨key.extent,key.read⟩,⟨dst.extent,dst.write⟩,⟨link.extent,link.read⟩,⟨table.extent,table.read⟩,
    sk,so,?_,?_,?_,e.linkSeparate h,?_,?_,?_,?_,e.loaded host.image,e.executable host⟩
  · rw [e.stackSlice,e.linkSlot]
    exact regionSlices_disjoint _ _ _ _ _ h.valid (by decide) (by change 1264 + 8 ≤ 2088;decide)
  · rw [e.stackSlice]
    exact fun p hit => apart p ⟨stackIn p hit.1,tableIn p hit.2⟩
  · exact fun p hit => ok p ⟨hit.2,hit.1⟩
  · rw [e.outputSlice]
    exact fun p hit => apart p ⟨outIn p hit.1,tableIn p hit.2⟩
  · exact (e.constants host.image).order
  · change canonical (Discv5.Imported.Secp256k1LiftX.X86_64.returnPC u) = true
    rw [e.link]; exact host.link
  · rw [e.pc]
    exact host.address 299 (by decide)

theorem AtECDH.placement (e : AtECDH layout s u) (h : Layout s)
    (host : ECDHPlatform layout s a)
    (entry : Initial u.rip (restrict (borrowScope u.rip u) a) u) :
    Placement u.rip (restrict (borrowScope u.rip u) a) u := by
  have valid : (linked u).Valid := e.region.symm ▸ host.image.valid
  refine ⟨(e.bounds h).2,(e.bounds h).1,?_,?_,?_⟩
  · rw [e.pc]
    exact host.address
  · exact fun r => (routineBound_of_valid (s := u) valid (.multiply r)).1
  · intro p hit writable
    rcases writable.2 with stk | out
    · exact entry.frameTable p ⟨stk,hit⟩
    · exact entry.outputTable p ⟨out,hit⟩

theorem AtECDH.tables (e : AtECDH layout s u) (image : ECDHImage layout s) :
    TableValues u.rip u := by
  have tab := e.constants image
  refine ⟨tab.modulus,?_,?_,?_,tab.inverseExponent⟩
  · rw [byteView_read64]
    change ((byteView u.mem).read64 (u.rip + 0x2228#64 + 32#64)).toNat = _
    rw [tab.inverse]; rfl
  · change (Crypto.P256.ModAdd.ARM64.readLimbs (byteView u.mem) (u.rip + 0x2228#64 + 40#64)).value = _
    rw [tab.one];decide +kernel
  · change (Crypto.P256.ModAdd.ARM64.readLimbs (byteView u.mem) (u.rip + 0x2228#64 + 272#64)).value = _
    rw [tab.triple];decide +kernel

end Discv5.DeriveKeys.X86_64
