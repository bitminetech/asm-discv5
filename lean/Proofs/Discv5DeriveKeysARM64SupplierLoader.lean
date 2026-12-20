import Proofs.Discv5DeriveKeysARM64SupplierFirst
import Proofs.Discv5DeriveKeysARM64Grants

namespace Discv5.DeriveKeys.Supplier.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset codeLoaded_iff read8_of_cell)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.Secp256k1.ECDH.ARM64
open Discv5.DeriveKeys.ARM64 (LinkLayout AtECDH Layout Grants stack buffers ecdhBase)

set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

/-- All executable mappings and the entire 400-byte curve pool are checked
    against the supplier's current images, at the call target selected by the
    actual Discovery wrapper. The stack is the enclosing 2160-byte loan. -/
structure Mapped (layout : LinkLayout) (s : State) : Prop where
  aligned : (ecdhBase layout s).toNat % 8 = 0
  bounds : Boundary (ecdhBase layout s) (s.pc + 0x5c#64)
  apart : ∀ i, (stack s).Disjoint (codeRegion (ecdhBase layout s) i)
  loaded : ∀ i, (imagesAt (ecdhBase layout s) i).CodeLoaded s.mem
  pool : Readable s.mem (constants (ecdhBase layout s))
  separate : (stack s).Disjoint (constants (ecdhBase layout s))
  table : FieldConstants s.mem (constants (ecdhBase layout s)).base

variable {s u : State} {layout : LinkLayout}

theorem Mapped.code (m : Mapped layout s) (e : AtECDH layout s u) (i : Image) :
    (imagesAt (ecdhBase layout s) i).CodeLoaded u.mem := by
  obtain ⟨aligned,fit,bytes⟩ := codeLoaded_iff.mp (m.loaded i)
  refine codeLoaded_iff.mpr ⟨aligned,fit,?_⟩
  intro j hj
  have inside := caller_region_contains_offset _ (m.bounds.valid i) j hj
  have eq := e.outside _ fun hit => m.apart i _ ⟨hit,inside⟩
  simp only [codeRegion] at eq
  obtain ⟨byte,perm,notLazy⟩ := bytes j hj
  refine ⟨(read8_of_cell _ eq).trans byte,?_,?_⟩
  · unfold Arm64.Memory.perm
    rw [eq]
    exact perm
  · unfold Arm64.Memory.isLazyFree
    rw [eq]
    exact notLazy

theorem Mapped.literals (m : Mapped layout s) (e : AtECDH layout s u) :
    FieldConstants u.mem (constants (ecdhBase layout s)).base :=
  m.table.keep m.pool.valid fun p hit => e.outside p fun h => m.separate p ⟨h,hit⟩

theorem Mapped.entry (m : Mapped layout s) (e : AtECDH layout s u)
    (h : Layout s) (g : Grants layout s) (kept : Forward s.mem u.mem)
    (live : u.status = .Running) : Initial (ecdhBase layout s) u := by
  obtain ⟨stk,dst,key,peer⟩ := e.grants g kept
  obtain ⟨so,sk,sp,ok,op⟩ := e.separated h
  have stackIn := regionSlice_inside _ 0 1312 h.valid (by change 1312 ≤ 2160; decide)
  have outIn := regionSlice_inside _ 1336 33 h.valid (by change 1336 + 33 ≤ 2160; decide)
  have frameSlice : frame u = regionSlice (stack s) 0 1312 := e.stackSlice
  have outSlice : Crypto.Secp256k1.ECDH.ARM64.output u = regionSlice (stack s) 1336 33 := e.outputSlice
  refine ⟨e.pc,live,beq_iff_eq.mpr (Crypto.P256.ModPow.ARM64.mask_aligned _ (e.bounds h).2),
    ⟨peer.valid,peer.bytes⟩,?_,sp,?_,⟨key.valid,key.bytes⟩,⟨dst.valid,dst.writes⟩,
    ⟨stk.valid,stk.bytes⟩,⟨stk.valid,stk.writes⟩,
    ⟨m.pool.valid,fun p hit => kept.read p 1 (m.pool.read p hit)⟩,sk,so,?_,?_,?_,?_,m.code e⟩
  · rw [peerInput,e.publicKey]
    exact h.buffersValid.align.2.1
  · exact fun p hit => op p ⟨hit.2,hit.1⟩
  · rw [frameSlice]
    exact fun p hit => m.separate p ⟨stackIn p hit.1,hit.2⟩
  · exact fun p hit => ok p ⟨hit.2,hit.1⟩
  · rw [outSlice]
    exact fun p hit => m.separate p ⟨outIn p hit.1,hit.2⟩
  · rw [(m.literals e).order]
    rfl

theorem Mapped.tables (m : Mapped layout s) (e : AtECDH layout s u) :
    TableValues (ecdhBase layout s) u := by
  have tab := m.literals e
  refine ⟨tab.modulus,?_,?_,?_,?_⟩
  · rw [tab.inverse];rfl
  · rw [tab.one];decide +kernel
  · rw [tab.triple];decide +kernel
  · rw [tab.inverseExponent];decide +kernel

theorem Mapped.placement (m : Mapped layout s) (e : AtECDH layout s u)
    (h : Layout s) : Placement (ecdhBase layout s) u := by
  have align := m.aligned
  have frameSlice : frame u = regionSlice (stack s) 0 1312 := e.stackSlice
  have inside := regionSlice_inside _ 0 1312 h.valid (by change 1312 ≤ 2160; decide)
  refine ⟨(e.bounds h).1,by omega,?_,m.bounds.valid (.affine (.leaf .exponentiate)),
    m.bounds.valid (.affine (.leaf .multiply)),?_,?_⟩
  · simp only [constants,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [frameSlice]
    exact fun p hit => m.apart (.affine (.leaf .exponentiate)) p ⟨inside p hit.1,hit.2⟩
  · rw [frameSlice]
    exact fun p hit => m.apart (.affine (.leaf .multiply)) p ⟨inside p hit.1,hit.2⟩

private theorem readablePart {mem : Arm64.Memory} {r : Region}
    (h : Readable mem r) (off n : Nat) (fit : off + n ≤ r.bytes) :
    Readable mem (regionSlice r off n) :=
  ⟨regionSlice_valid _ _ _ h.valid fit,fun p hit =>
    h.read p (regionSlice_inside _ _ _ h.valid fit _ hit)⟩

private theorem apartPart {r work : Region} (h : work.Disjoint r) (ok : r.Valid)
    (off n : Nat) (fit : off + n ≤ r.bytes) : work.Disjoint (regionSlice r off n) :=
  fun p hit => h p ⟨hit.1,regionSlice_inside _ _ _ ok fit _ hit.2⟩

theorem Mapped.lift (m : Mapped layout s) (e : AtECDH layout s u)
    (h : Layout s) (entry : Initial (ecdhBase layout s) u) :
    LiftRequirements (ecdhBase layout s) u := by
  let base := ecdhBase layout s
  have align : base.toNat % 8 = 0 := m.aligned
  have tab := m.literals e
  have frameSlice : frame u = regionSlice (stack s) 0 1312 := e.stackSlice
  have inside := regionSlice_inside _ 0 1312 h.valid (by change 1312 ≤ 2160; decide)
  have p : modulusTable base = regionSlice (constants base) 0 104 := by
    change (⟨base + 0xa10#64 + 0xf30#64,104⟩ : Region) = ⟨base + 0x1940#64 + 0#64,104⟩
    rw [BitVec.add_assoc,BitVec.add_zero]
    rfl
  have seven : sevenTable base = regionSlice (constants base) 304 32 := by
    change (⟨base + 0xa10#64 + 0x1060#64,32⟩ : Region) = ⟨base + 0x1940#64 + 304#64,32⟩
    rw [BitVec.add_assoc,BitVec.add_assoc base]
    rfl
  have exponent : exponentTable base = regionSlice (constants base) 368 32 := by
    change (⟨base + 0xa10#64 + 0x10a0#64,32⟩ : Region) = ⟨base + 0x1940#64 + 368#64,32⟩
    rw [BitVec.add_assoc,BitVec.add_assoc base]
    rfl
  change LiftRequirements base u
  refine ⟨by omega,(e.bounds h).1,(e.bounds h).2,entry.peerAligned,?_,?_,?_,
    entry.peerRead,entry.frameRead,entry.frameWrite,?_,?_,?_,?_,entry.framePeer,?_,?_,
    m.bounds.valid (.lift .power),m.bounds.valid (.lift (.field .mul)),?_,?_,entry.loaded,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [p]
    simp only [regionSlice,constants,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [seven]
    simp only [regionSlice,constants,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [exponent]
    simp only [regionSlice,constants,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [p];exact readablePart entry.table 0 104 (by change 104 ≤ 400;decide)
  · rw [exponent];exact readablePart entry.table 368 32 (by change 368 + 32 ≤ 400;decide)
  · rw [seven];exact readablePart entry.table 304 32 (by change 304 + 32 ≤ 400;decide)
  · rw [seven];exact apartPart entry.frameTable entry.table.valid 304 32 (by change 304 + 32 ≤ 400;decide)
  · rw [p];exact apartPart entry.frameTable entry.table.valid 0 104 (by change 104 ≤ 400;decide)
  · rw [exponent];exact apartPart entry.frameTable entry.table.valid 368 32 (by change 368 + 32 ≤ 400;decide)
  · rw [stackBuffer,frameSlice]
    exact fun q hit => m.apart (.lift .power) q ⟨inside q hit.1,hit.2⟩
  · rw [stackBuffer,frameSlice]
    exact fun q hit => m.apart (.lift (.field .mul)) q ⟨inside q hit.1,hit.2⟩
  · rw [p];simp only [regionSlice,BitVec.add_zero]
    exact tab.modulus
  · rw [p];simp only [regionSlice,BitVec.add_zero]
    rw [tab.inverse];rfl
  · rw [p];simp only [regionSlice,BitVec.add_zero]
    rw [tab.one];decide +kernel
  · rw [p];simp only [regionSlice,BitVec.add_zero]
    rw [tab.r2];decide +kernel
  · rw [seven];exact tab.seven
  · rw [exponent];exact tab.squareExponent

theorem Mapped.nested (m : Mapped layout s) (e : AtECDH layout s u)
    (h : Layout s) (g : Grants layout s) (kept : Forward s.mem u.mem)
    (live : u.status = .Running) : Nested (ecdhBase layout s) u := by
  have first := m.entry e h g kept live
  exact ⟨first,m.lift e h first,m.tables e,m.placement e h⟩

end Discv5.DeriveKeys.Supplier.ARM64
