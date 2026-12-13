import ImportedProofs.Secp256k1LiftX.X86_64.FieldAccess
import ImportedProofs.Secp256k1PointAffine.X86_64.WrapperEntry

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.P256.ModMul.X86_64 (stackRegion scratchRegion resultRegion leftRegion rightRegion tableRegion linkRegion)
open Crypto.P256.PointLoad.X86_64 (MulFootprints)

private def bodySlot (s : Cpu) (off : Nat) : Region := regionSlice (stackReserve s) off 32
private def outputX (s : Cpu) : Region := regionSlice (outputRegion s) 0 32

def CallSite.resultRegion (site : CallSite) (s : Cpu) : Region :=
  match site with
  | .encode => outputX s
  | .squareX | .cube | .radicand => bodySlot s 216
  | .candidate | .negate => bodySlot s 248
  | .squareY | .decode => bodySlot s 280

def CallSite.leftRegion (site : CallSite) (s : Cpu) : Region :=
  match site with
  | .encode => bodySlot s 184
  | .squareX => outputX s
  | .cube | .radicand | .candidate => bodySlot s 216
  | .squareY | .decode => bodySlot s 248
  | .negate => bodySlot s 344

def CallSite.rightRegion (site : CallSite) (s : Cpu) : Region :=
  match site with
  | .encode => regionSlice (linkedImage s) 0x13a0 32
  | .squareX | .cube => outputX s
  | .radicand => sevenRegion s
  | .candidate => exponentRegion s
  | .squareY | .negate => bodySlot s 248
  | .decode => bodySlot s 312

theorem Called.field_regions {site : CallSite} {s t u : Cpu}
    (ctx : BodyContext s t) (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (c : Called site s.rip t u) :
    stackRegion u = regionSlice (stackReserve s) 128 56 ∧
    scratchRegion u = regionSlice (stackReserve s) 128 48 ∧
    linkRegion u = regionSlice (stackReserve s) 176 8 ∧
    tableRegion u = regionSlice (linkedImage s) 0x1358 40 ∧
    resultRegion u = site.resultRegion s ∧ leftRegion u = site.leftRegion s ∧
    rightRegion u = site.rightRegion s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stackRegion savedBase stackReserve
    rw [c.stack, ctx.stack, BitVec.sub_sub, BitVec.sub_sub, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  · unfold scratchRegion savedBase stackReserve
    rw [c.stack, ctx.stack, BitVec.sub_sub, BitVec.sub_sub, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  · unfold linkRegion stackReserve
    rw [c.stack, ctx.stack, BitVec.sub_sub, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  · unfold tableRegion
    rw [c.modulus, ctx.table]
    rfl
  · unfold resultRegion
    rw [c.destination]
    cases site <;> simp [CallSite.pointers, CallSite.resultRegion, bodySlot, outputX,
      regionSlice, outputRegion, stackReserve, Crypto.HMACSHA256.stackRegion, ctx.output, ctx.stack] <;> bv_omega
  · unfold leftRegion
    rw [c.left]
    cases site <;> simp [CallSite.pointers, CallSite.leftRegion, bodySlot, outputX,
      regionSlice, outputRegion, stackReserve, Crypto.HMACSHA256.stackRegion, ctx.output, ctx.stack] <;> bv_omega
  · unfold rightRegion
    rw [c.right]
    cases site <;> simp [CallSite.pointers, CallSite.rightRegion, bodySlot, outputX,
      regionSlice, outputRegion, stackReserve, Crypto.HMACSHA256.stackRegion, ctx.output, ctx.stack,
      ctx.table, constantsRegion, pc, CallSite.startOffset, linkedImage, sevenRegion, exponentRegion] <;> bv_omega

open Crypto.P256.ModPow.X86_64 (Readable Writable)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice Writable.slice)

set_option maxRecDepth 12000

private theorem Invocation.read_local {s : Cpu} {a : Authority} (h : Invocation s a)
    (off : Nat) (fits : off + 32 ≤ 432) : Readable (bodySlot s off) a :=
  Readable.slice h.stackRead off 32 fits

private theorem Invocation.write_local {s : Cpu} {a : Authority} (h : Invocation s a)
    (off : Nat) (fits : off + 32 ≤ 432) : Writable (bodySlot s off) a :=
  Writable.slice h.stackWrite off 32 fits

private theorem Invocation.read_result {s : Cpu} {a : Authority} (h : Invocation s a) (site : CallSite) :
    Readable (site.resultRegion s) a := by
  cases site <;> first
  | exact Readable.slice h.outputRead 0 32 (by change 32 ≤ 96; decide)
  | (apply h.read_local; decide)

private theorem Invocation.write_result {s : Cpu} {a : Authority} (h : Invocation s a) (site : CallSite) :
    Writable (site.resultRegion s) a := by
  cases site <;> first
  | exact Writable.slice h.outputWrite 0 32 (by change 32 ≤ 96; decide)
  | (apply h.write_local; decide)

private theorem Invocation.read_left {s : Cpu} {a : Authority} (h : Invocation s a) (site : CallSite) :
    Readable (site.leftRegion s) a := by
  cases site <;> first
  | exact Readable.slice h.outputRead 0 32 (by change 32 ≤ 96; decide)
  | (apply h.read_local; decide)

private theorem Invocation.read_right {s : Cpu} {a : Authority} (h : Invocation s a) (site : CallSite) :
    Readable (site.rightRegion s) a := by
  cases site
  · have address : CallSite.encode.rightRegion s = regionSlice (constantsRegion s) 72 32 := by
      unfold CallSite.rightRegion constantsRegion regionSlice
      rw [BitVec.add_assoc]
      rfl
    rw [address]
    exact Readable.slice h.constants 72 32 (by change 104 ≤ 104; decide)
  · exact Readable.slice h.outputRead 0 32 (by change 32 ≤ 96; decide)
  · exact Readable.slice h.outputRead 0 32 (by change 32 ≤ 96; decide)
  · exact h.seven
  · exact h.exponent
  · exact h.read_local 248 (by decide)
  · exact h.read_local 312 (by decide)
  · exact h.read_local 248 (by decide)

theorem Invocation.field_windows {site : CallSite} {s t u : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (c : Called site s.rip t u) : FieldWindows a u := by
  obtain ⟨_, scratch, link, table, result, left, right⟩ := c.field_regions ctx pc
  refine ⟨left.symm ▸ h.read_left site, right.symm ▸ h.read_right site, ?_, result.symm ▸ h.read_result site,
    result.symm ▸ h.write_result site, ?_, ?_, ?_⟩
  · rw [table]
    simpa [constantsRegion, regionSlice] using (Readable.slice h.constants 0 40 (by change _ ≤ 104; decide))
  · rw [scratch]
    exact Readable.slice h.stackRead 128 48 (by change _ ≤ 432; decide)
  · rw [scratch]
    exact Writable.slice h.stackWrite 128 48 (by change _ ≤ 432; decide)
  · rw [link]
    exact Readable.slice h.stackRead 176 8 (by change _ ≤ 432; decide)

set_option maxHeartbeats 3000000 in
theorem Invocation.mul_footprints {site : CallSite} {s t u : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (c : Called site s.rip t u) : MulFootprints u := by
  obtain ⟨frame, scratch, _, table, result, left, right⟩ := c.field_regions ctx pc
  have w := h.field_windows ctx pc c
  have stackOK := h.stackRead.extent
  have frameFit : 128 + 56 ≤ (stackReserve s).bytes := by change 184 ≤ 432; decide
  have scratchFit : 128 + 48 ≤ (stackReserve s).bytes := by change 176 ≤ 432; decide
  have frameInside := regionSlice_inside (stackReserve s) 128 56 stackOK frameFit
  have scratchInside := regionSlice_inside (stackReserve s) 128 48 stackOK scratchFit
  have outInside := regionSlice_inside (outputRegion s) 0 32 h.outputRead.extent (by change 32 ≤ 96; decide)
  refine ⟨?_, w.scratchRead.extent, w.resultRead.extent, w.left.extent, w.right.extent, w.table.extent, ?_, ?_, ?_, ?_⟩
  · rw [frame]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ stackOK frameFit
  · rw [frame, result]
    have after (off : Nat) (lo : 184 ≤ off) (hi : off + 32 ≤ 432) :
        (regionSlice (stackReserve s) 128 56).Disjoint (bodySlot s off) :=
      regionSlices_disjoint _ _ _ _ _ stackOK lo hi
    cases site
    · exact disjoint_subsets h.stackOutput frameInside outInside
    · exact after 216 (by decide) (by decide)
    · exact after 216 (by decide) (by decide)
    · exact after 216 (by decide) (by decide)
    · exact after 248 (by decide) (by decide)
    · exact after 280 (by decide) (by decide)
    · exact after 280 (by decide) (by decide)
    · exact after 248 (by decide) (by decide)
  · rw [scratch, left]
    have after (off : Nat) (lo : 176 ≤ off) (hi : off + 32 ≤ 432) :
        (regionSlice (stackReserve s) 128 48).Disjoint (bodySlot s off) :=
      regionSlices_disjoint _ _ _ _ _ stackOK lo hi
    cases site
    · exact after 184 (by decide) (by decide)
    · exact disjoint_subsets h.stackOutput scratchInside outInside
    · exact after 216 (by decide) (by decide)
    · exact after 216 (by decide) (by decide)
    · exact after 216 (by decide) (by decide)
    · exact after 248 (by decide) (by decide)
    · exact after 248 (by decide) (by decide)
    · exact after 344 (by decide) (by decide)
  · rw [scratch, right]
    have imageSlice (off : Nat) (fits : off + 32 ≤ 0x14e8) :
        (regionSlice (stackReserve s) 128 48).Disjoint (regionSlice (linkedImage s) off 32) :=
      disjoint_subsets h.stackCode scratchInside (regionSlice_inside (linkedImage s) off 32 h.image fits)
    have after (off : Nat) (lo : 176 ≤ off) (hi : off + 32 ≤ 432) :
        (regionSlice (stackReserve s) 128 48).Disjoint (bodySlot s off) :=
      regionSlices_disjoint _ _ _ _ _ stackOK lo hi
    cases site
    · exact imageSlice 0x13a0 (by decide)
    · exact disjoint_subsets h.stackOutput scratchInside outInside
    · exact disjoint_subsets h.stackOutput scratchInside outInside
    · exact imageSlice 0x1488 (by decide)
    · exact imageSlice 0x14c8 (by decide)
    · exact after 248 (by decide) (by decide)
    · exact after 312 (by decide) (by decide)
    · exact after 248 (by decide) (by decide)
  · rw [scratch, table]
    exact disjoint_subsets h.stackCode scratchInside
      (regionSlice_inside (linkedImage s) 0x1358 40 h.image (by change _ ≤ 0x14e8; decide))

end Discv5.Imported.Secp256k1LiftX.X86_64
