import ImportedProofs.Secp256k1LiftX.X86_64.LocalMemory

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.P256.ModMul.X86_64 (readLimbs leftRegion rightRegion linkRegion scratchRegion resultRegion tableRegion)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.X86_64 (FieldEffect LeafOperands)

set_option maxRecDepth 12000 in
theorem Invocation.link_apart {s : Cpu} {a : Authority} (h : Invocation s a) (site : CallSite) :
    (regionSlice (stackReserve s) 176 8).Disjoint (site.leftRegion s) ∧
    (regionSlice (stackReserve s) 176 8).Disjoint (site.rightRegion s) ∧
    (regionSlice (stackReserve s) 176 8).Disjoint (site.resultRegion s) := by
  let link := regionSlice (stackReserve s) 176 8
  have linkInside := regionSlice_inside (stackReserve s) 176 8 h.stackRead.extent (by change 184 ≤ 432; decide)
  have outInside := regionSlice_inside (outputRegion s) 0 32 h.outputRead.extent (by change 32 ≤ 96; decide)
  have out : link.Disjoint (regionSlice (outputRegion s) 0 32) :=
    disjoint_subsets h.stackOutput linkInside outInside
  have stack (off : Nat) (lo : 184 ≤ off) (hi : off + 32 ≤ 432) :
      link.Disjoint (regionSlice (stackReserve s) off 32) :=
    regionSlices_disjoint _ 176 8 off 32 h.stackRead.extent lo hi
  have image (off : Nat) (fit : off + 32 ≤ 0x14e8) :
      link.Disjoint (regionSlice (linkedImage s) off 32) :=
    disjoint_subsets h.stackCode linkInside (regionSlice_inside (linkedImage s) off 32 h.image fit)
  cases site
  · exact ⟨stack 184 (by decide) (by decide), image 0x13a0 (by decide), out⟩
  · exact ⟨out, out, stack 216 (by decide) (by decide)⟩
  · exact ⟨stack 216 (by decide) (by decide), out, stack 216 (by decide) (by decide)⟩
  · exact ⟨stack 216 (by decide) (by decide), image 0x1488 (by decide), stack 216 (by decide) (by decide)⟩
  · exact ⟨stack 216 (by decide) (by decide), image 0x14c8 (by decide), stack 248 (by decide) (by decide)⟩
  · exact ⟨stack 248 (by decide) (by decide), stack 248 (by decide) (by decide), stack 280 (by decide) (by decide)⟩
  · exact ⟨stack 248 (by decide) (by decide), stack 312 (by decide) (by decide), stack 280 (by decide) (by decide)⟩
  · exact ⟨stack 344 (by decide) (by decide), stack 248 (by decide) (by decide), stack 248 (by decide) (by decide)⟩

theorem Invocation.operand_mem {s t u : Cpu} {a : Authority} {site : CallSite} (h : Invocation s a)
    (ctx : BodyContext s t) (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (called : Called site s.rip t u) :
    readLimbs u.mem (u.regs.get .rsi) = readLimbs t.mem (site.leftRegion s).base ∧
    readLimbs u.mem (u.regs.get .rdx) = readLimbs t.mem (site.rightRegion s).base := by
  obtain ⟨_, _, link, _, _, left, right⟩ := called.field_regions ctx pc
  have w := h.field_windows ctx pc called
  have ⟨leftApart, rightApart, _⟩ := h.link_apart site
  rw [← link, ← left] at leftApart
  rw [← link, ← right] at rightApart
  have stable (r : Region) (extent : r.bytes = 32) (valid : r.Valid)
      (apart : (linkRegion u).Disjoint r) : readLimbs u.mem r.base = readLimbs t.mem r.base := by
    apply limbs_unchanged
    intro i within
    have hit := caller_region_contains_offset r valid i (by omega)
    apply called.keeps_byte
    have outside := caller_outside_delta (linkRegion u) w.link.extent _ (fun touches => apart _ ⟨touches, hit⟩)
    change 8 ≤ (r.base + BitVec.ofNat 64 i - u.regs.get .rsp).toNat at outside
    rwa [called.stack] at outside
  exact ⟨(stable (leftRegion u) rfl w.left.extent leftApart).trans (congrArg (fun r : Region => readLimbs t.mem r.base) left),
    (stable (rightRegion u) rfl w.right.extent rightApart).trans (congrArg (fun r : Region => readLimbs t.mem r.base) right)⟩

theorem Invocation.leaf_operands {s t u : Cpu} {a : Authority} {site : CallSite} (h : Invocation s a)
    (ctx : BodyContext s t) (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (called : Called site s.rip t u)
    (left : (Crypto.P256.PointLoad.X86_64.fieldRead u .rsi).value <
      (Crypto.P256.PointLoad.X86_64.fieldRead u .rcx).value)
    (right : (Crypto.P256.PointLoad.X86_64.fieldRead u .rdx).value <
      (Crypto.P256.PointLoad.X86_64.fieldRead u .rcx).value) : LeafOperands u := by
  obtain ⟨_, _, link, table, result, _, _⟩ := called.field_regions ctx pc
  have windows := h.field_windows ctx pc called
  have linkAway : (linkRegion u).Disjoint (resultRegion u) := by
    rw [link, result]
    exact (h.link_apart site).2.2
  have tableInside := regionSlice_inside (linkedImage s) 0x1358 40 h.image (by change _ ≤ 0x14e8; decide)
  have tableAway : (resultRegion u).Disjoint (tableRegion u) := by
    rw [table, result]
    have outInside := regionSlice_inside (outputRegion s) 0 32 h.outputRead.extent (by change 32 ≤ 96; decide)
    have slot (off : Nat) (fit : off + 32 ≤ 432) :
        (regionSlice (stackReserve s) off 32).Disjoint (regionSlice (linkedImage s) 0x1358 40) :=
      disjoint_subsets h.stackCode (regionSlice_inside (stackReserve s) off 32 h.stackRead.extent fit) tableInside
    cases site
    · exact disjoint_subsets h.outputCode outInside tableInside
    · exact slot 216 (by decide)
    · exact slot 216 (by decide)
    · exact slot 216 (by decide)
    · exact slot 248 (by decide)
    · exact slot 280 (by decide)
    · exact slot 280 (by decide)
    · exact slot 248 (by decide)
  refine ⟨called.live, left, right, ?_, ?_, called.link_canonical h⟩
  · intro i
    have inside := caller_region_contains_offset (tableRegion u) windows.table.extent i.val
      (by change i.val < 40; have := i.isLt; omega)
    exact caller_outside_delta (resultRegion u) windows.resultRead.extent _
      (fun hit => tableAway _ ⟨hit, inside⟩)
  · intro i
    have inside := caller_region_contains_offset (linkRegion u) windows.link.extent i.val i.isLt
    exact caller_outside_delta (resultRegion u) windows.resultRead.extent _
      (fun hit => linkAway _ ⟨inside, hit⟩)

end Discv5.Imported.Secp256k1LiftX.X86_64
