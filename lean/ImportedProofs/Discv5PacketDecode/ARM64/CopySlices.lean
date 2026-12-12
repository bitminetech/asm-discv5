import ImportedProofs.Discv5PacketDecode.ARM64.Nonce

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (decodeAt)
open Discv5.Copy.ARM64 (size)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

theorem slices_apart {r : Region} (valid : r.Valid) (a n b m : Nat)
    (fitA : a + n ≤ r.bytes) (fitB : b + m ≤ r.bytes) (sep : a + n ≤ b ∨ b + m ≤ a) :
    (regionSlice r a n).Disjoint (regionSlice r b m) := by
  rintro p ⟨left, right⟩
  obtain ⟨i, hi, eqA⟩ := region_within left
  have fits : r.bytes ≤ 2^64 := by
    have := valid
    unfold Region.Valid at this
    omega
  apply outside_slots r.base a n m b sep (by omega) (by omega) i hi
  change p = r.base + BitVec.ofNat 64 a + BitVec.ofNat 64 i at eqA
  rw [← eqA]
  exact region_within right

theorem Bytes.slice {m : Memory} {base : Addr} {bytes : List UInt8}
    (data : Bytes m base bytes) (off n : Nat) (fit : off + n ≤ bytes.length) :
    Bytes m (base + BitVec.ofNat 64 off) ((bytes.drop off).take n) := by
  intro i inside
  have length : ((bytes.drop off).take n).length = n := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_take, List.getElem_drop]
  exact data _ (by omega)

theorem Bytes.stays {m next : Memory} {base : Addr} {bytes : List UInt8} (data : Bytes m base bytes)
    (frame : ∀ p, (⟨base, bytes.length⟩ : Region).Contains p → next.cells p = m.cells p)
    (valid : (⟨base, bytes.length⟩ : Region).Valid) : Bytes next base bytes := by
  intro i inside
  rw [read8_of_cell _ (frame _ (caller_region_contains_offset _ valid i inside))]
  exact data i inside

theorem read64_stays {m next : Memory} {r : Region} (valid : r.Valid) (off : Nat)
    (fits : off + 8 ≤ r.bytes) (frame : ∀ p, r.Contains p → next.cells p = m.cells p) :
    next.read64 (r.base + BitVec.ofNat 64 off) = m.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frame _ (caller_region_contains_offset r valid _ (by have := i.isLt; omega))

theorem Entry.stack_header_copy {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {off : Nat} {next : Instr} {initial : List InstructionObservation}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s initial t)
    (pc : t.pc = base + BitVec.ofNat 64 off) (fit : off + 4 < 644)
    (decoded : decodeAt (fun addr => program addr calls) off =
      some (.bl (copy - (base + BitVec.ofNat 64 off))))
    (cont : decodeAt (fun addr => program addr calls) (off + 4) = some next)
    (running : t.status = .Running) (stack : t.sp = localBase s)
    (srcOff dstOff count : Nat)
    (srcFit : srcOff + count ≤ 2560) (dstFit : dstOff + count ≤ 1064)
    (args : t.readReg64 .x0 = (headerBuffer s).base + BitVec.ofNat 64 dstOff ∧
      t.readReg64 .x1 = (stackBuffer s).base + BitVec.ofNat 64 srcOff ∧ size t = count) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 5 * count + 5 ∧
      CopyResult copy t out (regionSlice (stackBuffer s) srcOff count) (regionSlice (headerBuffer s) dstOff count) ∧
      (∀ e ∈ events, CallAccess (scope base copy ctr loadBE s packet.size) (observedAccessEvent e)) ∧
      events = headerCopyTrace t.pc t.sp copy ((stackBuffer s).base + BitVec.ofNat 64 srcOff)
        ((headerBuffer s).base + BitVec.ofNat 64 dstOff) count := by
  have src (p : Addr) (h : (regionSlice (stackBuffer s) srcOff count).Contains p) :
      (stackBuffer s).Contains p := regionSlice_inside _ _ _ entry.stackAccess.valid srcFit p h
  have dst (p : Addr) (h : (regionSlice (headerBuffer s) dstOff count).Contains p) :
      (headerBuffer s).Contains p := regionSlice_inside _ _ _ entry.headerAccess.valid dstFit p h
  have aligned : t.sp.toNat % 16 = 0 := by
    rw [stack]
    exact stackRegion_aligned _ 1136 entry.stackAligned (by decide) (by have := entry.stackAvailable; omega)
  exact entry.header_copy placed pc fit decoded cont (run.keeps_code entry.wrapperImage)
    (run.keeps_code entry.copyImage) running aligned ((entry.stackAccess.toReadable.after run).slice srcOff count srcFit)
    ((entry.headerAccess.after run).slice dstOff count dstFit) ⟨args.1, args.2.1, args.2.2, rfl⟩
    (fun p h => entry.headerStack p ⟨dst p h.2, src p h.1⟩)
    (fun p h => .inr (.inr (src p h))) (fun p h => .inl (dst p h))

theorem Entry.header_header_copy {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {off : Nat} {next : Instr} {initial : List InstructionObservation}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s initial t)
    (pc : t.pc = base + BitVec.ofNat 64 off) (fit : off + 4 < 644)
    (decoded : decodeAt (fun addr => program addr calls) off =
      some (.bl (copy - (base + BitVec.ofNat 64 off))))
    (cont : decodeAt (fun addr => program addr calls) (off + 4) = some next)
    (running : t.status = .Running) (stack : t.sp = localBase s)
    (srcOff dstOff count : Nat)
    (srcFit : srcOff + count ≤ 1064) (dstFit : dstOff + count ≤ 1064)
    (sep : srcOff + count ≤ dstOff ∨ dstOff + count ≤ srcOff)
    (args : t.readReg64 .x0 = (headerBuffer s).base + BitVec.ofNat 64 dstOff ∧
      t.readReg64 .x1 = (headerBuffer s).base + BitVec.ofNat 64 srcOff ∧ size t = count) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 5 * count + 5 ∧
      CopyResult copy t out (regionSlice (headerBuffer s) srcOff count) (regionSlice (headerBuffer s) dstOff count) ∧
      (∀ e ∈ events, CallAccess (scope base copy ctr loadBE s packet.size) (observedAccessEvent e)) ∧
      events = headerCopyTrace t.pc t.sp copy ((headerBuffer s).base + BitVec.ofNat 64 srcOff)
        ((headerBuffer s).base + BitVec.ofNat 64 dstOff) count := by
  have src (p : Addr) (h : (regionSlice (headerBuffer s) srcOff count).Contains p) :
      (headerBuffer s).Contains p := regionSlice_inside _ _ _ entry.headerAccess.valid srcFit p h
  have dst (p : Addr) (h : (regionSlice (headerBuffer s) dstOff count).Contains p) :
      (headerBuffer s).Contains p := regionSlice_inside _ _ _ entry.headerAccess.valid dstFit p h
  have aligned : t.sp.toNat % 16 = 0 := by
    rw [stack]
    exact stackRegion_aligned _ 1136 entry.stackAligned (by decide) (by have := entry.stackAvailable; omega)
  exact entry.header_copy placed pc fit decoded cont (run.keeps_code entry.wrapperImage)
    (run.keeps_code entry.copyImage) running aligned ((entry.headerAccess.toReadable.after run).slice srcOff count srcFit)
    ((entry.headerAccess.after run).slice dstOff count dstFit) ⟨args.1, args.2.1, args.2.2, rfl⟩
    (slices_apart entry.headerAccess.valid srcOff count dstOff count srcFit dstFit sep)
    (fun p h => .inr (.inl (src p h))) (fun p h => .inl (dst p h))

end Discv5.PacketDecode.ARM64
