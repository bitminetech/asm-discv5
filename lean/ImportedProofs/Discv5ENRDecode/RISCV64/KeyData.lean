import ImportedProofs.Discv5ENRDecode.RISCV64.OrderBound

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)
variable {prev key : Record} {wire : ByteArray}

theorem row_bytes {r : Record} (fit : r.offset + r.length ≤ wire.size) :
    rowBytes wire r = (wireRowBytes wire r).data.toList := by
  have len : (wireRowBytes wire r).size = r.length := by
    rw [wireRowBytes, ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]
  apply List.ext_getElem
  · simp only [rowBytes, List.length_map, List.length_range, Array.length_toList]
    exact len.symm
  · intro i hi he
    have bound : i < (wireRowBytes wire r).size := by simpa only [Array.length_toList] using he
    have pos : r.offset + i < wire.size := by omega
    simp only [rowBytes, List.getElem_map, List.getElem_range, getElem!_pos wire.data (r.offset + i)
      (show r.offset + i < wire.data.size from pos)]
    change wire[r.offset + i] = (wireRowBytes wire r)[i]
    exact (ByteArray.getElem_extract bound).symm


theorem Wire.key_bytes (w : Wire s u input) (bound : key.offset + key.length ≤ input.bytes.size) :
    KeyBytes u (payloadStart s input key) (rowBytes input.bytes key) := by
  intro i hi
  have h : i < key.length := by simpa only [rowBytes, List.length_map, List.length_range] using hi
  rw [payloadStart, wire_shift]
  constructor
  · simp [Access.permitted, Width.bytes, w.read _ (show key.offset + i < input.bytes.size by omega)]
    omega
  · rw [w.bytes _ (by omega)]
    simp only [rowBytes, List.getElem_map, List.getElem_range]

def LocalReads (s u : CPU) : Prop :=
  ∀ d : Nat, d + 8 ≤ 128 → d % 8 = 0 →
    (Access.read (frameBase s + BitVec.ofNat 64 d) .double).permitted u.mem = true

theorem LocalReads.same {t : CPU} (h : LocalReads s u)
    (mem : t.mem = u.mem) : LocalReads s t := by
  intro d fit align
  rw [mem]; exact h d fit align

theorem LocalReads.outside (h : LocalReads s u) (b : Buffers s input size)
    (kept : ∀ a, (stackBuffer s).Contains a → v.mem.cells a = u.mem.cells a) : LocalReads s v := by
  intro d fit align
  have cells (j : Nat) (hj : j < 8) :
      v.mem.cells (frameBase s + BitVec.ofNat 64 d + BitVec.ofNat 64 j) =
        u.mem.cells (frameBase s + BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
    apply kept
    apply b.local_inside fit
    rw [← local_base]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ (b.local_valid fit) j hj
  simp only [Access.permitted, Width.bytes]
  rw [canRead_same_cells _ _ _ _ cells]
  exact h d fit align

theorem LocalReads.store (h : LocalReads s u) (a x : Addr)
    (mem : v.mem = u.mem.write64 a x) : LocalReads s v := by
  intro d fit align
  have read := h d fit align
  simp only [Access.permitted, Bool.and_eq_true] at read ⊢
  rw [mem]
  exact ⟨read.1, Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ read.2⟩

theorem Parsed.local_reads (p : Parsed linked s input size u)
    (call : AtZero linked s (zeroStart linked s)) : LocalReads s u := by
  let savedState := {s with mem := saveMemory s}
  have b := p.buffers
  have saved : LocalReads s savedState := by
    intro d fit align
    apply saved_read
    have r := Crypto.ARM64.Imported.caller_region_read _ _ (b.local_valid fit)
      (fun a hit => b.stack.reads a (b.local_inside fit _ hit)) 0 8 (by exact Nat.le_refl _)
    rw [BitVec.add_zero, local_base] at r
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, r⟩
    have aligned := b.frame_aligned
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  apply saved.outside b
  intro a hit
  exact (p.kept a (fun inside => b.scratchStack a ⟨inside,hit⟩)).trans
    (zero_outside call (fun inside => b.outputStack a ⟨inside,hit⟩))

structure KeyArguments (s u : CPU) (input : ByteList) (key : Record) : Prop where
  ptr : u.reg 30#5 = payloadStart s input key
  width : u.reg 31#5 = BitVec.ofNat 64 key.length

structure Previous (s u : CPU) (input : ByteList) (prev : Record) : Prop where
  ptr : u.reg 24#5 = payloadStart s input prev
  live : payloadStart s input prev ≠ 0#64
  width : u.mem.read64 (frameBase s + 112#64) = BitVec.ofNat 64 prev.length
  fit : prev.offset + prev.length ≤ input.bytes.size

theorem Cursor.at268 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at268.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept268 linked u r ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Reading.order_start (r : Reading linked s input rows u)
    (reads : LocalReads s u) (pc : u.pc = linkedAddress linked + 268#64)
    (w : Wire s u input) (prior : Previous s u input prev) (args : KeyArguments s u input key)
    (fit : key.offset + key.length ≤ input.bytes.size) (len : input.bytes.size ≤ 300) :
    let v := Block.at268.out linked u
    Follows linked u (plan268 linked s) v ∧ Reading linked s input rows v ∧
    v.pc = linkedAddress linked + 272#64 ∧ v.reg 5#5 = 0#64 ∧
    OrderInputs v (payloadStart s input prev) (payloadStart s input key)
      (rowBytes input.bytes prev) (rowBytes input.bytes key) := by
  have run := ready268 r.image pc (by rw [r.cursor.stack]; exact reads 112 (by decide) (by decide))
  obtain ⟨next, mem, zero, width⟩ := values268 linked u
  have bytes := w.keep mem
  refine ⟨run.follows rfl ?_, r.next run (r.cursor.at268 linked) mem, ?_, zero, bytes.key_bytes prior.fit,
    bytes.key_bytes fit, (kept268 linked _ 24 (by decide) (by decide)).trans prior.ptr,
    (kept268 linked _ 30 (by decide) (by decide)).trans args.ptr, ?_, ?_, ?_⟩
  · rw [trace268, pc, r.cursor.stack]; simp [plan268, BitVec.add_assoc]
  · rw [next, pc, BitVec.add_assoc]; rfl
  · rw [width, r.cursor.stack, prior.width]; simp [rowBytes]
  · rw [kept268 linked _ 31#5 (by decide) (by decide), args.width]; simp [rowBytes]
  · have := prior.fit
    simp only [rowBytes, List.length_map, List.length_range]
    omega

end Discv5.ENRDecode.RISCV64
