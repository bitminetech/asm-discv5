import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentArguments

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta entry_read64_cells)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Reference (AES128Key ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (SamePermission step_keeps_permissions)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

theorem aligned_add_eight (a b : Addr) (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0) :
    (a + b).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  omega

theorem private_stack_aligned {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) :
    (privateStack s).toNat % 16 = 0 := by
  unfold privateStack
  have h : (1424#64).toNat ≤ (s.reg 2).toNat := by
    change 1424 ≤ (s.reg 2).toNat
    have enough := entry.stackAvailable
    omega
  rw [BitVec.toNat_sub_of_le h]
  have p := entry.stackAligned
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt (show 1424 < 2^64 by decide)]
  omega

theorem save_buffer_valid {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) : (saveBuffer s).Valid :=
  regionSlice_valid _ _ _ entry.stackAccess.valid (by change 1600 + 104 ≤ 3024; decide)

theorem setup_permitted {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) :
    ∀ a ∈ setupTrace s, a.permitted s.mem = true := by
  intro a inside
  simp only [setupTrace, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with ⟨i, hi, rfl⟩ | rfl | rfl
  · have aligned : (privateStack s + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by
      apply aligned_add_eight
      · have := private_stack_aligned entry; omega
      · simp only [BitVec.toNat_ofNat]; omega
    have write := caller_region_write s.mem (saveBuffer s) (save_buffer_valid entry)
      (fun p visit => entry.stackAccess.writes p
        (regionSlice_inside (wrapperStack s) 1600 104 entry.stackAccess.valid
          (by change 1600 + 104 ≤ 3024; decide) p visit))
      (8 * i) 8 (by change 8 * i+8 ≤ 104; omega)
    rw [(stack_geometry s).1] at write
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨aligned, write⟩
  · have aligned : (headerCountAddress s).toNat % 8 = 0 :=
      aligned_add_eight _ _ (entry.aligned 10#5 (by simp)) (by decide)
    have read := caller_region_read s.mem (headerBuffer s) entry.headerAccess.valid
      entry.headerAccess.bytes 544 8 (by change 544 + 8 ≤ 1064; decide)
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨aligned, read⟩
  · have aligned : (packetCountAddress s).toNat % 8 = 0 :=
      aligned_add_eight _ _ (entry.aligned 12#5 (by simp)) (by decide)
    have enough : 24 ≤ (packetBuffer s packet).bytes := by
      change 24 ≤ packet.size
      obtain ⟨header, _, _, payload⟩ := entry.packetLayout
      omega
    have read := caller_region_read s.mem (packetBuffer s packet) entry.packetAccess.valid
      entry.packetAccess.bytes 16 8 enough
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨aligned, read⟩

theorem setup_executed {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) :
    LogicalLocalPath linked (wrappedAddress linked) s (prologue linked) (parentSetup linked s) := by
  have order : linearSpans 0 (prologue linked) 46 := by cases linked <;> decide +kernel
  have traces : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace
        ((prologue linked).filterMap projectedInstruction) s, a.permitted s.mem = true := by
    rw [setup_observations]
    exact setup_permitted entry
  have memory := LinearMemory.of_trace order entry.loaded entry.executable traces
  have members : ∀ site ∈ prologue linked, site ∈ sites linked :=
    fun _ h => List.mem_of_mem_take h
  exact (memory.replay order members (wrapper_fits linked) (wrapper_aligned linked)
    (by simpa using entry.pc)).1

#print axioms setup_executed

theorem save_memory_shared {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity)
    (p : Addr) (shared : (parentScope linked s packet capacity).shared p) :
    (saveMemory s).cells p = s.mem.cells p := by
  have outside : ¬ (saveBuffer s).Contains p := by
    intro contains
    exact entry.exclusive p (.inl (regionSlice_inside (wrapperStack s) 1600 104
      entry.stackAccess.valid (by change 1600 + 104 ≤ 3024; decide) p contains)) shared
  have apart := caller_outside_delta _ (save_buffer_valid entry) p outside
  rw [(stack_geometry s).1] at apart
  exact writeWords_outside _ _ _ 13 p apart

theorem setup_counts {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) :
    ((parentSetup linked s).reg 21#5).toNat = header.associated.size ∧
    ((parentSetup linked s).reg 22#5).toNat = packet.bytes.size := by
  obtain ⟨_, _, matched⟩ := entry.matched
  have headerStable : (saveMemory s).read64 (headerCountAddress s) =
      s.mem.read64 (headerCountAddress s) := by
    apply entry_read64_cells
    intro i bound
    have h := caller_region_contains_offset _ entry.headerAccess.valid (544 + i)
      (by change 544 + i < 1064; omega)
    apply save_memory_shared entry _ (Or.inl ?_)
    simpa only [BitVec.ofNat_add, headerCountAddress, headerBuffer, BitVec.add_assoc] using h
  have packetStable : (saveMemory s).read64 (packetCountAddress s) =
      s.mem.read64 (packetCountAddress s) := by
    apply entry_read64_cells
    intro i bound
    have size : 24 ≤ packet.size := by
      obtain ⟨a, _, _, b⟩ := entry.packetLayout
      omega
    have h := caller_region_contains_offset _ entry.packetAccess.valid (16 + i)
      (by change 16 + i < packet.size; omega)
    apply save_memory_shared entry _ (Or.inr (Or.inr (Or.inl ?_)))
    simpa only [BitVec.ofNat_add, packetCountAddress, packetBuffer, BitVec.add_assoc] using h
  have h := (parent_setup_shape linked s).2.2.2.2.2.2.1
  have p := (parent_setup_shape linked s).2.2.2.2.2.2.2.1
  change (parentSetup linked s).reg 21#5 = _ at h
  change (parentSetup linked s).reg 22#5 = _ at p
  rw [h, p, headerStable, packetStable]
  have hc := entry.aadEncoding.count
  have pc := entry.packetEncoding.count
  rw [BitVec.add_assoc, show (528#64 + 16#64) = 544#64 from rfl] at hc
  change s.mem.read64 (headerCountAddress s) = BitVec.ofNat 64 header.associated.size at hc
  change s.mem.read64 (packetCountAddress s) = BitVec.ofNat 64 packet.bytes.size at pc
  rw [hc, pc]
  have hb := matched.associated_bounds.2.1
  have pb := matched.packetMax
  simp only [BitVec.toNat_ofNat]; constructor <;> apply Nat.mod_eq_of_lt <;> omega

#print axioms setup_counts
end Discv5.MessageDecrypt.RISCV64
