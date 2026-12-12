import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentPrefix

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList AES128Key)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem sealed_buffer_valid {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) : (sealedBuffer s).Valid :=
  regionSlice_valid _ _ _ entry.stackAccess.valid (by change 1712 + 1304 ≤ 3024; decide)

theorem copy_prepare_executed {linked : LinkedImage} {s t g : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (gate : ParentGate linked s t g packet header)
    (longEnough : 17 ≤ (sealed packet.bytes header).size) :
    LogicalLocalPath linked (wrappedAddress linked) g (beforeCopy linked)
      (copyPreparation linked g) := by
  have order : linearSpans 68 (beforeCopy linked) 102 := by cases linked <;> decide +kernel
  have start : g.pc = wrappedAddress linked + 68#64 := by
    simpa only [if_neg (Nat.not_lt_of_ge longEnough)] using gate.taken
  have write (i : Nat) (fit : i + 8 ≤ 1304) :
      g.mem.canWrite ((sealedBuffer s).base + BitVec.ofNat 64 i) 8 = true := by
    have initial := caller_region_write s.mem (sealedBuffer s) (sealed_buffer_valid entry)
      (fun a h => entry.stackAccess.writes a
        (regionSlice_inside _ 1712 1304 entry.stackAccess.valid
          (by change 1712 + 1304 ≤ 3024; decide) a h)) i 8 fit
    change g.mem.canWrite _ _ = _
    rw [gate.memory]
    simpa only [saveMemory, writeWords_canWrite] using initial
  have addr (offset : Nat) (align : offset % 8 = 0) :
      (g.reg 2#5 + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
    apply aligned_add_eight
    · rw [show g.reg 2#5 = privateStack s from gate.sp]
      have := private_stack_aligned entry
      omega
    · simp only [BitVec.toNat_ofNat]
      omega
  have atBuffer (offset : Nat) :
      (sealedBuffer s).base + BitVec.ofNat 64 offset = g.reg 2#5 + BitVec.ofNat 64 (112 + offset) := by
    rw [(stack_geometry s).2.1, show g.reg 2#5 = privateStack s from gate.sp, BitVec.ofNat_add,
      BitVec.add_assoc]
  have w16 := write 16 (by decide)
  have w0 := write 0 (by decide)
  have w8 := write 8 (by decide)
  rw [atBuffer] at w16 w0 w8
  have grant : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace ((beforeCopy linked).filterMap projectedInstruction) g,
      a.permitted g.mem = true := by
    rw [copy_prepare_observations]
    intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨addr 128 (by decide), w16⟩
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨addr 112 (by decide), w0⟩
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨addr 120 (by decide), w8⟩
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      rw [show g.reg 19#5 = s.reg 12#5 from gate.packet]
      refine ⟨aligned_add_eight _ _ (entry.aligned 12#5 (by simp)) (by decide), ?_⟩
      have room : 16 ≤ (packetBuffer s packet).bytes := by
        obtain ⟨header, _, _, fits⟩ := entry.packetLayout
        change 16 ≤ packet.size
        omega
      have initial := caller_region_read s.mem (packetBuffer s packet) entry.packetAccess.valid
        entry.packetAccess.bytes 8 8 room
      rw [show g.mem = saveMemory s from gate.memory]
      exact writeWords_canRead _ _ _ _ _ _ initial
  exact ((LinearMemory.of_trace order gate.loaded gate.executable grant).replay order
    (fun _ hit => List.mem_of_mem_drop (List.mem_of_mem_take hit)) (wrapper_fits linked)
    (wrapper_aligned linked) start).1

theorem open_prepare_executed {linked : LinkedImage} {s : CPU}
    (start : s.pc = wrappedAddress linked + 106#64)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) extent = true) :
    LogicalLocalPath linked (wrappedAddress linked) s (beforeOpen linked) (openPreparation linked s) ∧
    (openPreparation linked s).pc = callPC linked .gcm := by
  have order : linearSpans 106 (beforeOpen linked) 120 := by cases linked <;> decide +kernel
  have empty : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace ((beforeOpen linked).filterMap projectedInstruction) s,
      a.permitted s.mem = true := by
    rw [open_prepare_observations]
    exact fun _ h => False.elim (List.not_mem_nil h)
  have completed := (LinearMemory.of_trace order loaded executable empty).replay order
    (fun _ hit => List.mem_of_mem_drop (List.mem_of_mem_take hit)) (wrapper_fits linked)
    (wrapper_aligned linked) start
  exact ⟨completed.1, completed.2.trans (by cases linked <;> rfl)⟩

#print axioms copy_prepare_executed
#print axioms open_prepare_executed
end Discv5.MessageDecrypt.RISCV64
