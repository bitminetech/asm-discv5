import ImportedProofs.Discv5ReseedARM64.Header

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported

def sourceWordAddress (s : State) (slot : Nat) : Word :=
  if slot < 7 then s.readReg64 .x19 + BitVec.ofNat 64 (112 + 8 * (slot - 3))
  else s.readReg64 .x1 + BitVec.ofNat 64 (8 * (slot - 7))

def messageWord (s : State) (slot : Nat) : Word :=
  if slot < 3 then headerWord slot else s.mem.read64 (sourceWordAddress s slot)

structure PayloadAccess (s : State) : Prop where
  aligned : s.spAligned = true
  write : ∀ slot : Fin 11, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true
  read : ∀ slot, 3 ≤ slot → slot < 11 → s.mem.canRead (sourceWordAddress s slot) 8 = true
  separated : ∀ slot, 3 ≤ slot → slot < 11 → ∀ k : Fin 8,
    88 ≤ (sourceWordAddress s slot + BitVec.ofNat 64 k.val - s.sp).toNat

structure Staged (s t : State) (slot : Nat) : Prop where
  stack : t.sp = s.sp
  keyPtr : t.readReg64 .x19 = s.readReg64 .x19
  entropyPtr : t.readReg64 .x1 = s.readReg64 .x1
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * (slot + 3))
  status : t.status = s.status
  mem : t.mem = writeWords s.mem s.sp (messageWord s) slot
  x18 : t.readReg64 .x18 = s.readReg64 .x18
  stable : returnStable t = returnStable s

private theorem spAligned_of_sp {s t : State} (same : t.sp = s.sp) :
    t.spAligned = s.spAligned := by
  change ((t.sp &&& 15#64) == 0#64) = ((s.sp &&& 15#64) == 0#64)
  rw [same]

set_option linter.unusedSimpArgs false in
theorem staged_header (s : State) : Staged s (withHeader s) 3 := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  all_goals simp (config := { decide := true }) [withHeader, Reg.x9, Reg.x19, Reg.x1, Reg.x18]

theorem Staged.readWord {s t : State} {slot inputSlot : Nat}
    (stage : Staged s t slot) (access : PayloadAccess s) (slots : slot ≤ 11)
    (min : 3 ≤ inputSlot) (max : inputSlot < 11) :
    t.mem.read64 (sourceWordAddress s inputSlot) = s.mem.read64 (sourceWordAddress s inputSlot) := by
  rw [stage.mem]
  apply read64_eq_of_cells
  intro i
  exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by omega : 8 * slot ≤ 88) (access.separated inputSlot min max i))

theorem Staged.copyPair {s t : State} {n : Nat} (stage : Staged s t n) (access : PayloadAccess s)
    (min : 3 ≤ n) (max : n + 2 ≤ 11) (reg : BitVec 5) (off : Word)
    (first : t.readReg64 (.gpr reg) + off = sourceWordAddress s n)
    (second : t.readReg64 (.gpr reg) + off + 8#64 = sourceWordAddress s (n + 1)) :
    Staged s (runDecoded (copyPair reg off (BitVec.ofNat 64 (8 * n))) t) (n + 2) := by
  have a : t.spAligned = true := (spAligned_of_sp stage.stack).trans access.aligned
  have r0 : t.mem.canRead (sourceWordAddress s n) 8 = true := by
    rw [stage.mem]
    exact writeWords_canRead _ _ _ _ _ _ (access.read n min (by omega))
  have r1 : t.mem.canRead (sourceWordAddress s (n + 1)) 8 = true := by
    rw [stage.mem]
    exact writeWords_canRead _ _ _ _ _ _ (access.read (n + 1) (by omega) (by omega))
  have w0 : t.mem.canWrite (t.sp + BitVec.ofNat 64 (8 * n)) 8 = true := by
    rw [stage.mem, writeWords_canWrite, stage.stack]
    exact access.write ⟨n, by omega⟩
  have step : BitVec.ofNat 64 (8 * n) + 8#64 = BitVec.ofNat 64 (8 * (n + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have w1 : t.mem.canWrite (t.sp + BitVec.ofNat 64 (8 * n) + 8#64) 8 = true := by
    rw [BitVec.add_assoc, step, stage.mem, writeWords_canWrite, stage.stack]
    exact access.write ⟨n + 1, by omega⟩
  rw [copy_pair _ _ _ _ a (first ▸ r0) (second ▸ r1) w0 w1]
  rw [second, first]
  have read0 := stage.readWord access (by omega) min (by omega)
  have read1 := stage.readWord access (by omega) (by omega : 3 ≤ n + 1) (by omega : n + 1 < 11)
  rw [read0, read1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Reg.x9, Reg.x10] using stage.stack
  · simpa (config := { decide := true }) [Reg.x9, Reg.x10, Reg.x19] using stage.keyPtr
  · simpa (config := { decide := true }) [Reg.x9, Reg.x10, Reg.x1] using stage.entropyPtr
  · simp only [pc_set_mem, pc_advance, pc_write_reg64, stage.pc, BitVec.add_assoc]
    have arithmetic : 4 * (n + 2 + 3) = 4 * (n + 3) + 4 + 4 := by omega
    rw [arithmetic, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · exact stage.status
  · simp only [locality_mem_setMem, stage.stack, BitVec.add_assoc, step]
    rw [stage.mem]
    change ((writeWords s.mem s.sp (messageWord s) n).write64 (s.sp + BitVec.ofNat 64 (8 * n)) _).write64
      (s.sp + BitVec.ofNat 64 (8 * (n + 1))) _ = _
    change _ = ((writeWords s.mem s.sp (messageWord s) n).write64 (s.sp + BitVec.ofNat 64 (8 * n)) (messageWord s n)).write64
      (s.sp + BitVec.ofNat 64 (8 * (n + 1))) (messageWord s (n + 1))
    simp only [messageWord, if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n + 1 < 3 by omega)]
  · simpa (config := { decide := true }) [Reg.x9, Reg.x10, Reg.x18] using stage.x18
  · simpa [Reg.x9, Reg.x10] using stage.stable

def withPayload (s : State) : State :=
  runDecoded (copyPair 19 112 24 ++ copyPair 19 128 40 ++ copyPair 1 0 56 ++ copyPair 1 16 72) (withHeader s)

theorem payload_staged (s : State) (access : PayloadAccess s) : Staged s (withPayload s) 11 := by
  let t := withHeader s
  have h0 : Staged s t 3 := staged_header s
  let u := runDecoded (copyPair 19 112 24) t
  have h1 : Staged s u 5 := h0.copyPair access (by decide) (by decide) 19 112
    (by change t.readReg64 .x19 + 112#64 = _; rw [h0.keyPtr]; rfl)
    (by change t.readReg64 .x19 + 112#64 + 8#64 = _; rw [h0.keyPtr, BitVec.add_assoc]; rfl)
  let v := runDecoded (copyPair 19 128 40) u
  have h2 : Staged s v 7 := h1.copyPair access (by decide) (by decide) 19 128
    (by change u.readReg64 .x19 + 128#64 = _; rw [h1.keyPtr]; rfl)
    (by change u.readReg64 .x19 + 128#64 + 8#64 = _; rw [h1.keyPtr, BitVec.add_assoc]; rfl)
  let w := runDecoded (copyPair 1 0 56) v
  have h3 : Staged s w 9 := h2.copyPair access (by decide) (by decide) 1 0
    (by change v.readReg64 .x1 + 0#64 = _; rw [h2.entropyPtr]; rfl)
    (by change v.readReg64 .x1 + 0#64 + 8#64 = _; rw [h2.entropyPtr, BitVec.add_assoc]; rfl)
  have h4 := h3.copyPair access (by decide) (by decide) 1 16
    (by change w.readReg64 .x1 + 16#64 = _; rw [h3.entropyPtr]; rfl)
    (by change w.readReg64 .x1 + 16#64 + 8#64 = _; rw [h3.entropyPtr, BitVec.add_assoc]; rfl)
  simpa only [withPayload, run_decoded_append] using h4

theorem run_payload (branch : BitVec 32) (s : State) :
    runWords (payload branch) (withHeader s) = some (withPayload s) := by
  rw [runWords_decode, exact_payload]
  rfl

end Discv5.Reseed.ARM64
