import ImportedProofs.Discv5RandomARM64.PreparationPath
import ImportedProofs.Discv5ReseedARM64.ChildPermission

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word writeWords writeWords_word writeWords_byte writeWords_outside
  codeLoaded_through_cells)

def inputWord (s : State) (slot : Nat) : Word :=
  if slot = 7 then s.mem.read64 (counterAddress s) else messageWord s slot

theorem prepared_mem (s : State) (key : KeyAccess s) (counter : CounterAccess s) :
    (prepared s).mem = (writeWords s.mem s.sp (inputWord s) 8).write64
      (counterAddress s) (s.mem.read64 (counterAddress s) + 1#64) := by
  have staged := key_staged s key
  change (((withKey s).mem.write64 (privateCounter (withKey s))
    ((withKey s).mem.read64 (counterAddress (withKey s)))).write64
    (counterAddress (withKey s)) ((withKey s).mem.read64 (counterAddress (withKey s)) + 1#64)) = _
  rw [old_counter s key counter]
  have sameCounter : counterAddress (withKey s) = counterAddress s := by
    simp only [counterAddress, staged.keyPtr]
  rw [sameCounter, staged.mem]
  simp only [privateCounter, staged.stack]
  rfl

structure PreparedRegisters (s t : State) : Prop where
  sp : t.sp = s.sp
  input : t.readReg64 .x0 = s.sp
  digest : t.readReg64 .x1 = s.sp + 64#64
  root : t.readReg64 .x19 = s.readReg64 .x19
  destination : t.readReg64 .x20 = s.readReg64 .x20
  remaining : t.readReg64 .x21 = s.readReg64 .x21
  status : t.status = s.status
  stable : returnStable t = returnStable s

theorem prepared_registers (s : State) (key : KeyAccess s) :
    PreparedRegisters s (prepared s) := by
  have staged := key_staged s key
  refine ⟨staged.stack, ?_, ?_, ?_, ?_, ?_, staged.status, ?_⟩
  · change (shaArguments (counterUpdate (withKey s))).readReg64 .x0 = _
    rw [shaArguments]
    simp (config := {decide := true}) [Reg.x0, Reg.x1]
    exact staged.stack
  · change (shaArguments (counterUpdate (withKey s))).readReg64 .x1 = _
    rw [shaArguments]
    simp (config := {decide := true}) [Reg.x1]
    exact staged.stack
  · simpa (config := {decide := true}) [prepared, shaArguments, counterUpdate, Reg.x0, Reg.x1, Reg.x9, Reg.x19]
      using staged.keyPtr
  · simpa (config := {decide := true}) [prepared, shaArguments, counterUpdate, Reg.x0, Reg.x1, Reg.x9, Reg.x20]
      using staged.destination
  · simpa (config := {decide := true}) [prepared, shaArguments, counterUpdate, Reg.x0, Reg.x1, Reg.x9, Reg.x21]
      using staged.remaining
  · simpa [prepared, shaArguments, counterUpdate, Reg.x0, Reg.x1, Reg.x9] using staged.stable

theorem prepared_input_word (s : State) (key : KeyAccess s) (counter : CounterAccess s)
    (slot : Fin 8)
    (apart : ∀ k : Fin 8, 8 ≤
      ((s.sp + BitVec.ofNat 64 (8 * slot.val)) + BitVec.ofNat 64 k.val - counterAddress s).toNat) :
    (prepared s).mem.read64 (s.sp + BitVec.ofNat 64 (8 * slot.val)) = inputWord s slot := by
  rw [prepared_mem s key counter, ← writeWords_word s.mem s.sp (inputWord s) 8 slot.val slot.isLt
    (by decide)]
  apply Discv5.Reseed.ARM64.read64_eq_of_cells
  intro k
  exact write64_cells_outside _ _ _ _ (apart k)

theorem prepared_input_byte (s : State) (key : KeyAccess s) (counter : CounterAccess s)
    (slot : Fin 8) (k : Fin 8)
    (apart : 8 ≤
      ((s.sp + BitVec.ofNat 64 (8 * slot.val)) + BitVec.ofNat 64 k.val - counterAddress s).toNat) :
    (prepared s).mem.read8 ((s.sp + BitVec.ofNat 64 (8 * slot.val)) + BitVec.ofNat 64 k.val) =
      (inputWord s slot).extractLsb' (8 * k.val) 8 := by
  rw [prepared_mem s key counter, ← writeWords_byte s.mem s.sp (inputWord s) 8 slot.val k slot.isLt
    (by decide)]
  unfold Arm64.Memory.read8
  rw [write64_cells_outside _ _ _ _ apart]

theorem prepared_counter_byte (s : State) (key : KeyAccess s) (counter : CounterAccess s)
    (k : Fin 8) :
    (prepared s).mem.read8 (counterAddress s + BitVec.ofNat 64 k.val) =
      (s.mem.read64 (counterAddress s) + 1#64).extractLsb' (8 * k.val) 8 := by
  rw [prepared_mem s key counter]
  exact write64_byte _ _ _ _

theorem prepared_outside (s : State) (key : KeyAccess s) (counter : CounterAccess s)
    (p : Word) (frame : 64 ≤ (p - s.sp).toNat) (state : 8 ≤ (p - counterAddress s).toNat) :
    (prepared s).mem.cells p = s.mem.cells p := by
  rw [prepared_mem s key counter, write64_cells_outside _ _ _ _ state]
  exact writeWords_outside _ _ _ _ _ frame

theorem prepared_code {prog : Program} {s : State}
    (key : KeyAccess s) (counter : CounterAccess s) (loaded : prog.CodeLoaded s.mem)
    (apart : ∀ j, j < prog.code.length →
      64 ≤ (prog.base + BitVec.ofNat 64 j - s.sp).toNat ∧
      8 ≤ (prog.base + BitVec.ofNat 64 j - counterAddress s).toNat) :
    prog.CodeLoaded (withHeader s).mem ∧ prog.CodeLoaded (withKey s).mem ∧
      prog.CodeLoaded (counterUpdate (withKey s)).mem ∧ prog.CodeLoaded (prepared s).mem := by
  have h0 := staged_header s
  have h1 := key_staged s key
  have p : prog.CodeLoaded (prepared s).mem := by
    apply codeLoaded_through_cells loaded
    intro j inside
    exact prepared_outside s key counter _ (apart j inside).1 (apart j inside).2
  refine ⟨?_, ?_, ?_, p⟩
  · apply codeLoaded_through_cells loaded
    intro j inside
    rw [h0.mem]
    exact writeWords_outside _ _ _ _ _ (by have := (apart j inside).1; omega)
  · apply codeLoaded_through_cells loaded
    intro j inside
    rw [h1.mem]
    exact writeWords_outside _ _ _ _ _ (by have := (apart j inside).1; omega)
  · exact p

end Discv5.Random.ARM64
