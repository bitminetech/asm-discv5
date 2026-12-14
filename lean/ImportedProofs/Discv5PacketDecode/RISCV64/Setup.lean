import ImportedProofs.Discv5PacketDecode.RISCV64.Layout

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_valid regionSlice_valid regionSlice_inside)
open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

def prologue (linked : LinkedImage) : List Site := (sites linked).take 19

def saveRegisters : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def savedWord (s : CPU) (index : Nat) : BitVec 64 := s.reg saveRegisters[index]!

def saveMemory (s : CPU) : Memory :=
  Crypto.HMACSHA256.ARM64.writeWords s.mem (frameBase s) (savedWord s) 13

def setupInstructions : List Instruction :=
  [⟨.addi 2 2 (-1152#64), 4⟩,
   ⟨.store .double 1 2 0, 2⟩,
   ⟨.store .double 8 2 8, 2⟩,
   ⟨.store .double 9 2 16, 2⟩,
   ⟨.store .double 18 2 24, 2⟩,
   ⟨.store .double 19 2 32, 2⟩,
   ⟨.store .double 20 2 40, 2⟩,
   ⟨.store .double 21 2 48, 2⟩,
   ⟨.store .double 22 2 56, 2⟩,
   ⟨.store .double 23 2 64, 2⟩,
   ⟨.store .double 24 2 72, 2⟩,
   ⟨.store .double 25 2 80, 2⟩,
   ⟨.store .double 26 2 88, 2⟩,
   ⟨.store .double 27 2 96, 2⟩,
   ⟨.add 9 0 10, 2⟩, ⟨.add 18 0 11, 2⟩, ⟨.add 19 0 12, 2⟩,
   ⟨.load .double 21 9 16, 4⟩, ⟨.addi 17 0 63, 4⟩]

def setupState (linked : LinkedImage) (s : CPU) : CPU :=
  run ((prologue linked).filterMap projectedInstruction) s

def setupTrace (s : CPU) : List Access :=
  ((List.range 13).map fun i => .write (frameBase s + BitVec.ofNat 64 (8 * i)) .double) ++
    [.read (s.reg 10 + 16#64) .double]

theorem setup_instructions (linked : LinkedImage) :
    (prologue linked).filterMap projectedInstruction = setupInstructions := by
  cases linked <;> decide +kernel

private def enter (s : CPU) : CPU :=
  (s.advance 4).put 2 (frameBase s)

private def saved (s : CPU) (n : Nat) : CPU :=
  ((enter s).advance (2*n)).write
    (Crypto.HMACSHA256.ARM64.writeWords s.mem (frameBase s) (fun i => s.reg saveRegisters[i]!) n)

private theorem save_step (s : CPU) (n : Nat) (other : saveRegisters[n]! ≠ (2 : Reg)) :
    (⟨.store .double saveRegisters[n]! 2 (BitVec.ofNat 64 (8*n)), 2⟩ : Instruction).step (saved s n) =
      saved s (n+1) := by
  simp only [Instruction.step, saved, enter, Width.store, Crypto.HMACSHA256.ARM64.writeWords,
    reg_write, reg_advance, reg_put, memory_advance, memory_put, memory_write]
  simp only [if_pos rfl, if_neg other, show (2 : Reg) ≠ 0 from by decide, Bool.false_eq_true]
  simp [CPU.advance, CPU.write, BitVec.ofNat_add, Nat.mul_add, BitVec.add_assoc]
  split
  next h => rw [h]; rfl
  next _ => rfl

private theorem save_prefix_image (n : Nat) (fit : n < 13) :
    setupInstructions.take (n+2) = setupInstructions.take (n+1) ++
      [⟨.store .double saveRegisters[n]! 2 (BitVec.ofNat 64 (8*n)), 2⟩] := by
  interval_cases n <;> decide +kernel

private theorem save_register_nonsp (n : Nat) (fit : n < 13) : saveRegisters[n]! ≠ (2 : Reg) := by
  interval_cases n <;> decide +kernel

private theorem save_prefix (s : CPU) (n : Nat) (fit : n ≤ 13) :
    run (setupInstructions.take (n+1)) s = saved s n := by
  induction n with
  | zero =>
    simp [setupInstructions, run, Instruction.step, saved, enter, frameBase, BitVec.sub_eq_add_neg,
      CPU.advance, CPU.write, memory_put, memory_advance, Crypto.HMACSHA256.ARM64.writeWords]
    cases s; rfl
  | succ n ih =>
    rw [save_prefix_image n (by omega)]
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show (setupInstructions.take (n+1)).foldl (fun st i => Instruction.step i st) s = saved s n from ih (by omega)]
    exact save_step s n (save_register_nonsp n (by omega))

private theorem after_saves (s : CPU) :
    setupState .runner s = run (setupInstructions.drop 14) (saved s 13) := by
  unfold setupState
  rw [setup_instructions, ← save_prefix s 13 (by omega)]
  unfold run
  rw [← List.foldl_append, List.take_append_drop]


private theorem setup_tail : setupInstructions.drop 14 =
    [⟨.add 9 0 10, 2⟩, ⟨.add 18 0 11, 2⟩, ⟨.add 19 0 12, 2⟩,
     ⟨.load .double 21 9 16, 4⟩, ⟨.addi 17 0 63, 4⟩] := rfl

theorem setup_shape (linked : LinkedImage) (s : CPU) :
    (setupState linked s).pc = s.pc + 44#64 ∧
    (setupState linked s).reg 2 = frameBase s ∧
    (setupState linked s).reg 9 = s.reg 10 ∧
    (setupState linked s).reg 18 = s.reg 11 ∧
    (setupState linked s).reg 19 = s.reg 12 ∧
    (setupState linked s).reg 17 = 63#64 ∧
    (setupState linked s).reg 21 = (saveMemory s).read64 (s.reg 10 + 16#64) ∧
    (setupState linked s).mem = saveMemory s := by
  have same : setupState linked s = setupState .runner s := by
    unfold setupState
    rw [setup_instructions, setup_instructions]
  rw [same, after_saves, setup_tail]
  simp only [run, List.foldl_cons, List.foldl_nil, Instruction.step, pc_put, pc_advance,
    memory_put, memory_advance, reg_put, reg_advance, Width.load, saved, enter, pc_write,
    reg_write, memory_write, saveMemory, savedWord]
  simp [BitVec.add_assoc, reg_zero]
  exact ⟨rfl, rfl⟩

private theorem saves_observed (s : CPU) (n : Nat) (fit : n ≤ 13) :
    Discv5.Reseed.RISCV64.dataTrace (setupInstructions.take (n+1)) s =
      (List.range n).map (fun i => Access.write (frameBase s + BitVec.ofNat 64 (8 * i)) .double) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [save_prefix_image n (by omega), Discv5.Reseed.RISCV64.dataTrace_append,
      save_prefix s n (by omega), ih (by omega), List.range_succ, List.map_append]
    simp [Discv5.Reseed.RISCV64.dataTrace, Op.accesses, saved, enter, reg_write, reg_advance, reg_put]

theorem setup_trace (linked : LinkedImage) (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace ((prologue linked).filterMap projectedInstruction) s = setupTrace s := by
  rw [setup_instructions, ← List.take_append_drop 14 setupInstructions,
    Discv5.Reseed.RISCV64.dataTrace_append, saves_observed s 13 (by decide),
    save_prefix s 13 (by decide), setup_tail]
  simp [setupTrace, Discv5.Reseed.RISCV64.dataTrace, Instruction.step,
    Op.accesses, reg_advance, reg_put, reg_write, reg_zero, saved, enter]

theorem saved_base (s : CPU) : (savedBuffer s).base = frameBase s := by
  simp [savedBuffer, stackBuffer, stackRegion, regionSlice, frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem frame_aligned {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry linked s packet nodeId) : (frameBase s).toNat % 16 = 0 := by
  have enough : 2640 ≤ (s.reg 2#5).toNat := entry.stackAvailable
  have aligned : (s.reg 2#5).toNat % 16 = 0 := entry.stackAligned
  change (s.reg 2#5 - 1152#64).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le (show (1152#64).toNat ≤ (s.reg 2#5).toNat from Nat.le_trans (by decide) enough)]
  change ((s.reg 2#5).toNat - 1152) % 16 = 0
  omega

private theorem aligned_add (a b : Addr) (left : a.toNat % 8 = 0) (right : b.toNat % 8 = 0) :
    (a + b).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  omega

theorem setup_permitted {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry linked s packet nodeId) :
    ∀ action ∈ setupTrace s, action.permitted s.mem = true := by
  intro action present
  simp only [setupTrace, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at present
  rcases present with ⟨index, smaller, rfl⟩ | rfl
  · have saveValid : (savedBuffer s).Valid :=
      regionSlice_valid _ _ _ entry.stackAccess.valid (by change 1488 + 104 ≤ 2640; decide)
    have writable := caller_region_write s.mem (savedBuffer s) saveValid
      (fun p contains => entry.stackAccess.writes p
        (regionSlice_inside _ _ _ entry.stackAccess.valid (by change 1488 + 104 ≤ 2640; decide) p contains))
      (8 * index) 8 (by change 8 * index + 8 ≤ 104; omega)
    simp only [saved_base] at writable
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨aligned_add _ _ ?_ ?_, writable⟩
    · have := frame_aligned entry
      omega
    · simp only [BitVec.toNat_ofNat]
      omega
  · have enough : 16 + 8 ≤ (inputBuffer s packet.size).bytes := by
      have bounds := entry.packetLayout
      obtain ⟨header, _, _, data⟩ := bounds
      change 16 + 8 ≤ packet.size
      omega
    have readable := caller_region_read s.mem (inputBuffer s packet.size) entry.packetAccess.valid
      entry.packetAccess.bytes 16 8 enough
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨aligned_add _ _ (entry.argumentsAligned 10 (by simp)) (by decide), readable⟩

theorem setup_executed {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry linked s packet nodeId) :
    LogicalLocalPath linked (linkedAddress linked) s (prologue linked) (setupState linked s) := by
  have order : linearSpans 0 (prologue linked) 44 := by cases linked <;> decide +kernel
  have trace := setup_trace linked s
  have memory := LinearMemory.of_trace order entry.loaded entry.wrapperExec
    (fun action granted => setup_permitted entry action (trace ▸ granted))
  exact (memory.replay order (fun _ h => List.mem_of_mem_take h)
    (image_fits linked) (image_aligned linked) (by simpa using entry.pc)).1

end Discv5.PacketDecode.RISCV64
