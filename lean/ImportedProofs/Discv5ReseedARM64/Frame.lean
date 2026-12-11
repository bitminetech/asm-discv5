import ImportedProofs.Discv5ReseedARM64.Layout

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported

-- The frame follows the same AAPCS64 save sequence used by asm-crypto's HMAC
-- proof at 0e78dcddb1b557574bd8c871eae3ee90ba2c0b91.
def saveCode (frame : Word) : List Arm64.Instr := [
  .stp .W64 .x29 .lr (.PreIndex .sp (-frame)),
  .addSubImm .W64 .ADD .x29 .sp 0#12 false,
  .stp .W64 .x19 .x20 (.Offset .sp 16#64),
  .stp .W64 .x21 .x22 (.Offset .sp 32#64),
  .stp .W64 .x23 .x24 (.Offset .sp 48#64),
  .stp .W64 .x25 .x26 (.Offset .sp 64#64),
  .stp .W64 .x27 .x28 (.Offset .sp 80#64)]

/-- Little-endian words written in increasing address order. -/
def writeWords (m : Arm64.Memory) (base : Word) (word : Nat → Word) : Nat → Arm64.Memory
  | 0 => m
  | n + 1 => (writeWords m base word n).write64 (base + BitVec.ofNat 64 (8 * n)) (word n)

@[simp] theorem writeWords_perm (m : Arm64.Memory) (base : Word) (word : Nat → Word)
    (n : Nat) (p : Word) : (writeWords m base word n).perm p = m.perm p := by
  induction n <;> simp_all [writeWords, Arm64.Memory.write64, perm_write8]

@[simp] theorem writeWords_canWrite (m : Arm64.Memory) (base : Word) (word : Nat → Word)
    (n : Nat) (p : Word) (width : Nat) :
    (writeWords m base word n).canWrite p width = m.canWrite p width := by
  induction n <;> simp_all [writeWords]

theorem writeWords_canRead (m : Arm64.Memory) (base : Word) (word : Nat → Word)
    (n : Nat) (p : Word) (width : Nat) (read : m.canRead p width = true) :
    (writeWords m base word n).canRead p width = true := by
  induction n with
  | zero => exact read
  | succ n ih => exact canRead_write64 _ _ _ _ _ ih

theorem writeWords_outside (m : Arm64.Memory) (base : Word) (word : Nat → Word)
    (n : Nat) (p : Word) (outside : 8 * n ≤ (p - base).toNat) :
    (writeWords m base word n).cells p = m.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have apart : 8 ≤ (p - (base + BitVec.ofNat 64 (8 * n))).toNat := by
      by_contra! close
      let d := (p - (base + BitVec.ofNat 64 (8 * n))).toNat
      have address : base + BitVec.ofNat 64 (8 * n + d) = p := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact address_reconstruct _ _
      have dBound : 8 * n + d < 2 ^ 64 := by
        have cap := (p - base).isLt
        change d < 8 at close
        omega
      have dist : (p - base).toNat = 8 * n + d := by
        rw [← address, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt dBound]
      change d < 8 at close
      omega
    exact (write64_cells_outside _ _ _ _ apart).trans (ih (by omega))

theorem writeWords_byte (m : Arm64.Memory) (base : Word) (word : Nat → Word)
    (n i : Nat) (k : Fin 8) (index : i < n) (extent : 8 * n < 2 ^ 64) :
    (writeWords m base word n).read8 ((base + BitVec.ofNat 64 (8 * i)) +
      BitVec.ofNat 64 k.val) = (word i).extractLsb' (8 * k.val) 8 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : i = n
    · subst i
      exact write64_byte _ _ _ _
    · have before : i < n := by omega
      have apart (j : Fin 8) : (base + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 k.val ≠
          (base + BitVec.ofNat 64 (8 * n)) + BitVec.ofNat 64 j.val := by
        intro eq
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at eq
        have smallK := k.isLt
        have smallJ := j.isLt
        have eqNat := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i + k.val < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 * n + j.val < 2 ^ 64)] at eqNat
        omega
      change ((writeWords m base word n).write64 (base + BitVec.ofNat 64 (8 * n))
        (word n)).read8 _ = _
      rw [read8_write64_outside_ne _ _ _ _ apart]
      exact ih before (by omega)

theorem writeWords_word (m : Arm64.Memory) (base : Word) (word : Nat → Word)
    (n i : Nat) (index : i < n) (extent : 8 * n < 2 ^ 64) :
    (writeWords m base word n).read64 (base + BitVec.ofNat 64 (8 * i)) = word i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let byte : Fin 8 := ⟨j / 8, by omega⟩
  have octet := writeWords_byte m base word n i byte index extent
  rw [← read64_byte] at octet
  have bit := congrArg (fun b : BitVec 8 => b.getLsbD (j % 8)) octet
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 8), decide_true,
    Bool.true_and] at bit
  have bitIndex : 8 * byte.val + j % 8 = j := by dsimp [byte]; omega
  rwa [bitIndex] at bit

theorem read64_eq_of_cells {m n : Arm64.Memory} (base : Word)
    (same : ∀ i : Fin 8, m.cells (base + BitVec.ofNat 64 i.val) =
      n.cells (base + BitVec.ofNat 64 i.val)) : m.read64 base = n.read64 base := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let byte : Fin 8 := ⟨j / 8, by omega⟩
  have hbyte : m.read8 (base + BitVec.ofNat 64 byte.val) =
      n.read8 (base + BitVec.ofNat 64 byte.val) := by
    unfold Arm64.Memory.read8
    rw [same byte]
  rw [← read64_byte, ← read64_byte] at hbyte
  have bit := congrArg (fun octet : BitVec 8 => octet.getLsbD (j % 8)) hbyte
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 8), decide_true,
    Bool.true_and] at bit
  have position : 8 * byte.val + j % 8 = j := by dsimp [byte]; omega
  rwa [position] at bit

def savedRegister (i : Nat) : Arm64.Reg :=
  if i = 0 then .x29 else
  if i = 1 then .lr else
    .gpr (BitVec.ofNat 5 (17 + i))

def frameMem (s : Arm64.State) (frame : Word) : Arm64.Memory :=
  writeWords s.mem (s.sp - frame) (fun i => s.readReg64 (savedRegister i)) 12

def enteredState (s : Arm64.State) (frame : Word) : Arm64.State :=
  let stack := s.sp - frame
  let saved := (s.setMem (frameMem s frame)).writeReg64 .sp stack
  (saved.writeReg64 .x29 stack).setPC (s.pc + 28#64)

private theorem aligned_setMem (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).spAligned = s.spAligned := rfl

private theorem aligned_stack (s : Arm64.State) (sp : Word) :
    (s.writeReg64 .sp sp).spAligned = ((sp &&& 15#64) == 0#64) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem enter_code (s : Arm64.State) (frame : Word)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - frame) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - frame + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded (saveCode frame) s = enteredState s frame := by
  have w0 : s.mem.canWrite (s.sp - frame) 8 = true := by simpa using canWrite ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp - frame + 8#64) 8 = true := canWrite ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp - frame + 16#64) 8 = true := canWrite ⟨2, by decide⟩
  have w3 : s.mem.canWrite (s.sp - frame + 24#64) 8 = true := canWrite ⟨3, by decide⟩
  have w4 : s.mem.canWrite (s.sp - frame + 32#64) 8 = true := canWrite ⟨4, by decide⟩
  have w5 : s.mem.canWrite (s.sp - frame + 40#64) 8 = true := canWrite ⟨5, by decide⟩
  have w6 : s.mem.canWrite (s.sp - frame + 48#64) 8 = true := canWrite ⟨6, by decide⟩
  have w7 : s.mem.canWrite (s.sp - frame + 56#64) 8 = true := canWrite ⟨7, by decide⟩
  have w8 : s.mem.canWrite (s.sp - frame + 64#64) 8 = true := canWrite ⟨8, by decide⟩
  have w9 : s.mem.canWrite (s.sp - frame + 72#64) 8 = true := canWrite ⟨9, by decide⟩
  have w10 : s.mem.canWrite (s.sp - frame + 80#64) 8 = true := canWrite ⟨10, by decide⟩
  have w11 : s.mem.canWrite (s.sp - frame + 88#64) 8 = true := canWrite ⟨11, by decide⟩
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] at frameAligned w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11
  simp (config := { decide := true, maxDischargeDepth := 64 }) [saveCode, runDecoded,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    aligned, frameAligned, aligned_stack, aligned_setMem, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    addWithCarry64_add, Arm64.Reg.x29, Arm64.Reg.lr, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26,
    Arm64.Reg.x27, Arm64.Reg.x28, enteredState, frameMem, writeWords, savedRegister,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
  simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setMem, Arm64.RegFile.write,
    Arm64.RegFile.read, BitVec.add_assoc]


def savePrefix (branch : BitVec 32) : List (BitVec 32) := (words branch).toList.take 7

theorem save_prefix_decoded (branch : BitVec 32) :
    (savePrefix branch).mapM decode = some (saveCode 96#64) := by rfl

theorem save_prefix_run (branch : BitVec 32) (s : State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runWords (savePrefix branch) s = some (enteredState s 96#64) := by
  rw [runWords_decode, save_prefix_decoded]
  exact congrArg some (enter_code s _ aligned frameAligned canWrite)

end Discv5.Reseed.ARM64
