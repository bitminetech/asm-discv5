import Proofs.Discv5ShellReceiveMacOSArm64ServiceReplies
import Proofs.Discv5CopyARM64Memory
import Proofs.Discv5ShellReceiveMacOSArm64Blocks
import Proofs.Discv5ShellReceiveMacOSArm64Segment

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (readBytes readBytes_length read_written)
open Discv5.ShellReceive.MacOS.X86_64 (selectByte select_socket_bit)

private theorem nth_read (m : Memory) (p : Address) (n index : Nat) (inside : index < n) :
    (readBytes m p n)[index]'(by rwa [readBytes_length]) =
      m.read8 (p + BitVec.ofNat 64 index) := by
  induction n generalizing p index with
  | zero => omega
  | succ n ih =>
    cases index with
    | zero =>
      change m.read8 p = m.read8 (p + 0#64)
      rw [BitVec.add_zero]
    | succ index =>
      change (readBytes m (p + 1) n)[index]'(by rw [readBytes_length]; omega) = _
      rw [ih _ _ (by omega), BitVec.add_assoc]
      change m.read8 (p + (BitVec.ofNat 64 1 + BitVec.ofNat 64 index)) = _
      rw [← BitVec.ofNat_add,
        Nat.add_comm 1 index]

theorem copied_select_byte (m : Memory) (p : Address) (socket queue index : Nat)
    (socketReady queueReady : Bool)
    (fit : 4 * selectWords socket queue ≤ 2 ^ 64)
    (inside : index < 4 * selectWords socket queue) :
    let bytes := (List.range (4 * selectWords socket queue)).map (selectByte socket queue socketReady queueReady)
    (m.writeBytes p bytes).read8 (p + BitVec.ofNat 64 index) =
      selectByte socket queue socketReady queueReady index := by
  let bytes := (List.range (4 * selectWords socket queue)).map (selectByte socket queue socketReady queueReady)
  have size : bytes.length = 4 * selectWords socket queue := by simp [bytes]
  have written : readBytes (m.writeBytes p bytes) p bytes.length = bytes :=
    read_written m p bytes (size.symm ▸ fit)
  have writtenIndex : index < bytes.length := by simpa only [size] using inside
  have actual := nth_read (m.writeBytes p bytes) p bytes.length index writtenIndex
  have raw := congrArg (fun ws : List (BitVec 8) => ws[index]!) written
  dsimp only at raw
  rw [getElem!_pos (readBytes (m.writeBytes p bytes) p bytes.length) index (by rwa [readBytes_length]),
    getElem!_pos bytes index writtenIndex] at raw
  change (m.writeBytes p bytes).read8 (p + BitVec.ofNat 64 index) = _
  rw [← actual, raw]
  simp [bytes]

theorem copied_select_socket_bit (m : Memory) (p : Address) (socket queue : Nat)
    (socketReady queueReady : Bool) (distinct : socket ≠ queue)
    (fit : 4 * selectWords socket queue ≤ 2 ^ 64) :
    let bytes := (List.range (4 * selectWords socket queue)).map (selectByte socket queue socketReady queueReady)
    ((m.writeBytes p bytes).read8 (p + BitVec.ofNat 64 (socket / 8))).getLsbD (socket % 8) =
      socketReady := by
  have inside : socket / 8 < 4 * selectWords socket queue := by
    have within : socket ≤ max socket queue := Nat.le_max_left ..
    unfold selectWords
    omega
  dsimp only
  rw [copied_select_byte m p socket queue (socket / 8) socketReady queueReady fit inside]
  exact select_socket_bit socket queue socketReady queueReady distinct

private theorem word_bit (m : Memory) (p : Address) (bit : Nat) (inside : bit < 32) :
    (m.read32 p).getLsbD bit = (m.read8 (p + BitVec.ofNat 64 (bit / 8))).getLsbD (bit % 8) := by
  simp only [Memory.read32, BitVec.getLsbD_append]
  have split : bit / 8 = 0 ∨ bit / 8 = 1 ∨ bit / 8 = 2 ∨ bit / 8 = 3 := by omega
  rcases split with h | h | h | h
  · have bound : bit < 8 := by omega
    rw [h, Nat.mod_eq_of_lt bound]
    simp [bound]
  · have lo : ¬bit < 8 := by omega
    have index : bit % 8 = bit - 8 := by omega
    rw [h, index]
    simp [lo, show bit - 8 < 8 by omega]
  · have index : bit % 8 = bit - 16 := by omega
    rw [h, index]
    simp [show ¬bit < 8 by omega, show ¬bit - 8 < 8 by omega,
      show bit - 16 < 8 by omega, show bit - 8 - 8 = bit - 16 by omega]
  · have index : bit % 8 = bit - 24 := by omega
    rw [h, index]
    simp [show ¬bit < 8 by omega, show ¬bit - 8 < 8 by omega,
      show ¬bit - 8 - 8 < 8 by omega, show bit - 8 - 8 - 8 = bit - 24 by omega]

theorem copied_select_socket_word (m : Memory) (p : Address) (socket queue : Nat)
    (socketReady queueReady : Bool) (distinct : socket ≠ queue)
    (fit : 4 * selectWords socket queue ≤ 2 ^ 64) :
    let bytes := (List.range (4 * selectWords socket queue)).map (selectByte socket queue socketReady queueReady)
    ((m.writeBytes p bytes).read32 (p + BitVec.ofNat 64 (4 * (socket / 32)))).getLsbD (socket % 32) =
      socketReady := by
  dsimp only
  rw [word_bit _ _ _ (Nat.mod_lt _ (by decide)), BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show 4 * (socket / 32) + (socket % 32) / 8 = socket / 8 by omega,
    show (socket % 32) % 8 = socket % 8 by omega]
  exact copied_select_socket_bit m p socket queue socketReady queueReady distinct fit

def selectResultBlock : List Instr :=
  [.ldr .W64 .X64 false (.gpr 11) (.Offset .sp 264),
   .ldr .W32 .W32 false (.gpr 9) (.Offset .sp 200),
   .bitfield .W32 .UBFM (.gpr 10) (.gpr 9) 5 31,
   .ldr .W32 .W32 false (.gpr 12) (.RegOffset (.gpr 11) (.gpr 10) .UXTW 2),
   .dataProc2 .W32 .LSRV (.gpr 12) (.gpr 12) (.gpr 9),
   .logicalImm .W32 .AND (.gpr 22) (.gpr 12) 0x100000001]

theorem select_result_image : ((Linked.words.drop (532 / 4)).take 6).map decode =
    selectResultBlock.map some := by decide +kernel

private theorem read_write_gpr_same (s : State) (i : BitVec 5) (value : Address) (general : i ≠ 31#5) :
    (s.writeReg .W32 (.gpr i) value).readReg32 (.gpr i) = value.truncate 32 := by
  simp [State.writeReg, State.readReg32, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le, general]

private theorem mask_result (value : BitVec 32) :
    value &&& 1#32 = if value.getLsbD 0 then 1 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [BitVec.getLsbD_and]
  by_cases first : i = 0
  · subst i
    cases value.getLsbD 0 <;> simp
  · have low : (1#32 : BitVec 32).getLsbD i = false := by
      cases i with
      | zero => contradiction
      | succ i => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    rw [low]
    cases value.getLsbD 0 <;> simp [low]

theorem select_mask_execution (base : Address) (s : State) :
    let p := linkedProgram base
    let word := s.readReg32 (.gpr 12)
    let fd := s.readReg32 (.gpr 9)
    let shifted := p.evalInst (.dataProc2 .W32 .LSRV (.gpr 12) (.gpr 12) (.gpr 9)) s
    let tested := p.evalInst (.logicalImm .W32 .AND (.gpr 22) (.gpr 12) 0x100000001) shifted
    tested.readReg32 (.gpr 22) =
      if word.getLsbD (fd.toNat % 32) then 1 else 0 := by
  dsimp only
  let word := s.readReg32 (.gpr 12)
  let fd := s.readReg32 (.gpr 9)
  let shift := word >>> (fd.toNat % 32)
  let shifted := (s.writeReg .W32 (.gpr 12) (shift.zeroExtend 64)).advancePC
  have shiftedResult : (linkedProgram base).evalInst
      (.dataProc2 .W32 .LSRV (.gpr 12) (.gpr 12) (.gpr 9)) s = shifted := by
    simp [Program.evalInst, execInstWithSvc, shift32, State.readReg, shift, shifted, fd, word]
  rw [shiftedResult]
  have register : shifted.readReg32 (.gpr 12) = shift := by
    change (s.writeReg .W32 (.gpr 12) (shift.zeroExtend 64)).readReg32 (.gpr 12) = _
    rw [read_write_gpr_same _ _ _ (by decide)]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have masked : ((linkedProgram base).evalInst
      (.logicalImm .W32 .AND (.gpr 22) (.gpr 12) 0x100000001) shifted).readReg32 (.gpr 22) = shift &&& 1#32 := by
    have effectiveMask (x : BitVec 32) :
        ((x.zeroExtend 64 &&& 0x100000001#64).truncate 32) = x &&& 1#32 := by
      rw [BitVec.truncate, BitVec.setWidth_and]
      simp [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
    change ((shifted.writeReg .W32 (.gpr 22)
      ((((shifted.readReg32 (.gpr 12)).zeroExtend 64 &&& 0x100000001#64).truncate 32).zeroExtend 64)).advancePC).readReg32 (.gpr 22) = _
    rw [effectiveMask, register]
    change (shifted.writeReg .W32 (.gpr 22) ((shift &&& 1#32).zeroExtend 64)).readReg32 (.gpr 22) = _
    rw [read_write_gpr_same _ _ _ (by decide)]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  rw [masked, mask_result]
  simp [shift, word, fd]

theorem select_word_load (base : Address) (s : State)
    (aligned : s.spAligned = true)
    (pointerGrant : s.mem.canRead (s.sp + 264) 8 = true)
    (socketGrant : s.mem.canRead (s.sp + 200) 4 = true)
    (wordGrant : s.mem.canRead
      (s.mem.read64 (s.sp + 264) + BitVec.ofNat 64 (4 * ((s.mem.read32 (s.sp + 200)).toNat / 32))) 4 = true) :
    let pre := (selectResultBlock.take 4).foldl (fun t ins => (linkedProgram base).evalInst ins t) s
    pre.readReg32 (.gpr 9) = s.mem.read32 (s.sp + 200) ∧
    pre.readReg32 (.gpr 12) = s.mem.read32
      (s.mem.read64 (s.sp + 264) + BitVec.ofNat 64 (4 * ((s.mem.read32 (s.sp + 200)).toNat / 32))) := by
  dsimp only [selectResultBlock, List.take, List.foldl_cons, List.foldl_nil]
  have a : (linkedProgram base).evalInst
      (.ldr .W64 .X64 false (.gpr 11) (.Offset .sp 264)) s =
      (s.writeReg64 (.gpr 11) (s.mem.read64 (s.sp + 264))).advancePC :=
    stackLoad64 base s _ _ aligned pointerGrant
  rw [a]
  let pointer := s.mem.read64 (s.sp + 264)
  let fd := s.mem.read32 (s.sp + 200)
  let t := (s.writeReg64 (.gpr 11) pointer).advancePC
  have b : (linkedProgram base).evalInst
      (.ldr .W32 .W32 false (.gpr 9) (.Offset .sp 200)) t =
      (t.writeReg .W32 (.gpr 9) (fd.zeroExtend 64)).advancePC :=
    localLoad32 base t _ _ aligned socketGrant
  rw [b]
  let u := (t.writeReg .W32 (.gpr 9) (fd.zeroExtend 64)).advancePC
  have ufd : u.readReg32 (.gpr 9) = fd := by
    change (t.writeReg .W32 (.gpr 9) (fd.zeroExtend 64)).readReg32 (.gpr 9) = fd
    rw [read_write_gpr_same _ _ _ (by decide)]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  let index := fd >>> 5
  let v := (u.writeReg .W32 (.gpr 10) (index.zeroExtend 64)).advancePC
  have idxEffect (x : BitVec 32) :
      evalBitfield .W32 .UBFM 0 (x.zeroExtend 64) 5 31 = (x >>> 5).zeroExtend 64 := by
    have same : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    simp [evalBitfield, same, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have bound := x.isLt
    omega
  have c : (linkedProgram base).evalInst (.bitfield .W32 .UBFM (.gpr 10) (.gpr 9) 5 31) u = v := by
    have source : u.readReg .W32 (.gpr 9) = fd.zeroExtend 64 := by
      change (u.readReg32 (.gpr 9)).zeroExtend 64 = _
      rw [ufd]
    change (u.writeReg .W32 (.gpr 10)
      (evalBitfield .W32 .UBFM (u.readReg .W32 (.gpr 10)) (u.readReg .W32 (.gpr 9)) 5 31)).advancePC = _
    rw [source]
    have dest (x : Address) : evalBitfield .W32 .UBFM x (fd.zeroExtend 64) 5 31 =
        evalBitfield .W32 .UBFM 0 (fd.zeroExtend 64) 5 31 := rfl
    rw [dest, idxEffect]
  rw [c]
  let address := pointer + BitVec.ofNat 64 (4 * (fd.toNat / 32))
  have vIndex : v.readReg32 (.gpr 10) = index := by
    change (u.writeReg .W32 (.gpr 10) (index.zeroExtend 64)).readReg32 (.gpr 10) = index
    rw [read_write_gpr_same _ _ _ (by decide)]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have vPointer : v.readReg64 (.gpr 11) = pointer := rfl
  have addr : (evalAddrMode v (.RegOffset (.gpr 11) (.gpr 10) .UXTW 2)).1 = address := by
    change v.readReg64 (.gpr 11) + ((v.readReg32 (.gpr 10)).zeroExtend 64 <<< 2) = _
    rw [vPointer, vIndex]
    have scale : (index.zeroExtend 64 <<< 2) = BitVec.ofNat 64 (4 * (fd.toNat / 32)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by have := index.isLt; omega : index.toNat < 2^64)]
      rw [show index.toNat = fd.toNat / 32 by simp [index, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]]
      simp [Nat.shiftLeft_eq, Nat.mul_comm]
    rw [scale]
  have d : (linkedProgram base).evalInst
      (.ldr .W32 .W32 false (.gpr 12) (.RegOffset (.gpr 11) (.gpr 10) .UXTW 2)) v =
      (v.writeReg .W32 (.gpr 12) ((s.mem.read32 address).zeroExtend 64)).advancePC := by
    change (if !(v.mem.canRead (evalAddrMode v (.RegOffset (.gpr 11) (.gpr 10) .UXTW 2)).1 4)
      then _ else _) = _
    have canRead : v.mem.canRead address 4 = true := wordGrant
    rw [addr, canRead]
    change (v.writeReg .W32 (.gpr 12)
      ((s.mem.read32 (evalAddrMode v (.RegOffset (.gpr 11) (.gpr 10) .UXTW 2)).1).zeroExtend 64)).advancePC = _
    rw [addr]
  rw [d]
  refine ⟨ufd, ?_⟩
  change (v.writeReg .W32 (.gpr 12) ((s.mem.read32 address).zeroExtend 64)).readReg32 (.gpr 12) =
    s.mem.read32 address
  rw [read_write_gpr_same _ _ _ (by decide)]
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]

theorem select_copyout_route (base : Address) (s : State) (old : Memory) (bitmap : Address)
    (socket queue : Nat) (socketReady queueReady : Bool) (distinct : socket ≠ queue)
    (fit : 4 * selectWords socket queue ≤ 2 ^ 64)
    (memory : s.mem = old.writeBytes bitmap
      ((List.range (4 * selectWords socket queue)).map (selectByte socket queue socketReady queueReady)))
    (pointer : s.mem.read64 (s.sp + 264) = bitmap)
    (descriptor : (s.mem.read32 (s.sp + 200)).toNat = socket)
    (aligned : s.spAligned = true)
    (pointerGrant : s.mem.canRead (s.sp + 264) 8 = true)
    (socketGrant : s.mem.canRead (s.sp + 200) 4 = true)
    (wordGrant : s.mem.canRead (bitmap + BitVec.ofNat 64 (4 * (socket / 32))) 4 = true) :
    let t := selectResultBlock.foldl (fun t ins => (linkedProgram base).evalInst ins t) s
    t.readReg32 (.gpr 22) = if socketReady then 1 else 0 := by
  have grant : s.mem.canRead
      (s.mem.read64 (s.sp + 264) + BitVec.ofNat 64 (4 * ((s.mem.read32 (s.sp + 200)).toNat / 32))) 4 =
      true := by rwa [pointer, descriptor]
  obtain ⟨fd, word⟩ := select_word_load base s aligned pointerGrant socketGrant grant
  let pre := (selectResultBlock.take 4).foldl (fun t ins => (linkedProgram base).evalInst ins t) s
  change pre.readReg32 (.gpr 9) = s.mem.read32 (s.sp + 200) at fd
  change pre.readReg32 (.gpr 12) = _ at word
  change ((linkedProgram base).evalInst (.logicalImm .W32 .AND (.gpr 22) (.gpr 12) 0x100000001)
    ((linkedProgram base).evalInst (.dataProc2 .W32 .LSRV (.gpr 12) (.gpr 12) (.gpr 9)) pre)).readReg32 (.gpr 22) = _
  rw [select_mask_execution, fd, word, pointer, descriptor, memory]
  rw [copied_select_socket_word old bitmap socket queue socketReady queueReady distinct fit]

end Discv5.ShellReceive.MacOS.ARM64
