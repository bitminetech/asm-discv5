import Proofs.Discv5ShellReceiveMacOSX86Access
import Proofs.Discv5ShellReceiveMacOSSelectCompletion

namespace Discv5.ShellReceive.MacOS.X86_64
open X86

def copyOut (whereTo : Val) (value : Nat → BitVec 8) : Nat → Mem → Mem
  | 0, memory => memory
  | length + 1, memory =>
    (copyOut whereTo value length memory).write (whereTo + BitVec.ofNat 64 length) (value length)

theorem copy_outside (m : Mem) (base : Val) (value : Nat → BitVec 8)
    (length : Nat) (pointer : Val)
    (outside : ∀ i < length, pointer ≠ base + BitVec.ofNat 64 i) :
    (copyOut base value length m).read pointer = m.read pointer := by
  induction length with
  | zero => rfl
  | succ length ih =>
    rw [copyOut, Mem.read_write_ne _ _ _ _ (outside length (by omega))]
    exact ih (fun i fits => outside i (by omega))

theorem copy_byte (m : Mem) (base : Val) (value : Nat → BitVec 8)
    (length i : Nat) (within : i < length) (fit : length ≤ 2^64) :
    (copyOut base value length m).read (base + BitVec.ofNat 64 i) = value i := by
  induction length with
  | zero => omega
  | succ length ih =>
    by_cases newest : i = length
    · subst i
      rw [copyOut, Mem.read_write_same]
    · rw [copyOut, Mem.read_write_ne]
      · exact ih (by omega) (by omega)
      · intro equal
        have bits := (BitVec.add_right_inj base).mp equal
        have nums := congrArg BitVec.toNat bits
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
          Nat.mod_eq_of_lt (show length < 2^64 by omega)] at nums
        exact newest nums

def descriptorMaskByte (descriptor byte : Nat) : BitVec 8 :=
  if byte = descriptor / 8 then 1#8 <<< (descriptor % 8) else 0

def selectByte (socket queue : Nat) (socketReady queueReady : Bool) (byte : Nat) : BitVec 8 :=
  (if socketReady then descriptorMaskByte socket byte else 0) |||
  (if queueReady then descriptorMaskByte queue byte else 0)

theorem descriptor_mask_get (descriptor byte bit : Nat) :
    (descriptorMaskByte descriptor byte).getLsbD bit =
      decide (byte = descriptor / 8 ∧ bit = descriptor % 8) := by
  by_cases sameByte : byte = descriptor / 8
  · subst byte
    simp only [descriptorMaskByte, if_true, BitVec.getLsbD_shiftLeft, true_and]
    have inside : descriptor % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [show (1#8 : BitVec 8) = BitVec.ofNat 8 1 from rfl, BitVec.getLsbD_ofNat]
    have h (n : Nat) : (1 : Nat).testBit n = decide (n = 0) := by
      cases n <;> simp [Nat.testBit_succ]
    rw [h]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · simp [descriptorMaskByte, sameByte]

theorem select_socket_bit (socket queue : Nat) (socketReady queueReady : Bool)
    (distinct : socket ≠ queue) :
    (selectByte socket queue socketReady queueReady (socket / 8)).getLsbD (socket % 8) =
      socketReady := by
  have separated : ¬(socket / 8 = queue / 8 ∧ socket % 8 = queue % 8) := by
    intro equal
    omega
  cases socketReady <;> cases queueReady <;>
    simp [selectByte, BitVec.getLsbD_or, descriptor_mask_get, separated]

/-- Successful Darwin select copyout stores the complete readfds bitmap.
The actual BT used by receive tests the socket bit, even when the timer
occupies another bit in the same byte. -/
theorem select_copyout_socket (s : Cpu) (socket queue : Nat) (socketReady queueReady : Bool)
    (live : s.ms = none)
    (nonnegative : s.regs.rcx.getLsbD 31 = false)
    (descriptor : (Value.trunc .d s.regs.rcx).toNat = socket)
    (distinct : socket ≠ queue)
    (size : 4 * selectWords socket queue ≤ 2^64)
    (canonicalByte : canonical (byteAddress s) = true) :
    let returned := {s with
      mem := copyOut s.regs.rax (selectByte socket queue socketReady queueReady)
        (4 * selectWords socket queue) s.mem}
    (step (bitsetAccess .bt) returned).flags.cf = socketReady := by
  dsimp only
  let returned : Cpu := {s with
    mem := copyOut s.regs.rax (selectByte socket queue socketReady queueReady)
      (4 * selectWords socket queue) s.mem}
  have sameAddress : byteAddress returned = byteAddress s := rfl
  have sameIndex : bitIndex returned = socket % 8 := by
    unfold bitIndex
    change (Value.trunc .d s.regs.rcx).toNat % 8 = _
    rw [descriptor]
  have address := (descriptor_addresses s nonnegative).1
  change byteAddress s = _ at address
  rw [descriptor] at address
  have within : socket / 8 < 4 * selectWords socket queue := by
    have le : socket ≤ max socket queue := Nat.le_max_left ..
    have words := Nat.div_le_div_right (c := 32) le
    unfold selectWords
    omega
  have effect := (bt_effect returned live (sameAddress ▸ canonicalByte)).2.2.2
  change (step (bitsetAccess .bt) returned).flags.cf = _
  rw [effect, sameIndex, sameAddress, address]
  simp only [Mem.readSize, Size.bytes, Mem.readN]
  change ((0#64 <<< 8) ||| (((copyOut s.regs.rax (selectByte socket queue socketReady queueReady)
    (4 * selectWords socket queue) s.mem).read (s.regs.rax + BitVec.ofNat 64 (socket / 8))).setWidth 64)).getLsbD
      (socket % 8) = socketReady
  rw [copy_byte _ _ _ _ _ within size]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero, show socket % 8 < 64 by omega]
  simp
  exact select_socket_bit socket queue socketReady queueReady distinct

end Discv5.ShellReceive.MacOS.X86_64
