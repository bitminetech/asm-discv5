import Models.Discv5IPLANRISCV64Flow
import Proofs.Discv5IPLAN

namespace Discv5.IPLAN.RISCV64
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def attach (i : Slot) (read : Option (Address × Nat)) : Result → Result :=
  fun tail => ⟨tail.registers, ⟨i, read⟩ :: tail.events⟩

/- The local equations keep symbolic evaluation at concrete instruction
sites. Their proofs reduce the linked per-site scalar and edge tables. -/
private theorem at0 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 0 rf = (eval m fuel 1 (setReg rf .a1 (mappedBytes m (rf .a0 + 8#64) 8))).map (attach 0 (some ((rf .a0 + 8#64), 8))) := rfl

private theorem at1 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 1 rf = (eval m fuel 2 (setReg rf .a2 (rf .a0 + 16#64))).map (attach 1 none) := rfl

private theorem at2 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 2 rf = (eval m fuel 3 (setReg rf .t0 (rf .zero + 4#64))).map (attach 2 none) := rfl

private theorem at3 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 3 rf = (eval m fuel (if (rf .a1 == rf .t0) then 28 else 4) rf).map (attach 3 none) := by
  change (eval m fuel (if (rf .a1 == rf .t0) == true then 28 else 4) rf).map (attach 3 none) = _
  cases h : (rf .a1 == rf .t0) <;> simp

private theorem at4 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 4 rf = (eval m fuel 5 (setReg rf .a3 (mappedBytes m (rf .a2) 8))).map (attach 4 (some ((rf .a2), 8))) := by
  change (eval m fuel 5 (setReg rf .a3 (mappedBytes m (rf .a2 + 0#64) 8))).map (attach 4 (some ((rf .a2 + 0#64), 8))) = _
  rw [BitVec.add_zero]

private theorem at5 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 5 rf = (eval m fuel 6 (setReg rf .a4 (mappedBytes m (rf .a2 + 8#64) 8))).map (attach 5 (some ((rf .a2 + 8#64), 8))) := rfl

private theorem at6 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 6 rf = (eval m fuel (if !(rf .a3 == rf .zero) then 17 else 7) rf).map (attach 6 none) := by
  change (eval m fuel (if (rf .a3 == rf .zero) == false then 17 else 7) rf).map (attach 6 none) = _
  cases h : (rf .a3 == rf .zero) <;> simp

private theorem at7 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 7 rf = (eval m fuel 8 (setReg rf .a5 (rf .zero + 1#64))).map (attach 7 none) := rfl

private theorem at8 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 8 rf = (eval m fuel 9 (setReg rf .a5 (rf .a5 <<< (56 : Nat)))).map (attach 8 none) := rfl

private theorem at9 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 9 rf = (eval m fuel (if (rf .a4 == rf .a5) then 51 else 10) rf).map (attach 9 none) := by
  change (eval m fuel (if (rf .a4 == rf .a5) == true then 51 else 10) rf).map (attach 9 none) = _
  cases h : (rf .a4 == rf .a5) <;> simp

private theorem at10 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 10 rf = (eval m fuel 11 (setReg rf .a5 (rf .a4 <<< (32 : Nat)))).map (attach 10 none) := rfl

private theorem at11 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 11 rf = (eval m fuel 12 (setReg rf .a5 (rf .a5 >>> (32 : Nat)))).map (attach 11 none) := rfl

private theorem at12 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 12 rf = (eval m fuel 13 (setReg rf .a6 268431360#64)).map (attach 12 none) := rfl

private theorem at13 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 13 rf = (eval m fuel 14 (setReg rf .a6 (rf .a6 <<< (4 : Nat)))).map (attach 13 none) := rfl

private theorem at14 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 14 rf = (eval m fuel (if !(rf .a5 == rf .a6) then 49 else 15) rf).map (attach 14 none) := by
  change (eval m fuel (if (rf .a5 == rf .a6) == false then 49 else 15) rf).map (attach 14 none) = _
  cases h : (rf .a5 == rf .a6) <;> simp

private theorem at15 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 15 rf = (eval m fuel 16 (setReg rf .a2 (rf .a2 + 12#64))).map (attach 15 none) := rfl

private theorem at16 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 16 rf = (eval m fuel 28 rf).map (attach 16 none) := rfl

private theorem at17 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 17 rf = (eval m fuel 18 (setReg rf .a5 ((m.byteAt (rf .a2)).zeroExtend 64))).map (attach 17 (some ((rf .a2), 1))) := by
  change (eval m fuel 18 (setReg rf .a5 ((m.byteAt (rf .a2 + 0#64)).zeroExtend 64))).map (attach 17 (some ((rf .a2 + 0#64), 1))) = _
  rw [BitVec.add_zero]

private theorem at18 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 18 rf = (eval m fuel 19 (setReg rf .a6 (rf .a5 &&& 254#64))).map (attach 18 none) := rfl

private theorem at19 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 19 rf = (eval m fuel 20 (setReg rf .t0 (rf .zero + 252#64))).map (attach 19 none) := rfl

private theorem at20 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 20 rf = (eval m fuel (if (rf .a6 == rf .t0) then 51 else 21) rf).map (attach 20 none) := by
  change (eval m fuel (if (rf .a6 == rf .t0) == true then 51 else 21) rf).map (attach 20 none) = _
  cases h : (rf .a6 == rf .t0) <;> simp

private theorem at21 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 21 rf = (eval m fuel 22 (setReg rf .t0 (rf .zero + 254#64))).map (attach 21 none) := rfl

private theorem at22 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 22 rf = (eval m fuel (if !(rf .a5 == rf .t0) then 49 else 23) rf).map (attach 22 none) := by
  change (eval m fuel (if (rf .a5 == rf .t0) == false then 49 else 23) rf).map (attach 22 none) = _
  cases h : (rf .a5 == rf .t0) <;> simp

private theorem at23 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 23 rf = (eval m fuel 24 (setReg rf .a6 ((m.byteAt (rf .a2 + 1#64)).zeroExtend 64))).map (attach 23 (some ((rf .a2 + 1#64), 1))) := rfl

private theorem at24 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 24 rf = (eval m fuel 25 (setReg rf .a6 (rf .a6 &&& 192#64))).map (attach 24 none) := rfl

private theorem at25 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 25 rf = (eval m fuel 26 (setReg rf .t0 (rf .zero + 128#64))).map (attach 25 none) := rfl

private theorem at26 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 26 rf = (eval m fuel (if (rf .a6 == rf .t0) then 51 else 27) rf).map (attach 26 none) := by
  change (eval m fuel (if (rf .a6 == rf .t0) == true then 51 else 27) rf).map (attach 26 none) = _
  cases h : (rf .a6 == rf .t0) <;> simp

private theorem at27 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 27 rf = (eval m fuel 49 rf).map (attach 27 none) := rfl

private theorem at28 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 28 rf = (eval m fuel 29 (setReg rf .a5 ((m.byteAt (rf .a2)).zeroExtend 64))).map (attach 28 (some ((rf .a2), 1))) := by
  change (eval m fuel 29 (setReg rf .a5 ((m.byteAt (rf .a2 + 0#64)).zeroExtend 64))).map (attach 28 (some ((rf .a2 + 0#64), 1))) = _
  rw [BitVec.add_zero]

private theorem at29 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 29 rf = (eval m fuel 30 (setReg rf .a6 ((m.byteAt (rf .a2 + 1#64)).zeroExtend 64))).map (attach 29 (some ((rf .a2 + 1#64), 1))) := rfl

private theorem at30 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 30 rf = (eval m fuel 31 (setReg rf .t0 (rf .zero + 127#64))).map (attach 30 none) := rfl

private theorem at31 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 31 rf = (eval m fuel (if (rf .a5 == rf .t0) then 51 else 32) rf).map (attach 31 none) := by
  change (eval m fuel (if (rf .a5 == rf .t0) == true then 51 else 32) rf).map (attach 31 none) = _
  cases h : (rf .a5 == rf .t0) <;> simp

private theorem at32 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 32 rf = (eval m fuel 33 (setReg rf .t0 (rf .zero + 10#64))).map (attach 32 none) := rfl

private theorem at33 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 33 rf = (eval m fuel (if (rf .a5 == rf .t0) then 51 else 34) rf).map (attach 33 none) := by
  change (eval m fuel (if (rf .a5 == rf .t0) == true then 51 else 34) rf).map (attach 33 none) = _
  cases h : (rf .a5 == rf .t0) <;> simp

private theorem at34 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 34 rf = (eval m fuel 35 (setReg rf .t0 (rf .zero + 172#64))).map (attach 34 none) := rfl

private theorem at35 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 35 rf = (eval m fuel (if !(rf .a5 == rf .t0) then 40 else 36) rf).map (attach 35 none) := by
  change (eval m fuel (if (rf .a5 == rf .t0) == false then 40 else 36) rf).map (attach 35 none) = _
  cases h : (rf .a5 == rf .t0) <;> simp

private theorem at36 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 36 rf = (eval m fuel 37 (setReg rf .t0 (rf .a6 &&& 240#64))).map (attach 36 none) := rfl

private theorem at37 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 37 rf = (eval m fuel 38 (setReg rf .a3 (rf .zero + 16#64))).map (attach 37 none) := rfl

private theorem at38 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 38 rf = (eval m fuel (if (rf .t0 == rf .a3) then 51 else 39) rf).map (attach 38 none) := by
  change (eval m fuel (if (rf .t0 == rf .a3) == true then 51 else 39) rf).map (attach 38 none) = _
  cases h : (rf .t0 == rf .a3) <;> simp

private theorem at39 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 39 rf = (eval m fuel 49 rf).map (attach 39 none) := rfl

private theorem at40 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 40 rf = (eval m fuel 41 (setReg rf .t0 (rf .zero + 192#64))).map (attach 40 none) := rfl

private theorem at41 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 41 rf = (eval m fuel (if !(rf .a5 == rf .t0) then 45 else 42) rf).map (attach 41 none) := by
  change (eval m fuel (if (rf .a5 == rf .t0) == false then 45 else 42) rf).map (attach 41 none) = _
  cases h : (rf .a5 == rf .t0) <;> simp

private theorem at42 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 42 rf = (eval m fuel 43 (setReg rf .t0 (rf .zero + 168#64))).map (attach 42 none) := rfl

private theorem at43 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 43 rf = (eval m fuel (if (rf .a6 == rf .t0) then 51 else 44) rf).map (attach 43 none) := by
  change (eval m fuel (if (rf .a6 == rf .t0) == true then 51 else 44) rf).map (attach 43 none) = _
  cases h : (rf .a6 == rf .t0) <;> simp

private theorem at44 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 44 rf = (eval m fuel 49 rf).map (attach 44 none) := rfl

private theorem at45 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 45 rf = (eval m fuel 46 (setReg rf .t0 (rf .zero + 169#64))).map (attach 45 none) := rfl

private theorem at46 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 46 rf = (eval m fuel (if !(rf .a5 == rf .t0) then 49 else 47) rf).map (attach 46 none) := by
  change (eval m fuel (if (rf .a5 == rf .t0) == false then 49 else 47) rf).map (attach 46 none) = _
  cases h : (rf .a5 == rf .t0) <;> simp

private theorem at47 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 47 rf = (eval m fuel 48 (setReg rf .t0 (rf .zero + 254#64))).map (attach 47 none) := rfl

private theorem at48 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 48 rf = (eval m fuel (if (rf .a6 == rf .t0) then 51 else 49) rf).map (attach 48 none) := by
  change (eval m fuel (if (rf .a6 == rf .t0) == true then 51 else 49) rf).map (attach 48 none) = _
  cases h : (rf .a6 == rf .t0) <;> simp

private theorem at49 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 49 rf = (eval m fuel 50 (setReg rf .a0 (rf .zero + 0#64))).map (attach 49 none) := rfl

private theorem at50 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 50 rf = some ⟨rf, [⟨50, none⟩]⟩ := rfl

private theorem at51 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 51 rf = (eval m fuel 52 (setReg rf .a0 (rf .zero + 1#64))).map (attach 51 none) := rfl

private theorem at52 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 52 rf = some ⟨rf, [⟨52, none⟩]⟩ := rfl

attribute [local simp] at0 at1 at2 at3 at4 at5 at6 at7 at8 at9 at10 at11 at12 at13 at14 at15 at16 at17 at18 at19 at20 at21 at22 at23 at24 at25 at26 at27 at28 at29 at30 at31 at32 at33 at34 at35 at36 at37 at38 at39 at40 at41 at42 at43 at44 at45 at46 at47 at48 at49 at50 at51 at52

private theorem octet_word_eq (x a : BitVec 8) :
    (x.zeroExtend 64 = a.zeroExtend 64) ↔ x = a := by
  constructor
  · intro eq
    simpa [BitVec.zeroExtend] using congrArg (fun v : BitVec 64 => v.setWidth 8) eq
  · exact congrArg _

private theorem octet_mask (x a : BitVec 8) :
    x.zeroExtend 64 &&& a.zeroExtend 64 = (x &&& a).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have bound (v : BitVec 8) : v.toNat < 2^64 := by have := v.isLt; omega
  have both := bound (x &&& a)
  simp only [BitVec.toNat_and] at both
  simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (bound _),
    Nat.mod_eq_of_lt both]

private theorem beq_octet (x a : BitVec 8) :
    (x.zeroExtend 64 == a.zeroExtend 64) = (x == a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, octet_word_eq]

private theorem trace_v4 (m : LinuxMapping) (rf : Registers) (fuel : Nat)
    (zero : rf .zero = 0#64) :
    (eval m (fuel + 16) 28 rf).map summary =
      some ((if ipv4Branches (m.byteAt (rf .a2)) (m.byteAt (rf .a2 + 1#64)) then 1#64 else 0#64),
        [⟨28, some (rf .a2, 1)⟩, ⟨29, some (rf .a2 + 1#64, 1)⟩] ++
          quiet (slots127 (m.byteAt (rf .a2)) (m.byteAt (rf .a2 + 1#64)))) := by
  let a := m.byteAt (rf .a2)
  let b := m.byteAt (rf .a2 + 1#64)
  change _ = some ((if ipv4Branches a b then 1#64 else 0#64), _)
  have eax (x : BitVec 8) (v : BitVec 64) (a : BitVec 8) (known : v = a.zeroExtend 64) :
      (x.zeroExtend 64 == v) = (x == a) := by rw [known, beq_octet]
  have a127 : (a.zeroExtend 64 == 127#64) = (a == 127#8) := eax _ _ _ rfl
  have a10 : (a.zeroExtend 64 == 10#64) = (a == 10#8) := eax _ _ _ rfl
  have a172 : (a.zeroExtend 64 == 172#64) = (a == 172#8) := eax _ _ _ rfl
  have a192 : (a.zeroExtend 64 == 192#64) = (a == 192#8) := eax _ _ _ rfl
  have a169 : (a.zeroExtend 64 == 169#64) = (a == 169#8) := eax _ _ _ rfl
  have b168 : (b.zeroExtend 64 == 168#64) = (b == 168#8) := eax _ _ _ rfl
  have b254 : (b.zeroExtend 64 == 254#64) = (b == 254#8) := eax _ _ _ rfl
  have b172 : ((b.zeroExtend 64 &&& 240#64) == 16#64) = (b &&& 240#8 == 16#8) := by
    rw [show 240#64 = (240#8).zeroExtend 64 from rfl, octet_mask]
    exact eax _ _ _ rfl
  by_cases h127 : a = 127#8
  · simp [zero, setReg, a, b, h127, ipv4Branches, slots127, quiet, attach, summary]
  by_cases h10 : a = 10#8
  · simp [zero, setReg, a, b, h127, h10, ipv4Branches, slots127, slots10, quiet, attach, summary]
  by_cases h172 : a = 172#8
  · by_cases mask : b &&& 240#8 = 16#8 <;>
      simp [zero, setReg, a, b, h127, h10, h172, mask, ipv4Branches, slots127, slots10,
        slots172, quiet, attach, summary, a127, a10, a172, b172]
  by_cases h192 : a = 192#8
  · by_cases second : b = 168#8 <;>
      simp [zero, setReg, a, b, h127, h10, h172, h192, second, ipv4Branches, slots127,
        slots10, slots172, slots192, quiet, attach, summary, a127, a10, a172, a192, b168]
  by_cases h169 : a = 169#8
  · by_cases second : b = 254#8 <;>
      simp [zero, setReg, a, b, h127, h10, h172, h192, h169, second, ipv4Branches,
        slots127, slots10, slots172, slots192, slots169, resultSlots, quiet, attach, summary,
        a127, a10, a172, a192, a169, b254]
  · simp [zero, setReg, a, b, h127, h10, h172, h192, h169, ipv4Branches, slots127, slots10,
      slots172, slots192, slots169, quiet, attach, summary, a127, a10, a172, a192, a169]

private theorem summary_attach (o : Option Result) (i : Slot) (touch : Option (Address × Nat)) :
    (o.map (attach i touch)).map summary =
      (o.map summary).map (fun report => (report.1, ⟨i, touch⟩ :: report.2)) := by cases o <;> rfl

private theorem mapped_word_bit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem mapped_octet (m : LinuxMapping) (p : Address) (byte : Nat) (within : byte < 8) :
    (mappedBytes m p 8).extractLsb' (8 * byte) 8 = m.byteAt (p + BitVec.ofNat 64 byte) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', mapped_word_bit m p 8 byte i within hi]
  simp [hi]

private theorem lower_word (x : Address) :
    (x <<< (32 : Nat)) >>> (32 : Nat) = (x.extractLsb' 0 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', Nat.zero_add, Nat.add_sub_cancel, Nat.not_lt_of_ge (Nat.le_add_left _ _),
    Bool.not_false, Bool.and_true]
  by_cases inside : i < 32
  · have bound : 32 + i < 64 := by omega
    have bound' : i + 32 < 64 := by omega
    simp [inside, hi, bound, bound', Nat.add_comm]
  · have bound : ¬32 + i < 64 := by omega
    have bound' : ¬i + 32 < 64 := by omega
    simp [inside, hi, bound, bound']

private theorem trace_v6_nonzero (m : LinuxMapping) (rf : Registers) (fuel : Nat)
    (zero : rf .zero = 0#64) :
    let a := m.byteAt (rf .a2)
    let b := m.byteAt (rf .a2 + 1#64)
    (eval m (fuel + 14) 17 rf).map summary =
      some ((if (if a &&& 0xfe#8 = 0xfc#8 then true else
        if a = 254#8 then b &&& 0xc0#8 == 0x80#8 else false) then 1#64 else 0#64),
        v6NonzeroEvents (rf .a2) a b) := by
  let a := m.byteAt (rf .a2)
  let b := m.byteAt (rf .a2 + 1#64)
  have maskA : a.zeroExtend 64 &&& 0xfe#64 = (a &&& 0xfe#8).zeroExtend 64 :=
    octet_mask a 0xfe#8
  have maskB : b.zeroExtend 64 &&& 0xc0#64 = (b &&& 0xc0#8).zeroExtend 64 :=
    octet_mask b 0xc0#8
  have testA : ((a &&& 0xfe#8).zeroExtend 64 == 0xfc#64) = (a &&& 0xfe#8 == 0xfc#8) :=
    beq_octet _ 0xfc#8
  have testB : ((b &&& 0xc0#8).zeroExtend 64 == 0x80#64) = (b &&& 0xc0#8 == 0x80#8) :=
    beq_octet _ 0x80#8
  have testFe : (a.zeroExtend 64 == 254#64) = (a == 254#8) := beq_octet a 254#8
  have liftA : (a.zeroExtend 64 &&& 0xfe#64 == 0xfc#64) = (a &&& 0xfe#8 == 0xfc#8) := by
    rw [maskA, testA]
  have liftB : (b.zeroExtend 64 &&& 0xc0#64 == 0x80#64) = (b &&& 0xc0#8 == 0x80#8) := by
    rw [maskB, testB]
  by_cases ula : a &&& 0xfe#8 = 0xfc#8
  · simp [zero, setReg, a, b, ula, liftA, v6NonzeroEvents, quiet, attach, summary]
  · have reject : (a.zeroExtend 64 &&& 0xfe#64 == 0xfc#64) = false := by rw [liftA]; simp [ula]
    simp only [at17, at18, at19, at20, summary_attach]
    simp [-Option.map_eq_some_iff, -Option.map_map, zero, setReg, a, b, ula, liftA, reject,
      v6NonzeroEvents, quiet, -at21, -at22, -at23, -at24, -at25, -at26,
      -at27, -at49, -at50, -at51, -at52]
    by_cases fe : a = 254#8
    · have fe64 : a.zeroExtend 64 = 254#64 := congrArg (fun x : BitVec 8 => x.zeroExtend 64) fe
      by_cases link : b &&& 0xc0#8 = 0x80#8 <;>
        simp [zero, setReg, a, b, fe, fe64, link, liftB, quiet, attach, summary, summary_attach]
    · have fe64 : a.zeroExtend 64 ≠ 254#64 := fun h => fe ((octet_word_eq a 254#8).mp h)
      simp [zero, setReg, a, b, fe, fe64, quiet, attach, summary, summary_attach]

private theorem trace_v6_zero (m : LinuxMapping) (rf : Registers) (fuel : Nat)
    (zero : rf .zero = 0#64)
    (resident : rf .a4 = mappedBytes m (rf .a2 + 8#64) 8) :
    let a : AddressBytes := ⟨0#64, rf .a4⟩
    (eval m (fuel + 26) 7 rf).map summary =
      some ((if classifyBranches 6#64 a then 1#64 else 0#64), v6ZeroEvents (rf .a2) a) := by
  let hi := rf .a4
  let p := rf .a2
  have octet0 : hi.extractLsb' 32 8 = m.byteAt (p + 12#64) := by
    rw [show hi = mappedBytes m (p + 8#64) 8 from resident,
      mapped_octet m (p + 8#64) 4 (by decide), BitVec.add_assoc]
    rfl
  have octet1 : hi.extractLsb' 40 8 = m.byteAt (p + 12#64 + 1#64) := by
    rw [show hi = mappedBytes m (p + 8#64) 8 from resident,
      mapped_octet m (p + 8#64) 5 (by decide), BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have testMapped :
      (((hi <<< (32 : Nat)) >>> (32 : Nat)) == 0xffff0000#64) =
        (hi.extractLsb' 0 32 == 0xffff0000#32) := by
    rw [lower_word, show 0xffff0000#64 = (0xffff0000#32).zeroExtend 64 from rfl]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro eq
      simpa [BitVec.zeroExtend] using congrArg (fun x : BitVec 64 => x.setWidth 32) eq
    · exact congrArg _
  by_cases loopback : hi = 0x0100000000000000#64
  · simp [zero, setReg, hi, loopback, v6ZeroEvents, classifyBranches, quiet, attach, summary]
  · by_cases mapped : hi.extractLsb' 0 32 = 0xffff0000#32
    · have h0 : (hi == 0x0100000000000000#64) = false := by simp [loopback]
      have hm : (hi.extractLsb' 0 32 == 0xffff0000#32) = true := by simp [mapped]
      simp [-at28, -at29, -Option.map_eq_some_iff, -Option.map_map, zero, setReg, hi, loopback, mapped, testMapped, summary_attach]
      rw [trace_v4 _ _ _ (by simp [setReg, zero])]
      simp [v6ZeroEvents, classifyBranches, hi, loopback, mapped, quiet, attach, summary,
        AddressBytes.mappedFirst, AddressBytes.mappedSecond, octet0, octet1, setReg, p, v4Events]
    · simp [zero, setReg, hi, loopback, mapped, v6ZeroEvents, classifyBranches,
        quiet, attach, summary, testMapped]

private theorem aligned_tail_words (m : LinuxMapping) (p : Address) :
    (address m p).last = mappedBytes m (p + 16#64 + 8#64) 8 := by
  unfold address
  rw [BitVec.add_assoc]
  rfl

theorem trace_entry (m : LinuxMapping) (rf : Registers) (zero : rf .zero = 0#64)
    (familyValid : family m (rf .a0) = 4#64 ∨ family m (rf .a0) = 6#64) :
    (eval m 33 0 rf).map summary =
      some (reference (family m (rf .a0)) (address m (rf .a0)),
        expectedEvents (rf .a0) (family m (rf .a0)) (address m (rf .a0))) := by
  let p := rf .a0
  let f := family m p
  let bytes := address m p
  have first : bytes.firstByte = m.byteAt (p + 16#64) := by
    simpa only [BitVec.add_zero] using mapped_octet m (p + 16#64) 0 (by decide)
  have second : bytes.secondByte = m.byteAt (p + 16#64 + 1#64) :=
    mapped_octet m (p + 16#64) 1 (by decide)
  have lower : bytes.first = mappedBytes m (p + 16#64) 8 := rfl
  have upper : bytes.last = mappedBytes m (p + 16#64 + 8#64) 8 := aligned_tail_words m p
  have readFamily : mappedBytes m (p + 8#64) 8 = f := rfl
  change _ = some (reference f bytes, expectedEvents p f bytes)
  rw [← branches_reference]
  rcases familyValid with v4 | v6
  · have eq : f = 4#64 := v4
    simp [-at28, -at29, -Option.map_eq_some_iff, -Option.map_map, zero, setReg, p, f,
      readFamily, eq, summary_attach]
    rw [show (29 : Nat) = 13 + 16 from rfl, trace_v4 _ _ _ (by simp [setReg, zero])]
    simp [expectedEvents, v4Events, classifyBranches, eq, first, second, p, quiet, setReg]
  · have eq : f = 6#64 := v6
    have testFamily : (f == 4#64) = false := by simp [eq]
    by_cases zeroLo : bytes.first = 0#64
    · simp [-at7, -Option.map_eq_some_iff, -Option.map_map, zero, setReg, p,
        readFamily, eq, testFamily, ← lower, ← upper, zeroLo, summary_attach]
      rw [show (26 : Nat) = 0 + 26 from rfl]
      rw [trace_v6_zero _ _ _ (by simp [setReg, zero]) (by simp [setReg, upper, p])]
      have bytesEq : AddressBytes.mk 0#64 bytes.last = bytes :=
        (congrArg (fun first => AddressBytes.mk first bytes.last) zeroLo).symm
      simp [expectedEvents, v6Events, eq, zeroLo, bytesEq, setReg, p, v6ZeroEvents]
    · simp [-at17, -Option.map_eq_some_iff, -Option.map_map, zero, setReg, p,
        readFamily, eq, testFamily, ← lower, ← upper, zeroLo, summary_attach]
      rw [show (26 : Nat) = 12 + 14 from rfl, trace_v6_nonzero _ _ _ (by simp [setReg, zero])]
      simp [expectedEvents, v6Events, eq, zeroLo, first, second, setReg, p, classifyBranches]
end Discv5.IPLAN.RISCV64
