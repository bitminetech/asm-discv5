import Models.Discv5ShellNowX86_64LinuxImage

namespace Discv5.ShellNow.X86_64.Linux

open X86

theorem image_decode : ∀ i : Slot, decode (bytesAt i) = some (instruction i) := by decide +kernel

theorem image_covered :
    (instructions.map Native.length).scanl Nat.add 0 = offsets ++ [image.length] := by decide +kernel

theorem slot_width : ∀ i : Slot, (instruction i).length = width i := by decide +kernel

theorem trap_only : ∀ i : Slot, instruction i = .clockTrap ↔ i = trapSlot := by decide +kernel

theorem byte_within : ∀ i : Slot, offset i + width i ≤ image.length := by decide +kernel

theorem offsets_unique : ∀ i j : Slot, offset i = offset j → i = j := by decide +kernel

theorem slot_pc_unique {base : Val} {i j : Slot} (h : pcAt base i = pcAt base j) : i = j := by
  apply offsets_unique
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp h)
  have a := byte_within i
  have b := byte_within j
  change offset i + width i ≤ 61 at a
  change offset j + width j ≤ 61 at b
  simpa [Nat.mod_eq_of_lt (show offset i < 2^64 by omega),
    Nat.mod_eq_of_lt (show offset j < 2^64 by omega)] using same

end Discv5.ShellNow.X86_64.Linux
