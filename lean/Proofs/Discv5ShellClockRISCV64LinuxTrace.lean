import Proofs.Discv5ShellClockRISCV64LinuxProgress

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

def publicEvent (base stack out : Address) (i : Slot) : Observation :=
  .user (observedFrom base (frame stack).base out i)

theorem plainEvent (base stack out : Address) (s : Machine) (i : Slot)
    (plain : i = 0 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 29 ∨ i = 30) :
    .user (observed base i s) = publicEvent base stack out i := by
  rcases plain with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Discv5.ShellClock.RISCV64.Linux
