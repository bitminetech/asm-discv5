import Models.Discv5CopyRISCV64Replay

namespace Discv5.Copy.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (patchRAM)

theorem outputMemory_present (layout : Placement) (s : Machine) (p : Address)
    (bytes : List (BitVec 8)) (a : Address) (mapped : s.mem[a.toNat]?.isSome) :
    (outputMemory layout s p bytes).mem[a.toNat]?.isSome := by
  induction bytes generalizing s p with
  | nil => exact mapped
  | cons b rest ih =>
    exact ih (patchRAM s (layout.physical p) b) (p + 1#64)
      ((RAMFrame.insert (s := s) (ordinary := fun _ => True)
        (a := layout.physical p) trivial b).present a mapped)

end Discv5.Copy.RISCV64
