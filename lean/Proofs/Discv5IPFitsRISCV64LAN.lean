import Proofs.Discv5IPFitsRISCV64Execute
import Proofs.Discv5IPLANRISCV64Contract
import Models.Discv5IPFitsRISCV64FullReplay

namespace Discv5.IPFits.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem Frame.lanFrame {p : Placement} {s u v : Machine}
    (frame : Frame p s u) (kept : Discv5.IPLAN.RISCV64.Kept u v) (memory : v.mem = u.mem) : Frame p s v := by
  have inherited : Kept u v := by
    refine ⟨?_, kept.tags, kept.output, kept.counter, kept.choice⟩
    intro r protectedRegister
    apply kept.registers
    cases r <;> simp_all [Discv5.IPLAN.RISCV64.writable, volatile]
  exact ⟨⟨frame.stable.1.trans inherited, frame.stable.2.trans (.same memory)⟩,
    fun addr outside => by rw [memory]; exact frame.outside addr outside⟩

theorem Frame.prefixFrame {p : Placement} {s u v : Machine}
    (frame : Frame p s u) (kept : Discv5.Model.PrefixEqual.RISCV64.Preserves u v) : Frame p s v := by
  have inherited : Kept u v := by
    refine ⟨?_, kept.tags, kept.output, kept.counter, kept.choice⟩
    intro r protectedRegister
    apply kept.registers
    cases r <;> simp_all [Discv5.Model.PrefixEqual.RISCV64.writable, volatile]
  exact ⟨⟨frame.stable.1.trans inherited, frame.stable.2.trans (.same kept.memory)⟩,
    fun addr outside => by rw [kept.memory]; exact frame.outside addr outside⟩

end Discv5.IPFits.RISCV64
