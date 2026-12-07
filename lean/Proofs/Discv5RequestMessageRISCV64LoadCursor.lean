import Proofs.Discv5RequestMessageRISCV64Data
import Proofs.Discv5RequestMessageRISCV64Scalar
import Proofs.Discv5IPLANRISCV64RAM

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

theorem Cursor.loadAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 71}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (dst src : Gpr) (origin : Address)
    (imm : BitVec 12) (unsigned : Bool) (width : Nat) (size : width = 1 ∨ width = 2 ∨ width = 8)
    (known : src.read (prepared base i s) = some origin)
    (opcode : (siteAt i).scalar = .LOAD (imm, .Regidx src.number, .Regidx dst.number, unsigned, width))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (span : ∃ r ∈ inputs p initial ++ [Discv5.RequestMessage.RISCV64.stack initial, nested initial, temporary initial],
      Span r (origin + imm.signExtend 64) width)
    (aligned : (origin + imm.signExtend 64).toNat % width = 0)
    (obs : observed s (sitePC base i) (siteAt i) = event base i (origin + imm.signExtend 64)) :
    let t := writeAdvance base i s dst
      (extend_value unsigned (mappedBytes (view p s) (origin + imm.signExtend 64) width)) (sitePC base j)
    CallerReplay base (link initial) s [event base i (origin + imm.signExtend 64)] t ∧
      Cursor p initial base j t := by
  let u := prepared base i s
  have uFrame : Frame p initial u := c.frame.put .nextPC _ (by decide)
  obtain ⟨region, member, fits⟩ := span
  have positive : 0 < width := by rcases size with rfl | rfl | rfl <;> decide
  have allowed : inRegion (inputs p initial ++ [Discv5.RequestMessage.RISCV64.stack initial, nested initial, temporary initial])
      (origin + imm.signExtend 64) :=
    ⟨region, member, by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using fits 0 positive⟩
  have ram := data_from_grant entry uFrame size aligned ⟨region, member, fits⟩
  have loaded := run_data entry uFrame (.Regidx src.number) origin _ (src.run_read u origin known)
    width allowed ram
  refine c.writeAt entry dst _ _ ?_ next obs
  rw [opcode]
  exact execute_load (.Regidx src.number) (.Regidx dst.number) imm unsigned width size _ loaded
    (dst.run_write _ _)

end Discv5.RequestMessage.RISCV64
