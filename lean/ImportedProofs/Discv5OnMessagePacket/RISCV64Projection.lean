import ImportedProofs.Discv5OnMessagePacket.RISCV64Scans
import ImportedProofs.Discv5OnMessagePacket.RISCV64Children

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D
open Crypto.RISCV64 (CPU)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open PacketEncode.RISCV64 (ramView)
open SendMessage (Layout)

variable {s : Machine} {layout : TranslatedMemory} {cpu : CPU}
  {l : Layout} {base slot : Word} {port : Port} {p : Placement}

/-- A logical CPU view uses actual Linux RAM for packet inputs. The
    permission fields are separate and remain deployment-specific. -/
structure Projection (p : Placement) (l : Layout) (layout : TranslatedMemory)
    (s : Machine) (cpu : CPU) : Prop where
  native : VirtualState layout s cpu
  map : ∀ q, p.physical q = layout.backing q
  input : Intact l (ramView p s) cpu.mem

theorem Projection.regs (proj : Projection p l layout s cpu) (start : AtChild base l slot port s) :
    cpu.pc = childPC base (targetChild port) ∧ cpu.reg 2 = callSP l ∧
      cpu.reg 1 = sitePC base (resumeSite port) := by
  have sp : (s.regs.get? .x2).map id = some (cpu.reg 2) := proj.native.regs.gprs 2
  have ret : (s.regs.get? .x1).map id = some (cpu.reg 1) := proj.native.regs.gprs 1
  rw [start.sp] at sp
  rw [start.link] at ret
  exact ⟨Option.some.inj (proj.native.regs.pc.symm.trans start.pc),
    Option.some.inj sp.symm,Option.some.inj ret.symm⟩

end Discv5.OnMessagePacket.RISCV64
