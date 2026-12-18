import ImportedProofs.Discv5OnHandshake.RISCV64KeyEntry

namespace Discv5.DeriveKeys.RISCV64
open Crypto.RISCV64 (CPU)
open OnMessagePacket (Retained retained_outside callSP childArea)

theorem held_outside {l : SendMessage.Layout} {d : SendMessage.Input}
    {s : CPU} {p : Address} (v : l.Valid d)
    (ptr : s.reg 2 = callSP l) (h : Retained l p) : ¬(stack s).Contains p := by
  have before := retained_outside (depth := 2256) v (by decide) ptr h
  have eq : frameSP s - 1392#64 = s.reg 2 - 2256#64 := by
    change s.reg 2 - 864#64 - 1392#64 = _
    rw [BitVec.sub_sub]; rfl
  rw [stack,eq]
  exact before

end Discv5.DeriveKeys.RISCV64
