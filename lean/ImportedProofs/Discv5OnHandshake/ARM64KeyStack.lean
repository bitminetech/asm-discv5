import ImportedProofs.Discv5OnHandshake.ARM64KeyReturn

namespace Discv5.DeriveKeys.ARM64
open Arm64 (State)
open OnMessagePacket (Retained retained_outside callSP childArea)

theorem held_outside {l : SendMessage.Layout} {d : SendMessage.Input}
    {s : State} {p : Address} (v : l.Valid d)
    (ptr : s.sp = callSP l) (h : Retained l p) : ¬(stack s).Contains p := by
  have before := retained_outside (depth := 2160) v (by decide) ptr h
  have eq : frameSP s - 1312#64 = s.sp - 2160#64 := by
    change s.sp - 848#64 - 1312#64 = _
    rw [BitVec.sub_sub]; rfl
  rw [stack,eq]
  exact before

end Discv5.DeriveKeys.ARM64
