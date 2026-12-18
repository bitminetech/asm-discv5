import ImportedProofs.Discv5HandleMessage.ARM64FramePath

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 360000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode.ARM64 (fixedRegs)
variable {code : Address → Prop} {d : SendMessage.Input} {t u : State}
  {pl : Rlp.Baseline.Placement} {base : Address}

theorem parser_framed (v : l.Valid d)
    (free : ∀ q, code q → ¬l.scratch.Contains q)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (ptr : s.readReg64 (.gpr 21) = (encodedArea l).base)
    (cover : ∀ q, code q → ¬pl.stack.Contains q)
    (kept : let call := decodeCall base pl (enterState base l s)
            ∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
              t.mem.read8 q = call.mem.read8 q)
    (same : u.mem = t.mem)
    (keep : Retained l s.mem u.mem) (regs : Carried s u) :
    Framed l code s u := by
  let call := decodeCall base pl (enterState base l s)
  have prior : Shield code s.mem call.mem := by
    exact enter_shield (base := base) v free work ptr
  have moved : Shield code call.mem t.mem :=
    Shield.items v free (fun q hit => kept q (cover q hit))
  refine ⟨keep,?_,regs.sp,regs.fixed⟩
  rw [same]
  exact prior.trans moved

theorem invoke_shield (base : Address) (v : BitVec 8) (h : Handler)
    :
    let call := invokeState base h (routeState base v s (some h))
    Shield code s.mem call.mem := by
  cases h <;> exact ⟨fun _ _ => rfl⟩

theorem unsupported_frame (base : Address) (v : BitVec 8) (s : State) :
    let z := routeState base v s none
    z.sp = s.sp ∧ fixedRegs z = fixedRegs s := by
  exact ⟨rfl,rfl⟩

end Discv5.HandleMessage.ARM64
