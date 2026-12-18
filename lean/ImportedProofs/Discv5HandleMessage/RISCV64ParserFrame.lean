import ImportedProofs.Discv5HandleMessage.RISCV64FramePath

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 360000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode.RISCV64 (fixedRegs)
variable {code : Address → Prop} {d : SendMessage.Input} {t u : Machine}
  {pl : Rlp.Baseline.Placement}

private theorem call_view (p : Placement) (base : Address) (pl : Rlp.Baseline.Placement)
    (s : Machine) : ramView p (decodeCall base pl s) = ramView p s := rfl

theorem parser_framed (v : l.Valid d)
    (free : ∀ q, code q → ¬l.scratch.Contains q)
    (unique : Reply.RISCV64.Unique p l code)
    (linear : OnPong.RISCV64.Contiguous p (OnPong.itemsArea l).base)
    {visible : Address → Prop} (cover : ∀ q, code q → visible q)
    (kept : let call := decodeCall base pl (enterState p base l s)
            ∀ q, visible q → ¬(OnPong.itemsArea l).Contains q →
              (ramView p t).read8 q = (ramView p call).read8 q)
    (same : u.mem = t.mem)
    (keep : Retained l (ramView p s) (ramView p u)) (regs : Carried s u) :
    Framed p l code s u := by
  let call := decodeCall base pl (enterState p base l s)
  have prior : Shield code (ramView p s) (ramView p call) := by
    unfold call
    rw [call_view]
    exact enter_shield (base := base) (s := s) v free unique linear
  have moved : Shield code (ramView p call) (ramView p t) :=
    Shield.items v free (fun q hit => kept q (cover q hit))
  refine ⟨keep,?_,regs.sp,regs.fixed⟩
  have eq : ramView p u = ramView p t := by simp only [ramView,view,same]
  rw [eq]
  exact prior.trans moved

theorem invoke_shield (base : Address) (work : Address) (v : BitVec 8) (h : Handler)
    :
    let call := invokeState base h (routeState base work v s (some h))
    Shield code (ramView p s) (ramView p call) := by
  cases h <;> exact ⟨fun _ _ => rfl⟩

theorem unsupported_frame (base : Address) (work : Address) (v : BitVec 8) (s : Machine) :
    let z := routeState base work v s none
    z.regs.get? .x2 = s.regs.get? .x2 ∧ fixedRegs z = fixedRegs s := by
  refine ⟨?_,Prod.ext ?_ ?_⟩ <;>
    simp (disch := decide) only [fixedRegs,routeState,skipPingState,skipPongState,
      skipFindNodeState,skipNodesState,skipTalkReqState,handlerArgsState,branchState,read_put_other,advance_other]

end Discv5.HandleMessage.RISCV64
