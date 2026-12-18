import Proofs.Discv5HandleMessageRISCV64Saved
import ImportedProofs.Discv5HandleMessage.RISCV64ParserFrame

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 450000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode.RISCV64 (fixedRegs)
open PacketEncode (SameBytes)
open Discv5.Bucket.RISCV64 (pushState slotAddress snapshot)
variable {initial : Machine}
variable {code : Address → Prop} {t : Machine}

structure ExitPlatform (p : Placement) (initial start : Machine) (base : Address) : Prop where
  ready : ∀ t, Bucket.RISCV64.Stable p start t → t.mem = start.mem → Ready p t base (link initial)
  user : start.regs.get? .cur_privilege = some .User
  readAddress : ∀ t, Bucket.RISCV64.Stable p start t → ∀ addr, (stack initial).Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  dataProfile : ∀ t, Bucket.RISCV64.Stable p start t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  stackReadRam : ∀ t, Bucket.RISCV64.Stable p start t → ∀ a, Span (stack initial) a 8 → a.toNat % 8 = 0 →
    ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  linkReg : initial.regs.get? .x1 = some (link initial)
  linkAligned : (link initial).toNat % 2 = 0

theorem restore_frame (entry : SaveEntry p initial base)
    (distinct : DistinctSlots p initial)
    (same : SameBytes (ramView p (pushState p initial base 13)) (ramView p s) ⟨(stack initial).base,112⟩)
    (platform : ExitPlatform p initial s base) : RestoreEntry p initial s base := by
  refine ⟨platform.ready,platform.user,platform.readAddress,platform.dataProfile,platform.stackReadRam,
    ?_,platform.linkReg,platform.linkAligned⟩
  intro j hj
  have keep := same.word (8*j) (by change 8*j+8 ≤ 112; omega)
  rw [view_word,view_word] at keep
  exact keep.trans (saved_after (t := pushState p initial base 13) entry distinct (fun _ _ => rfl) j hj)


theorem leave (entry : SaveEntry p initial base)
    (cursor : t.regs.get? .PC = some (sitePC base 95))
    (sp : t.regs.get? .x2 = some (stack initial).base) (fixed : fixedRegs t = fixedRegs initial)
    (held : Shield code (ramView p (pushState p initial base 13)) (ramView p t))
    (cover : ∀ q, (stack initial).Contains q → code q)
    (distinct : DistinctSlots p initial)
    (platform : ExitPlatform p initial t base) :
    ∃ v, BodyReplay base (link initial) t (exitTrace initial base) v ∧
      v.mem = t.mem ∧ OnPing.RISCV64.Returned initial v := by
  have saved : SameBytes (ramView p (pushState p initial base 13)) (ramView p t) ⟨(stack initial).base,112⟩ :=
    ⟨stack_valid entry,fun q hit => held.byte q (cover q hit)⟩
  have restore := restore_frame entry distinct saved platform
  obtain ⟨v,path,frame,mem,pc',_,sp',regs⟩ := finish entry restore cursor sp
  have platform' : fixedRegs v = fixedRegs t :=
    Prod.ext (frame.stable.1.registers .x3 rfl) (frame.stable.1.registers .x4 rfl)
  exact ⟨v,path,mem,pc',sp',regs,platform'.trans fixed⟩

end Discv5.HandleMessage.RISCV64
