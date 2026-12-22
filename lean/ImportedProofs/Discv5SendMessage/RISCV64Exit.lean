import ImportedProofs.Discv5SendMessage.RISCV64Finish
import ImportedProofs.Discv5SendMessage.Vault
import Proofs.Discv5SendMessageRISCV64Status
import Proofs.Discv5SendMessageRISCV64Saved

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Stable stack stackPointer pushState slotAddress snapshot savedGpr Frame)
variable {l : Layout} {i : Input} {initial s : Machine} {p : Placement} {base : Address}

structure ExitPlatform (p : Placement) (initial start : Machine) (base : Address) : Prop where
  ready : ∀ t, Stable p start t → t.mem = start.mem → Ready p t base (link initial)
  user : start.regs.get? .cur_privilege = some .User
  readAddress : ∀ t, Stable p start t → ∀ addr, (stack initial).Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  dataProfile : ∀ t, Stable p start t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  stackReadRam : ∀ t, Stable p start t → ∀ a, Span (stack initial) a 8 → a.toNat % 8 = 0 →
    ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  linkReg : initial.regs.get? .x1 = some (link initial)
  linkAligned : (link initial).toNat % 2 = 0

theorem restore_frame (entry : SaveEntry p initial base)
    (arch : l.isa = .riscv64) (top : l.sp = stackPointer initial)
    (distinct : DistinctSlots p initial)
    (same : SameBytes (ramView p (pushState p initial base 13)) (ramView p s) l.savedArea)
    (platform : ExitPlatform p initial s base) : RestoreEntry p initial s base := by
  have area : l.savedArea = ⟨(stack initial).base,112⟩ := by
    unfold Layout.savedArea Layout.saveDepth Layout.linkBytes
    rw [arch,top]
    rfl
  rw [area] at same
  refine ⟨platform.ready,platform.user,platform.readAddress,platform.dataProfile,platform.stackReadRam,
    ?_,platform.linkReg,platform.linkAligned⟩
  intro j hj
  have keep := same.word (8*j) (by change 8*j+8 ≤ 112; omega)
  rw [view_word,view_word] at keep
  exact keep.trans (saved_after (t := pushState p initial base 13) entry distinct (fun _ _ => rfl) j hj)

def returnTrace (initial : Machine) (base : Address) := [mark base 97] ++ exitTrace initial base

theorem return_nonce (entry : SaveEntry p initial base)
    (arch : l.isa = .riscv64) (top : l.sp = stackPointer initial)
    (distinct : DistinctSlots p initial)
    (ready : Ready p s base (link initial)) (pc : s.regs.get? .PC = some (sitePC base 97))
    (sp : s.regs.get? .x2 = some (stack initial).base)
    (head : s.regs.get? .x20 = some l.header.base)
    (same : SameBytes (ramView p (pushState p initial base 13)) (ramView p s) l.savedArea)
    (platform : ExitPlatform p initial (returnPtr s base l.header.base) base)
    (result : Functional l i (ramView p initial) (ramView p s)) :
    ∃ t, t = Bucket.RISCV64.advance (Bucket.RISCV64.advanceData
      (restored initial (returnPtr s base l.header.base) base 13) (base+314#64) .x2
      (stackPointer initial)) (link initial) ∧
      BodyReplay base (link initial) s (returnTrace initial base) t ∧
      Frame p (returnPtr s base l.header.base) t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some l.nonce.base ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ j < 13, savedGpr t j = savedGpr initial j) ∧
      Functional l i (ramView p initial) (ramView p t) := by
  obtain ⟨step,_,next,value⟩ := nonce_pointer ready pc head
  have post := restore_frame (s := returnPtr s base l.header.base) entry arch top distinct same platform
  have ptr : (returnPtr s base l.header.base).regs.get? .x2 = some (stack initial).base := by
    unfold returnPtr
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  obtain ⟨t,final,tail,frame,mem,exitPC,ret,stackReg,regs⟩ := finish entry post next ptr
  change t.mem = s.mem at mem
  rw [value] at ret
  change t.regs.get? .x10 = some (l.header.base+16#64) at ret
  rw [nonce_address] at ret
  have eq : ramView p t = ramView p s := by
    unfold ramView view
    rw [mem]
  exact ⟨t,final,step.append tail,frame,mem,exitPC,ret,stackReg,regs,by rw [eq]; exact result⟩

end Discv5.SendMessage.RISCV64
