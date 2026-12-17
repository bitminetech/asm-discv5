import Proofs.Discv5TimersRISCV64Saved
import ImportedProofs.Discv5Timers.RISCV64Start

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

open PacketEncode (SameBytes)
open Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stack stackPointer pushState slotAddress snapshot savedGpr Frame)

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
    (area : own l = ⟨(stack initial).base,112⟩)
    (distinct : DistinctSlots p initial)
    (same : SameBytes (ramView p (pushState p initial base 13)) (ramView p s) (own l))
    (platform : ExitPlatform p initial s base) : RestoreEntry p initial s base := by
  rw [area] at same
  refine ⟨platform.ready,platform.user,platform.readAddress,platform.dataProfile,platform.stackReadRam,
    ?_,platform.linkReg,platform.linkAligned⟩
  intro j hj
  have keep := same.word (8*j) (by change 8*j+8 ≤ 112; omega)
  rw [view_word,view_word] at keep
  exact keep.trans (saved_after (t := pushState p initial base 13) entry distinct (fun _ _ => rfl) j hj)

theorem leave (o : Start p base l i b allocated code initial) (e : Pinned p base l i code initial .leave t)
    (platform : ExitPlatform p initial t base) :
    ∃ v, BodyReplay base (link initial) t (exitTrace initial base) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.regs.get? .x10 = t.regs.get? .x10 := by
  have saved : SameBytes (ramView p (pushState p initial base 13)) (ramView p t) (own l) :=
    ⟨o.envelope.valid,fun q hit => e.frame q (.inr hit)⟩
  have distinct : DistinctSlots p initial :=
    fun q z h k => o.linear.unique q z (.inl (.inl (.inl (.inr (o.covers h))))) (.inl (.inl (.inl (.inr (o.covers k)))))
  have restore := restore_frame o.entry o.parent distinct saved platform
  have top := (e.sp).trans (congrArg some o.sp.symm)
  have pc := e.pc
  obtain ⟨v,path,frame,mem,pc',res,sp',regs⟩ := finish o.entry restore pc top
  have platform' : fixedRegs v = fixedRegs t :=
    Prod.ext (frame.stable.1.registers .x3 rfl) (frame.stable.1.registers .x4 rfl)
  exact ⟨v,path,mem,⟨pc',sp',regs,platform'.trans e.fixed⟩,res⟩

theorem leave_step (o : Start p base l i b allocated code initial) (h : Pinned p base l i code initial .leave s)
    (grant : ExitPlatform p initial s base) :
    Pass c .leave s none := by
  obtain ⟨t,path,m,ret,_⟩ := leave o h grant
  refine read_step (op := .leave) trivial rfl path m ⟨ret,?_⟩
  rw [memory_eq m p]
  exact h.text o

end Discv5.Timers.RISCV64
