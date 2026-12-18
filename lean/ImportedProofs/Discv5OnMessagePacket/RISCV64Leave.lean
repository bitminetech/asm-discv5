import ImportedProofs.Discv5OnMessagePacket.Saves
import Proofs.Discv5OnMessagePacketRISCV64Saved
import ImportedProofs.Discv5PacketEncode.RISCV64Span
import Proofs.Discv5NodeFindRISCV64Loans

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.IPLAN.RISCV64 (word_vmem_from_RAM)
open Discv5.Bucket.RISCV64 (volatile saveIndex slotAddress snapshot saved_put execute_stack_load
  advance advanceData advance_frame advance_data_frame add_immediate put_replace)

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open Discv5.Bucket.RISCV64 (pushState)

set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

structure ExitHost (p : Placement) (initial start : Machine) (base : Address) : Prop where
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

theorem leave_packet {p : Placement} {base : Address} {initial s : Machine} {l : Layout} {d : SendMessage.Input}
    (_valid : l.Valid d) (arch : l.isa = .riscv64) (origin : stackPointer initial = l.sp)
    (entry : SaveEntry p initial base)
    (distinct : DistinctSlots p initial)
    (pc : s.regs.get? .PC = some (base + 150#64))
    (sp : s.regs.get? .x2 = some (resumeSP l))
    (keep : SameBytes (ramView p (pushState p initial base 13)) (ramView p s) (OnMessagePacket.saves l))
    (host : ExitHost p initial s base) :
    ∃ t, BodyReplay base (link initial) s (exitTrace initial base) t ∧ Frame p s t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) := by
  have top : (stack initial).base = resumeSP l := by
    rw [stack,origin,resumeSP,saveDepth,arch]
  have post : RestoreEntry p initial s base := by
    refine ⟨host.ready,host.user,host.readAddress,host.dataProfile,host.stackReadRam,
      ?_,host.linkReg,host.linkAligned⟩
    intro k hk
    have sub : ∀ q, (stack initial).Contains q → (OnMessagePacket.saves l).Contains q := by
      rw [stack,origin,OnMessagePacket.saves,resumeSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
      exact fun _ h => h
    have span := (spill_slot entry k hk).1
    refine Eq.trans (NodeFind.RISCV64.mappedBytes_equal (view p s)
        (view p (pushState p initial base 13)) _ _ (fun j hj =>
          keep.byte _ (sub _ (span j hj)))) ?_
    exact saved_after entry distinct (fun _ _ => rfl) k hk
  rw [← top] at sp
  exact finish entry post pc sp

end Discv5.OnMessagePacket.RISCV64
