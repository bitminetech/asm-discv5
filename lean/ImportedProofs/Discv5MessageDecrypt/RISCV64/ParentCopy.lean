import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentGuardRun
import ImportedProofs.Discv5RandomRISCV64.Child

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Random.RISCV64 (CopyRegionGrant copyReturned copy_snap_byte copy_kept_byte native_copy_registers
  scheduled_output_copy)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite SamePermission ScheduledCopyPath
  projected_permissions_rwx copy_virtual_state applyHistory_view applyHistory_system applyHistory_frame
  copy_system_stable frame_widen projected_reg)
open Discv5.Copy.RISCV64 (Placement pointer sourcePointer link output publicTrace)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 15000

theorem selected_copy_address (linked : LinkedImage) :
    Discv5.Random.RISCV64.copyAddress linked = destination linked .copy := by
  cases linked <;> rfl

def copyPreserved : List Reg := [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

structure CopyResult (linked : LinkedImage) (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (s out : CPU) (before final : RegisterMachine) : Prop where
  returnPC : out.pc = s.reg 1
  cpu : VirtualState layout final out
  system : SystemRegistersAgree before final
  physical : RAMFrame ordinary before final
  permission : SamePermission s out
  logicalRegister : ∀ r ∈ copyPreserved,
    out.reg r = s.reg r
  outside : ∀ a, (∀ i < (s.reg 12).toNat, a ≠ s.reg 10 + BitVec.ofNat 64 i) →
    out.mem.read8 a = s.mem.read8 a
  copied : ∀ i < (s.reg 12).toNat,
    out.mem.read8 (s.reg 10 + BitVec.ofNat 64 i) = s.mem.read8 (s.reg 11 + BitVec.ofNat 64 i)

theorem call_linked_copy {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {s : CPU} {m : RegisterMachine}
    (grant : CopyRegionGrant layout p linked s m) (view : VirtualState layout m s)
    (sameRAM : ∀ a, ordinary a → p.ordinary a) (includesOwned : ∀ a, layout.owned a → ordinary a)
    (peers : List (Option (PeerWrite layout ordinary))) (count : peers.length = 7 * (s.reg 12).toNat + 2) :
    ∃ out final, ScheduledCopyPath layout ordinary (destination linked .copy) m peers
      (publicTrace (destination linked .copy) (s.reg 12).toNat (s.reg 10) (s.reg 11)) final ∧
      CopyResult linked layout ordinary s out m final := by
  obtain ⟨dst, src, n, ra⟩ := native_copy_registers view
  obtain ⟨native, final, events, serial, actual, external, keep, stop, history, regs, _, _, frame⟩ :=
    scheduled_output_copy grant.entry grant.owned (grant.peer sameRAM) peers (by rw [n]; exact count)
  let out := copyReturned layout native s
  have related : VirtualState layout native out := copy_virtual_state grant.entry serial view
  have actualView : VirtualState layout final out := by
    rw [history]; exact applyHistory_view _ related
  have sys : SystemRegistersAgree m final := by
    rw [history]; exact (copy_system_stable keep).trans (applyHistory_system _ _)
  have physical : RAMFrame ordinary m final := by
    rw [history]; exact (frame_widen frame includesOwned).trans (applyHistory_frame _ _)
  have continuation : out.pc = s.reg 1 := by
    change (native.regs.get? .PC).getD 0 = s.reg 1
    rw [stop, Option.getD_some, ra]
  rw [external, dst, src, n, selected_copy_address] at actual
  refine ⟨out, final, actual, ⟨continuation, actualView, sys, physical, ?_, ?_, ?_, ?_⟩⟩
  · intro a
    exact (projected_permissions_rwx _ _ _ _).symm
  · intro r saved
    change (Discv5.Reseed.RISCV64.projectedCPU native _).reg r = _
    rw [projected_reg]
    have kept : readGpr native r = readGpr m r := by
      simp only [copyPreserved, List.mem_cons, List.not_mem_nil, or_false] at saved
      repeat' rcases saved with rfl | saved
      all_goals
        unfold readGpr
        rw [keep.protectedRegisters _ rfl]
    rw [kept, view.regs.gprs, Option.getD_some]
  · intro a away
    apply copy_kept_byte grant serial view
    simpa only [n, dst] using away
  · intro i inside
    rw [← dst, ← src]
    exact copy_snap_byte grant serial view i (by rwa [n])

#print axioms call_linked_copy
end Discv5.MessageDecrypt.RISCV64
