import ImportedProofs.Discv5PacketDecode.RISCV64.IVArgs
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentCopy

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite ScheduledCopyPath)
open Discv5.MessageDecrypt.RISCV64 (CopyResult copyPreserved)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (projected_permissions_rwx projected_permissions copy_virtual_state
  applyHistory_view applyHistory_system applyHistory_frame copy_system_stable frame_widen projected_reg)
open Discv5.Random.RISCV64 (copyReturned copy_snap_byte copy_kept_byte native_copy_registers scheduled_output_copy)
open Discv5.Copy.RISCV64 (pointer sourcePointer link output)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open Discv5.Copy.RISCV64 (Placement publicTrace)

def copyProfile : LinkedImage → Discv5.Hash.RISCV64.LinkedImage
  | .runner => .runner
  | .node => .node

theorem copy_profile (linked : LinkedImage) :
    Discv5.Random.RISCV64.copyAddress (copyProfile linked) = copyAddress linked := by
  cases linked <;> rfl

theorem copy_call_address {linked : LinkedImage} {offset : Nat}
    (plain : offset ≠ ctrSite) (other : offset ≠ loadBESite) :
    callDestination linked offset = copyAddress linked := by
  unfold callDestination
  simp [plain, other]

def CopyAudit (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (s : CPU) (m final : RegisterMachine) (peers : List (Option (PeerWrite layout ordinary))) : Prop :=
  ∃ placement last, CopyRegionGrant layout placement (copyProfile linked) s m ∧
    VirtualState layout m s ∧
    Discv5.Copy.RISCV64.Call (copyAddress linked) m last
      (publicTrace (copyAddress linked) (s.reg 12).toNat (s.reg 10) (s.reg 11)) ∧
    RAMFrame layout.owned m last ∧
    final = Discv5.Reseed.RISCV64.applyHistory peers.reverse last ∧
    Discv5.Reseed.RISCV64.NativeEffects m final

theorem replay_copy {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {s : CPU} {m : RegisterMachine}
    (grant : CopyRegionGrant layout p (copyProfile linked) s m) (view : VirtualState layout m s)
    (sameRAM : ∀ a, ordinary a → p.ordinary a) (includesOwned : ∀ a, layout.owned a → ordinary a)
    (peers : List (Option (PeerWrite layout ordinary))) (count : peers.length = 7 * (s.reg 12).toNat + 2) :
    ∃ out final, ScheduledCopyPath layout ordinary (copyAddress linked) m peers
      (publicTrace (copyAddress linked) (s.reg 12).toNat (s.reg 10) (s.reg 11)) final ∧
      CopyResult (copyProfile linked) layout ordinary s out m final ∧
      (∀ a, out.mem.rawPerm a = s.mem.rawPerm a) ∧ out.reg 10 = s.reg 10 + s.reg 12 ∧
      CopyAudit layout ordinary linked s m final peers := by
  obtain ⟨dst, src, n, ra⟩ := native_copy_registers view
  obtain ⟨native, final, events, serial, actual, external, keep, stop, history, regs, advanced, _, frame⟩ :=
    scheduled_output_copy grant.entry grant.owned (grant.peer sameRAM) peers (by rw [n]; exact count)
  let out := copyReturned layout native s
  have related : VirtualState layout native out := copy_virtual_state grant.entry serial view
  have actualView : VirtualState layout final out := by
    rw [history]
    exact applyHistory_view _ related
  have sys : SystemRegistersAgree m final := by
    rw [history]
    exact (copy_system_stable keep).trans (applyHistory_system _ _)
  have physical : RAMFrame ordinary m final := by
    rw [history]
    exact (frame_widen frame includesOwned).trans (applyHistory_frame _ _)
  have continuation : out.pc = s.reg 1 := by
    change (native.regs.get? .PC).getD 0 = s.reg 1
    rw [stop, Option.getD_some, ra]
  have progress : out.reg 10 = s.reg 10 + s.reg 12 := by
    change (Discv5.Reseed.RISCV64.projectedCPU native _).reg 10 = _
    rw [projected_reg]
    rw [show readGpr native 10 = (native.regs.get? .x10).map id from rfl, Option.map_id]
    rw [regs, dst, n, BitVec.ofNat_toNat, BitVec.setWidth_eq] at advanced
    rw [advanced]; rfl
  rw [external, dst, src, n, copy_profile] at actual
  have audit : CopyAudit layout ordinary linked s m final peers := by
    refine ⟨p, native, grant, view, ?_, frame, history, ?_⟩
    · rw [external, dst, src, n, copy_profile] at serial
      exact serial
    · rw [history]
      have fx : Discv5.Reseed.RISCV64.NativeEffects m native :=
        ⟨keep.effects, keep.tags, keep.choice, keep.counter⟩
      apply fx.trans
      generalize peers.reverse = writes
      induction writes with
      | nil => exact .refl _
      | cons head _ ih =>
        apply ih.trans
        cases head <;> exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨out, final, actual, ⟨continuation, actualView, sys, physical, ?_, ?_, ?_, ?_⟩,
    projected_permissions layout native s.mem, progress, audit⟩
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

theorem entered_copy {linked : LinkedImage} {offset : Nat} {site : Discv5.LogDistance.RISCV64.Site}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {initial s : CPU}
    {initialMachine m : RegisterMachine}
    (platform : Discv5.Reseed.RISCV64.PeerPlatform layout ordinary initialMachine initial)
    (edge : siteAt linked offset = some site) (member : offset ∈ externalCallSites)
    (plain : offset ≠ ctrSite) (load : offset ≠ loadBESite)
    (atSite : s.pc = callPC linked offset)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (executable : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree initialMachine m)
    (perm : Discv5.Reseed.RISCV64.SamePermission initial s)
    (frame : Discv5.RISCV64.LinuxRAM.RAMFrame ordinary initialMachine m)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ after, Discv5.Reseed.RISCV64.PeerLocalPath layout ordinary m [peer] [site.instr] after ∧
      VirtualState layout after (enteredState linked offset s) ∧
      SystemRegistersAgree m after ∧ Discv5.RISCV64.LinuxRAM.RAMFrame ordinary m after ∧
      (enteredState linked offset s).pc = copyAddress linked := by
  have located : s.pc = linkedAddress linked + BitVec.ofNat 64 site.offset := by
    rw [siteAt_offset edge]; exact atSite
  obtain ⟨even, fetch⟩ := localFetchPermissions (siteAt_member edge) located
    (image_fits linked) (image_aligned linked) loaded executable
  obtain ⟨after, path, seen, stable, ram, _, _⟩ := enter_scheduled_child platform edge member atSite loaded
    view system perm frame fetch even peer
  exact ⟨after, path, seen, stable, ram, copy_call_address plain load⟩

end Discv5.PacketDecode.RISCV64
