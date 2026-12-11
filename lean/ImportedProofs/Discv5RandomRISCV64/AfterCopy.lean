import ImportedProofs.Discv5RandomRISCV64.BeforeCopy

namespace Discv5.Random.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite SamePermission
  CopyPeerAuthority ScheduledCopyPath projectedCPU projectedMemory projected_reg projected_permissions_rwx
  copy_virtual_state copy_preserved_cell copy_output_cell applyHistory_regs applyHistory_view
  applyHistory_system applyHistory_frame copy_system_stable frame_widen NativeEffects
  CopyObservationGranted nativeCopyObservation copyObservation_safe)

open Discv5.Copy.RISCV64 (Placement Entry Call Kept pointer sourcePointer link count output input
  outputBacking codeRegion Access publicTrace WritableRegister)

set_option maxRecDepth 1000000
set_option maxHeartbeats 3300000

attribute [local irreducible] copyEntered copyPrepared reduced clamped

theorem protected_copy_registers {machine out : RegisterMachine} {s : CPU}
    (mapped : RegistersAgree machine s) (kept : Kept machine out) (memory : Memory) :
    (projectedCPU out memory).reg 2 = s.reg 2 ∧
    (projectedCPU out memory).reg 9 = s.reg 9 ∧
    (projectedCPU out memory).reg 19 = s.reg 19 := by
  have sp : machine.regs.get? .x2 = some (s.reg 2) := by
    simpa only [Option.map_id] using (show (machine.regs.get? .x2).map id = _ from mapped.gprs 2)
  have state : machine.regs.get? .x9 = some (s.reg 9) := by
    simpa only [Option.map_id] using (show (machine.regs.get? .x9).map id = _ from mapped.gprs 9)
  have left : machine.regs.get? .x19 = some (s.reg 19) := by
    simpa only [Option.map_id] using (show (machine.regs.get? .x19).map id = _ from mapped.gprs 19)
  rw [projected_reg,projected_reg,projected_reg]
  change ((out.regs.get? .x2).map id).getD 0 = _ ∧ ((out.regs.get? .x9).map id).getD 0 = _ ∧
    ((out.regs.get? .x19).map id).getD 0 = _
  rw [kept.protectedRegisters .x2 rfl,kept.protectedRegisters .x9 rfl,
    kept.protectedRegisters .x19 rfl,sp,state,left]
  exact ⟨rfl,rfl,rfl⟩

theorem native_copy_registers {layout : TranslatedMemory} {machine : RegisterMachine} {s : CPU}
    (view : VirtualState layout machine s) :
    pointer machine = s.reg 10 ∧ sourcePointer machine = s.reg 11 ∧
    (output machine).size = (s.reg 12).toNat ∧ link machine = s.reg 1 := by
  have out : machine.regs.get? .x10 = some (s.reg 10) := by
    simpa only [Option.map_id] using (show (machine.regs.get? .x10).map id = _ from view.regs.gprs 10)
  have src : machine.regs.get? .x11 = some (s.reg 11) := by
    simpa only [Option.map_id] using (show (machine.regs.get? .x11).map id = _ from view.regs.gprs 11)
  have len : machine.regs.get? .x12 = some (s.reg 12) := by
    simpa only [Option.map_id] using (show (machine.regs.get? .x12).map id = _ from view.regs.gprs 12)
  have ret : machine.regs.get? .x1 = some (s.reg 1) := by
    simpa only [Option.map_id] using (show (machine.regs.get? .x1).map id = _ from view.regs.gprs 1)
  simp only [pointer,sourcePointer,output,count,link,out,src,len,ret,Option.getD_some, and_self]

theorem copy_entered_preserves (linked : LinkedImage) (s : CPU) (r : Reg)
    (nz : r ≠ 0) (ra : r ≠ 1) (dst : r ≠ 10) (src : r ≠ 11) (len : r ≠ 12) (count : r ≠ 19) :
    (copyEntered linked s).reg r = s.reg r := by
  unfold copyEntered enteredState
  change ((copyPrepared linked (reduced (clamped s))).put 1 (resumePC linked .copy)).reg r = _
  rw [reg_put,if_neg nz,if_neg ra,copy_arguments_preserve _ _ r nz dst src,
    reduced_preserves _ r nz count,clamped_preserves _ r nz len]

noncomputable def copyReturned (layout : TranslatedMemory) (out : RegisterMachine) (s : CPU) : CPU :=
  projectedCPU out (projectedMemory layout out s.mem)

structure CopyRegionGrant (layout : TranslatedMemory) (p : Placement) (linked : LinkedImage)
    (s : CPU) (m : RegisterMachine) : Prop where
  entry : Entry p (copyAddress linked) m
  mapped : ∀ a, p.physical a = layout.backing a
  codeSeen : ∀ a, (codeRegion (copyAddress linked)).Contains a → layout.observed a
  sourceSeen : ∀ i < (output m).size, layout.observed (sourcePointer m + BitVec.ofNat 64 i)
  outputSeen : ∀ i < (output m).size, layout.observed (pointer m + BitVec.ofNat 64 i)
  outputOwned : ∀ i < (output m).size, layout.owned (layout.backing (pointer m + BitVec.ofNat 64 i))
  noAlias : ∀ i < (output m).size, ∀ q, layout.observed q →
    layout.backing q = layout.backing (pointer m + BitVec.ofNat 64 i) → q = pointer m + BitVec.ofNat 64 i

theorem CopyRegionGrant.owned {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage}
    {s : CPU} {m : RegisterMachine} (g : CopyRegionGrant layout p linked s m) (a : Addr)
    (h : outputBacking p m a.toNat) : layout.owned a := by
  obtain ⟨i,inside,addr⟩ := h
  rw [g.mapped] at addr
  exact (BitVec.eq_of_toNat_eq addr).symm ▸ g.outputOwned i inside

theorem CopyRegionGrant.outside {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage}
    {s : CPU} {m : RegisterMachine} (g : CopyRegionGrant layout p linked s m) (a : Addr)
    (seen : layout.observed a) (outside : ∀ i < (output m).size, a ≠ pointer m + BitVec.ofNat 64 i) :
    ¬ outputBacking p m (layout.backing a).toNat := by
  rintro ⟨i,inside,addr⟩
  rw [g.mapped] at addr
  exact outside i inside (g.noAlias i inside a seen (BitVec.eq_of_toNat_eq addr))

theorem CopyRegionGrant.peer {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {linked : LinkedImage} {s : CPU} {m : RegisterMachine} (g : CopyRegionGrant layout p linked s m)
    (ordinaryMap : ∀ a, ordinary a → p.ordinary a)
    (peer : PeerWrite layout ordinary) : CopyPeerAuthority p (copyAddress linked) m peer := by
  refine ⟨ordinaryMap _ peer.writable,?_,?_,fun h => peer.outsideOwned (g.owned _ h)⟩
  · intro a inside
    rw [g.mapped]
    exact peer.apart a (g.codeSeen a inside)
  · intro a inside
    rw [g.mapped]
    let i := a.toNat - (sourcePointer m).toNat
    have extent : i < (output m).size := by
      change (sourcePointer m).toNat ≤ a.toNat ∧
        a.toNat < (sourcePointer m).toNat + (output m).size at inside
      omega
    have pos : a = sourcePointer m + BitVec.ofNat 64 i := by
      have lower : (sourcePointer m).toNat ≤ a.toNat := inside.1
      have fits := a.isLt
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by dsimp [i]; omega : i < 2^64),
        Nat.mod_eq_of_lt (by dsimp [i]; omega : (sourcePointer m).toNat + i < 2^64)]
      dsimp [i]
      omega
    rw [pos]
    exact peer.apart _ (g.sourceSeen i extent)

theorem copy_snap_byte {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage}
    {s : CPU} {m out : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    (g : CopyRegionGrant layout p linked s m) (call : Call (copyAddress linked) m out events)
    (initial : VirtualState layout m s) (i : Nat) (inside : i < (output m).size) :
    (copyReturned layout out s).mem.read8 (pointer m + BitVec.ofNat 64 i) =
      s.mem.read8 (sourcePointer m + BitVec.ofNat 64 i) :=
  copy_output_cell g.entry call initial g.mapped i inside
    (g.outputSeen i inside) (g.sourceSeen i inside)

theorem copy_kept_byte {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage}
    {s : CPU} {m out : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    (g : CopyRegionGrant layout p linked s m) (call : Call (copyAddress linked) m out events)
    (initial : VirtualState layout m s) (a : Addr)
    (outside : ∀ i < (output m).size, a ≠ pointer m + BitVec.ofNat 64 i) :
    (copyReturned layout out s).mem.read8 a = s.mem.read8 a := by
  classical
  by_cases seen : layout.observed a
  · exact copy_preserved_cell g.entry call initial a (g.outside _ seen outside)
  · simp [copyReturned,projectedCPU,projectedMemory,Arm64.Memory.read8,seen]

end Discv5.Random.RISCV64
