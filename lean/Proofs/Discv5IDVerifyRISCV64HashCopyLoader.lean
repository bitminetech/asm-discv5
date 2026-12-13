import ImportedProofs.Discv5HashRISCV64.CompleteSetup

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (Placement Entry LinuxBoundary CodeLoaded codeRegion input outputBacking
  pointer sourcePointer count link virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite CopyPeerAuthority writesAddress)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Hash.RISCV64 (LinkedImage wrapperFrame prefixWrites wrapperStack copyEntered
  copyEntered_input PlatformCopy copy_args_of_view copy_memory_live destination resumePC wrappedAddress)

private def hashCopySource (s : CPU) : Region := ⟨s.reg 10, (s.reg 11).toNat⟩
private def hashCopyDestination (s : CPU) : Region := ⟨wrapperFrame s + 136#64, (s.reg 11).toNat⟩

structure HashCopyLoader (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (outer : RegisterMachine) (s : CPU) : Prop where
  mapping : ∀ a, p.physical a = layout.backing a
  ordinaryRAM : ∀ a, ordinary a → p.ordinary a
  code : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
    s.mem.read8 (destination linked .copy + BitVec.ofNat 64 i.val) = Discv5.Copy.RISCV64.imageBytes[i.val]
  codeFit : (codeRegion (destination linked .copy)).Valid
  codeAligned : (destination linked .copy).toNat % 4 = 0
  codeObserved : ∀ a, (codeRegion (destination linked .copy)).Contains a → layout.observed a
  codeApart : (codeRegion (destination linked .copy)).Disjoint (hashCopyDestination s)
  sourceFit : (hashCopySource s).Valid
  targetFit : (hashCopyDestination s).Valid
  buffersApart : (hashCopySource s).Disjoint (hashCopyDestination s)
  sourceObserved : ∀ a, (hashCopySource s).Contains a → layout.observed a
  targetObserved : ∀ a, (hashCopyDestination s).Contains a → layout.observed a
  targetOrdinary : ∀ a, (hashCopyDestination s).Contains a → ordinary (layout.backing a)
  sourceImmutable : ∀ a, (hashCopySource s).Contains a → ∀ event ∈ prefixWrites s, ¬writesAddress a event
  codeImmutable : ∀ a, (codeRegion (destination linked .copy)).Contains a →
    ∀ event ∈ prefixWrites s, ¬writesAddress a event
  headerPhysApart : ∀ j < 136, ∀ i < (s.reg 11).toNat,
    layout.backing (wrapperFrame s + BitVec.ofNat 64 j) ≠
      layout.backing (wrapperFrame s + 136#64 + BitVec.ofNat 64 i)
  wrapperPhysApart : ∀ j < 102, ∀ i < (s.reg 11).toNat,
    layout.backing (wrappedAddress linked + BitVec.ofNat 64 j) ≠
      layout.backing (wrapperFrame s + 136#64 + BitVec.ofNat 64 i)
  targetWithin : ∀ a i, i < (s.reg 11).toNat →
    layout.backing a = layout.backing (wrapperFrame s + 136#64 + BitVec.ofNat 64 i) →
    (wrapperStack s).Contains a
  stackAligned : (wrapperFrame s).toNat % 16 = 0
  linkAligned : Sail.BitVec.access (resumePC linked .copy) 0 = 0#1
  linkExecutable : p.executable (resumePC linked .copy)
  linkExternal : ¬(codeRegion (destination linked .copy)).Contains (resumePC linked .copy)
  linux : ∀ native, SystemRegistersAgree outer native → RAMFrame ordinary outer native →
    LinuxBoundary p native (codeRegion (destination linked .copy)) (hashCopySource s) (hashCopyDestination s)

theorem HashCopyLoader.rebase {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {linked : LinkedImage} {outer : RegisterMachine} {s t : CPU}
    (loader : HashCopyLoader layout ordinary p linked outer s)
    (sp : s.reg 2 = t.reg 2) (source : s.reg 10 = t.reg 10) (count : s.reg 11 = t.reg 11)
    (retained : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
      t.mem.read8 (destination linked .copy + BitVec.ofNat 64 i.val) =
        s.mem.read8 (destination linked .copy + BitVec.ofNat 64 i.val)) :
    HashCopyLoader layout ordinary p linked outer t := by
  have frame : wrapperFrame s = wrapperFrame t := by unfold wrapperFrame; rw [sp]
  have src : hashCopySource s = hashCopySource t := by unfold hashCopySource; rw [source, count]
  have dst : hashCopyDestination s = hashCopyDestination t := by unfold hashCopyDestination; rw [frame, count]
  have prefixEq : prefixWrites s = prefixWrites t := by unfold prefixWrites; rw [frame]
  have stack : wrapperStack s = wrapperStack t := by unfold wrapperStack; rw [frame]
  exact ⟨loader.mapping, loader.ordinaryRAM, fun i => (retained i).trans (loader.code i),
    loader.codeFit, loader.codeAligned, loader.codeObserved, dst ▸ loader.codeApart,
    src ▸ loader.sourceFit, dst ▸ loader.targetFit, src ▸ dst ▸ loader.buffersApart,
    src ▸ loader.sourceObserved, dst ▸ loader.targetObserved, dst ▸ loader.targetOrdinary,
    src ▸ prefixEq ▸ loader.sourceImmutable, prefixEq ▸ loader.codeImmutable,
    frame ▸ count ▸ loader.headerPhysApart, frame ▸ count ▸ loader.wrapperPhysApart,
    stack ▸ frame ▸ count ▸ loader.targetWithin, frame ▸ loader.stackAligned,
    loader.linkAligned, loader.linkExecutable, loader.linkExternal, src ▸ dst ▸ loader.linux⟩

private theorem copyRegion_byte {r : Region} (fit : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have extent : r.base.toNat + r.size ≤ 2^64 := fit
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2^64)]
  exact ⟨by omega, by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem HashCopyLoader.admit {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {linked : LinkedImage} {outer hashNativeEntry : RegisterMachine} {s : CPU}
    (loader : HashCopyLoader layout ordinary p linked outer s)
    (stable : SystemRegistersAgree outer hashNativeEntry) (metadata : RAMFrame ordinary outer hashNativeEntry) :
    PlatformCopy layout ordinary p linked s hashNativeEntry := by
  have regions (m) (view : VirtualState layout m (copyEntered linked s)) :
      input m = hashCopySource s ∧ Discv5.Copy.RISCV64.output m = hashCopyDestination s := by
    have args := copy_args_of_view view
    simp [input, Discv5.Copy.RISCV64.output, pointer, sourcePointer, count, hashCopySource, hashCopyDestination,
      args.input, args.output, args.count]
  have atOutput (m) (view : VirtualState layout m (copyEntered linked s)) (physical : Nat) :
      outputBacking p m physical ↔
        ∃ i < (s.reg 11).toNat, physical = (layout.backing (wrapperFrame s + 136#64 + BitVec.ofNat 64 i)).toNat := by
    have out := (regions m view).2
    change (∃ i, i < (Discv5.Copy.RISCV64.output m).size ∧ physical = (p.physical ((Discv5.Copy.RISCV64.output m).base + BitVec.ofNat 64 i)).toNat) ↔ _
    rw [out]
    simp only [hashCopyDestination, loader.mapping]
  refine ⟨?_, ?_⟩
  · intro m view sys frame
    obtain ⟨src, dst⟩ := regions m view
    have args := copy_args_of_view view
    have pc : m.regs.get? .PC = some (destination linked .copy) := view.regs.pc
    have ret : m.regs.get? .x1 = some (resumePC linked .copy) := by
      have h := view.regs.gprs 1
      rw [(copyEntered_input linked s).2.2.2.2.2.2] at h
      change (m.regs.get? .x1).map id = _ at h
      rwa [Option.map_id] at h
    have retValue : link m = resumePC linked .copy := by simp [link, ret]
    have loaded : CodeLoaded p (destination linked .copy) m := by
      intro i
      let a := destination linked .copy + BitVec.ofNat 64 i.val
      have hit : (codeRegion (destination linked .copy)).Contains a := copyRegion_byte loader.codeFit _ i.isLt
      change virtualMemory p m a = _
      have read := view.ram a (loader.codeObserved a hit)
      change m.mem[(layout.backing a).toNat]?.getD 0 = _ at read
      change m.mem[(p.physical a).toNat]?.getD 0 = _
      rw [loader.mapping, read, copy_memory_live linked s _ (loader.codeImmutable a hit)]
      exact loader.code i
    have sourceByte (i : Nat) (inside : i < (s.reg 11).toNat) :
        (hashCopySource s).Contains (s.reg 10 + BitVec.ofNat 64 i) := copyRegion_byte loader.sourceFit _ inside
    have targetByte (i : Nat) (inside : i < (s.reg 11).toNat) :
        (hashCopyDestination s).Contains (wrapperFrame s + 136#64 + BitVec.ofNat 64 i) :=
      copyRegion_byte loader.targetFit _ inside
    refine ⟨⟨loaded, pc, ?_, ?_, ?_, ?_, loader.codeFit, ?_, ?_, ?_, ?_, loader.codeAligned,
      ⟨_, args.stack, loader.stackAligned⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [pointer, args.output]
    · simp [sourcePointer, args.input]
    · simp [count, args.count]
    · exact retValue.symm ▸ ret
    · exact src.symm ▸ loader.sourceFit
    · rw [src, dst]; exact loader.buffersApart
    · exact dst.symm ▸ loader.targetFit
    · exact dst.symm ▸ loader.codeApart
    · exact retValue.symm ▸ loader.linkAligned
    · exact retValue.symm ▸ loader.linkExecutable
    · exact retValue.symm ▸ loader.linkExternal
    · rw [src, dst]; exact loader.linux m (stable.trans sys) (metadata.trans frame)
    · refine ⟨loader.mapping, fun i hi => loader.sourceObserved _ (sourceByte i hi),
        fun i hi => loader.targetObserved _ (targetByte i hi), fun i hi => loader.sourceImmutable _ (sourceByte i hi),
        ?_, ?_⟩
      · intro j hj writes
        obtain ⟨i, hi, equal⟩ := (atOutput m view _).mp writes
        exact loader.headerPhysApart j hj i hi (BitVec.eq_of_toNat_eq equal)
      · intro j hj writes
        obtain ⟨i, hi, equal⟩ := (atOutput m view _).mp writes
        exact loader.wrapperPhysApart j hj i hi (BitVec.eq_of_toNat_eq equal)
    · intro a writes
      obtain ⟨i, inside, equal⟩ := (atOutput m view _).mp writes
      rw [BitVec.eq_of_toNat_eq equal]
      exact loader.targetOrdinary _ (targetByte i inside)
    · intro peer
      refine ⟨loader.ordinaryRAM _ peer.writable, ?_, ?_, ?_⟩
      · intro a hit
        rw [loader.mapping]
        exact peer.apart _ (loader.codeObserved a hit)
      · intro a hit
        rw [loader.mapping]
        exact peer.apart _ (loader.sourceObserved a (src ▸ hit))
      · intro writes
        obtain ⟨i, inside, equal⟩ := (atOutput m view _).mp writes
        exact peer.apart _ (loader.targetObserved _ (targetByte i inside)) (BitVec.eq_of_toNat_eq equal).symm
  · intro m view _ _ a writes
    obtain ⟨i, inside, equal⟩ := (atOutput m view _).mp writes
    exact loader.targetWithin a i inside (BitVec.eq_of_toNat_eq equal)

end Discv5.IDVerify.RISCV64
