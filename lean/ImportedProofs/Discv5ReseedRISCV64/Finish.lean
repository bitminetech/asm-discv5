import ImportedProofs.Discv5ReseedRISCV64.Prepare
import ImportedProofs.Discv5ReseedRISCV64.ABI
import ImportedProofs.Discv5ReseedRISCV64.Trace

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The wrapper remains live across its linked child. The only writable
child memory is the low private frame and the DRBG key slice. -/
structure RestoreGrant (which : LinkedImage) (base : Addr) (initial child : CPU) : Prop where
  codeSeparate : ∀ i < (image which).length,
    ¬ (callerStack child).Contains (base + BitVec.ofNat 64 i) ∧
    ¬ (callerOutput child).Contains (base + BitVec.ofNat 64 i)
  slotRead : ∀ slot ∈ saveLocations, child.mem.canRead (frame initial + BitVec.ofNat 64 slot.2) 8 = true
  slotsSeparate : ∀ slot ∈ saveLocations, ∀ j < 8,
    let a := frame initial + BitVec.ofNat 64 slot.2 + BitVec.ofNat 64 j
    ¬ (callerStack child).Contains a ∧ ¬ (callerOutput child).Contains a

theorem canRead_same_cells (m out : Memory) (base : Addr) (n : Nat)
    (known : ∀ j < n, out.cells (base + BitVec.ofNat 64 j) = m.cells (base + BitVec.ofNat 64 j)) :
    out.canRead base n = m.canRead base n := by
  have eqPerm (a : Addr) (h : out.cells a = m.cells a) : out.perm a = m.perm a := by
    simp [Arm64.Memory.perm, h]
  have eqLazy (a : Addr) (h : out.cells a = m.cells a) : out.isLazyFree a = m.isLazyFree a := by
    simp [Arm64.Memory.isLazyFree, h]
  have auxiliary (base : Addr) (n : Nat)
      (cells : ∀ j < n, out.cells (base + BitVec.ofNat 64 j) = m.cells (base + BitVec.ofNat 64 j)) :
      out.allPerm (·.r) base n = m.allPerm (·.r) base n ∧
      out.allNoLazyFree base n = m.allNoLazyFree base n := by
    induction n generalizing base with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      have first : out.cells base = m.cells base := by simpa using cells 0 (by omega)
      have tail (j) (bound : j < n) :
          out.cells (base + 1#64 + BitVec.ofNat 64 j) = m.cells (base + 1#64 + BitVec.ofNat 64 j) := by
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        exact cells _ (by omega)
      obtain ⟨permit, dirty⟩ := ih (base + 1#64) tail
      constructor
      · simp only [Arm64.Memory.allPerm, eqPerm base first, permit]
      · simp only [Arm64.Memory.allNoLazyFree, eqLazy base first, dirty]
  obtain ⟨perm,lazyState⟩ := auxiliary base n known
  simp only [Arm64.Memory.canRead, perm, lazyState]

theorem canExec_same_cells (m out : Memory) (base : Addr) (n : Nat)
    (known : ∀ j < n, out.cells (base + BitVec.ofNat 64 j) = m.cells (base + BitVec.ofNat 64 j)) :
    out.canExec base n = m.canExec base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    have first : out.cells base = m.cells base := by simpa using known 0 (by omega)
    have tail (j) (bound : j < n) :
        out.cells (base + 1#64 + BitVec.ofNat 64 j) = m.cells (base + 1#64 + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact known _ (by omega)
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm]
    rw [show out.perm base = m.perm base by simp [Arm64.Memory.perm, first]]
    exact congrArg (fun v => (m.perm base).x && v) (ih _ tail)

structure RestoreReady (which : LinkedImage) (base : Addr) (initial out : CPU) : Prop where
  stack : out.reg 2 = frame initial
  atRestore : out.pc = base + 90#64
  code : WrapperLoaded which base out.mem
  execute : out.mem.canExec base (image which).length = true
  readSlots : ∀ slot ∈ saveLocations, out.mem.canRead (out.reg 2 + BitVec.ofNat 64 slot.2) 8 = true
  values : ∀ slot ∈ saveLocations,
    out.mem.read64 (frame initial + BitVec.ofNat 64 slot.2) = initial.reg slot.1

theorem prepareRestore {which : LinkedImage} {base : Addr} {initial child out : CPU}
    (grant : RestoreGrant which base initial child)
    (initialCode : WrapperLoaded which base child.mem)
    (initialExecute : child.mem.canExec base (image which).length = true)
    (call : CallResult child out (reseedMessage initial)) (writes : FrameResult child out)
    (sp : child.reg 2 = frame initial) (ret : child.reg 1 = base + 90#64)
    (slots : ∀ slot ∈ saveLocations,
      child.mem.read64 (frame initial + BitVec.ofNat 64 slot.2) = initial.reg slot.1) :
    RestoreReady which base initial out := by
  have stack : out.reg 2 = frame initial := call.sp.trans sp
  have atRestore : out.pc = base + 90#64 := call.pc.trans ret
  have codeCells (i) (h : i < (image which).length) :
      out.mem.cells (base + BitVec.ofNat 64 i) = child.mem.cells (base + BitVec.ofNat 64 i) :=
    writes _ (grant.codeSeparate i h).1 (grant.codeSeparate i h).2
  have code : WrapperLoaded which base out.mem := by
    intro i h
    unfold Arm64.Memory.read8
    rw [codeCells i h]
    exact initialCode i h
  have execute := (canExec_same_cells _ _ base _ codeCells).trans initialExecute
  have slotCells (slot : Reg × Nat) (seen : slot ∈ saveLocations) (i) (h : i < 8) :
      out.mem.cells (frame initial + BitVec.ofNat 64 slot.2 + BitVec.ofNat 64 i) =
        child.mem.cells (frame initial + BitVec.ofNat 64 slot.2 + BitVec.ofNat 64 i) :=
    writes _ (grant.slotsSeparate slot seen i h).1 (grant.slotsSeparate slot seen i h).2
  have readSlots (slot : Reg × Nat) (seen : slot ∈ saveLocations) :
      out.mem.canRead (out.reg 2 + BitVec.ofNat 64 slot.2) 8 = true := by
    rw [stack]
    exact (canRead_same_cells _ _ _ _ (slotCells slot seen)).trans (grant.slotRead slot seen)
  have values (slot : Reg × Nat) (seen : slot ∈ saveLocations) :
      out.mem.read64 (frame initial + BitVec.ofNat 64 slot.2) = initial.reg slot.1 := by
    refine (read64_of_bytes _ _ _ ?_).trans (slots slot seen)
    intro i
    unfold Arm64.Memory.read8
    rw [slotCells slot seen i.val i.isLt]
  exact ⟨stack,atRestore,code,execute,readSlots,values⟩

theorem finishWrapper {layout : TranslatedMemory} {which : LinkedImage} {base : Addr}
    {initial child out : CPU} {m entered : RegisterMachine}
    (geometry : WrapperGeometry which base initial) (grant : RestoreGrant which base initial child)
    (initialCode : WrapperLoaded which base child.mem)
    (initialExecute : child.mem.canExec base (image which).length = true)
    (mixed : VirtualState layout m out) (platform : VirtualSHAPlatform layout entered initial)
    (stable : SystemRegistersAgree entered m) (permissions : SamePermission initial out)
    (ram : RAMFrame layout.owned entered m)
    (call : CallResult child out (reseedMessage initial)) (writes : FrameResult child out)
    (sp : child.reg 2 = frame initial) (ret : child.reg 1 = base + 90#64)
    (slots : ∀ slot ∈ saveLocations,
      child.mem.read64 (frame initial + BitVec.ofNat 64 slot.2) = initial.reg slot.1)
    (alignedReturn : (initial.reg 1).toNat % 2 = 0)
    (digest : memoryBytes32 out.mem (key initial) = (reseedReference initial).map UInt8.toBitVec) :
    ∃ final, NativeLocalPath m (restoreSites.map (·.instr)) final ∧
      VirtualState layout final (run restoreOps out) ∧
      (run restoreOps out).pc = initial.reg 1 ∧ (run restoreOps out).reg 2 = initial.reg 2 ∧
      (∀ slot ∈ saveLocations, slot.1 ≠ 0 → (run restoreOps out).reg slot.1 = initial.reg slot.1) ∧
      memoryBytes32 (run restoreOps out).mem (key initial) = (reseedReference initial).map UInt8.toBitVec ∧
      SystemRegistersAgree m final ∧ RAMFrame layout.owned m final := by
  obtain ⟨stack,atRestore,code,execute,readSlots,values⟩ :=
    prepareRestore grant initialCode initialExecute call writes sp ret slots
  obtain ⟨final,retirement,view,system,frame⟩ := nativeRestore
    (stack.symm ▸ frame_aligned geometry.frame) readSlots mixed platform stable permissions ram code execute
    geometry.fit geometry.aligned atRestore
  obtain ⟨returned,sp',regs,mem⟩ := restore_abi initial out stack alignedReturn values
  exact ⟨final,retirement,view,returned,sp',regs,mem.symm ▸ digest,system,frame⟩

end Discv5.Reseed.RISCV64
