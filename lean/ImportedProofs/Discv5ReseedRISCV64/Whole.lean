import ImportedProofs.Discv5ReseedRISCV64.Finish
import ImportedProofs.Discv5ReseedRISCV64.Eager

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (memoryBytes32)

set_option maxRecDepth 25000
set_option maxHeartbeats 7500000

/-- End-to-end execution through the actual relaxed branches in the ELF.
Each segment is a checked Sail execution and shares its exact machine state
with the next segment. -/
inductive ReseedRun (which : LinkedImage) (base : Addr) (m final : RegisterMachine) : Prop where
  | intro (prefixDone copyEntry afterCopy resumed shaEntry afterSHA : RegisterMachine)
      (copyEvents : List Discv5.Copy.RISCV64.Access)
      (prefixExec : NativeLocalPath m (prefixSites.map (·.instr)) prefixDone)
      (copyJump : stepScalar.run prefixDone = .ok (some (callSite which .copy).instr) copyEntry)
      (copyExec : Call (copyBase which base) copyEntry afterCopy copyEvents)
      (copyLength : copyEvents.length = 226)
      (resumeExec : NativeLocalPath afterCopy (resumeSites.map (·.instr)) resumed)
      (shaJump : stepScalar.run resumed = .ok (some (callSite which .sha).instr) shaEntry)
      (shaExec : (runToReturn (callSteps 64)).run shaEntry = .ok true afterSHA)
      (suffixExec : NativeLocalPath afterSHA (restoreSites.map (·.instr)) final)

/-- The deployment grants the data and executable extents across the pinned
Sail Linux platform. The checked wrapper builds the child message at these
addresses and separately proves the child preserves the wrapper's save slots. -/
structure ReseedEntry (layout : TranslatedMemory) (p : CopyLayout) (which : LinkedImage)
    (base : Addr) (s : CPU) (m : RegisterMachine) : Prop where
  geometry : WrapperGeometry which base s
  decode : VirtualSHAPlatform layout m s
  initial : VirtualState layout m s
  copy : CopyGrant layout p which base s m
  shaLoaded : ImageLoaded (shaBase which base) s.mem
  shaPrefixProtected : ∀ i < Crypto.RISCV64.image.size, ∀ a ∈ prefixData s,
    ¬writesAddress (shaBase which base + BitVec.ofNat 64 i) a
  shaCopyProtected : ∀ entered, VirtualState layout entered (copyEntered which base s) →
    ∀ i < Crypto.RISCV64.image.size,
      ¬ Discv5.Copy.RISCV64.outputBacking p entered
        (layout.backing (shaBase which base + BitVec.ofNat 64 i)).toNat
  shaEven : (shaBase which base).toNat % 2 = 0
  returnEven : (s.reg 1).toNat % 2 = 0
  sha : ∀ state, state.pc = shaBase which base →
    state.reg 2 = frame s → state.reg 10 = frame s + 112#64 → state.reg 11 = key s →
    state.reg 1 = base + 90#64 → SamePermission s state → KeepsEager s.mem state.mem →
    ImageLoaded (shaBase which base) state.mem → SHAAdmission (shaBase which base) state
  restore : ∀ child, SHAAdmission (shaBase which base) child →
    child.reg 2 = frame s → child.reg 11 = key s → RestoreGrant which base s child

attribute [local irreducible] copyAfter prefixState shaEntered setupMemory

theorem nativeReseed {layout : TranslatedMemory} {p : CopyLayout} {which : LinkedImage}
    {base : Addr} {s : CPU} {m : RegisterMachine} (entry : ReseedEntry layout p which base s m) :
    ∃ final out, ReseedRun which base m final ∧ VirtualState layout final out ∧
      out.pc = s.reg 1 ∧ out.reg 2 = s.reg 2 ∧
      (∀ slot ∈ saveLocations, slot.1 ≠ 0 → out.reg slot.1 = s.reg slot.1) ∧
      memoryBytes32 out.mem (key s) = (reseedReference s).map UInt8.toBitVec ∧
      SystemRegistersAgree m final ∧ RAMFrame layout.owned m final := by
  obtain ⟨prefixDone,copy,prerun,copyJump,atCopy,copySys,copyRam⟩ :=
    enteredCopy p entry.geometry entry.copy entry.initial entry.decode
  obtain ⟨copied,events,copyRun,count,projection,message,pc,sp,k,loaded,stable,slots,protectedRead,midSys,midRam⟩ :=
    finishCopy entry.geometry entry.copy (entry.copy.enter copy copySys copyRam atCopy) atCopy
  obtain ⟨resumed,sha,resumeRun,shaJump,atSha,shaSys,shaRam⟩ := enterSHA entry.geometry projection entry.decode
    (copySys.trans midSys) (copyRam.trans midRam) loaded stable pc entry.shaEven
  let cpu := shaEntered which base (copyAfter layout copied s)
  have resumeMemory : cpu.mem = (copyAfter layout copied s).mem := by
    unfold cpu shaEntered
    rw [callState_mem, resumed_memory]
  have cpu_pc : cpu.pc = shaBase which base := by
    unfold cpu shaEntered
    rfl
  have cpuPermission : SamePermission s cpu := by
    intro a
    rw [resumeMemory]
    exact stable a
  obtain ⟨stack,input,output,ret⟩ := sha_arguments (which := which) (base := base) sp k
  have shaLoaded : ImageLoaded (shaBase which base) cpu.mem := by
    intro i within
    rw [resumeMemory, protectedRead _ (entry.shaCopyProtected copy atCopy i within)]
    unfold setupMemory prefixState Arm64.Memory.read8
    rw [local_frame]
    · exact entry.shaLoaded i within
    · intro a found
      rw [prefix_trace] at found
      exact entry.shaPrefixProtected i within a found
  have cpuEager : KeepsEager s.mem cpu.mem := by
    rw [resumeMemory]
    exact copy_after_eager layout copied s
  have admit := entry.sha cpu cpu_pc stack input output ret cpuPermission cpuEager shaLoaded
  have systemAtSHA := (copySys.trans midSys).trans shaSys
  have frameAtSHA := (copyRam.trans midRam).trans shaRam
  have shaPlatform := entry.decode.rebase systemAtSHA cpuPermission frameAtSHA
  obtain ⟨afterSHA,out,shaRun,shaView,shaResult,shaWrites,digest,childSys,childRam,childPermission⟩ :=
    nativeReseedDigest admit (sha_message message) shaPlatform atSha input output
  have live : WrapperLoaded which base cpu.mem := resumeMemory.symm ▸ loaded
  have exec := (sameExec cpuPermission _ _).trans entry.geometry.executable
  have saved : ∀ slot ∈ saveLocations, cpu.mem.read64 (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1 :=
    fun slot member => resumeMemory.symm ▸ slots slot member
  have afterPermission : SamePermission s out := fun a => (cpuPermission a).trans (childPermission a)
  obtain ⟨final,lastRun,finalView,returned,stackRestored,registers,bytes,lastSys,lastRam⟩ :=
    finishWrapper entry.geometry (entry.restore _ admit stack output) live exec shaView entry.decode
      (systemAtSHA.trans childSys) afterPermission (frameAtSHA.trans childRam)
      shaResult shaWrites stack ret saved entry.returnEven digest
  exact ⟨final,run restoreOps out,⟨prefixDone,copy,copied,resumed,sha,afterSHA,events,prerun,copyJump,copyRun,
      count,resumeRun,shaJump,shaRun,lastRun⟩,finalView,returned,stackRestored,registers,bytes,
      (systemAtSHA.trans childSys).trans lastSys,(frameAtSHA.trans childRam).trans lastRam⟩

end Discv5.Reseed.RISCV64
