import ImportedProofs.Secp256k1Sign.InitPlatformRISCV64

namespace Discv5.Init.RISCV64
open Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Entry outputBacking)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Init.RISCV64 (block_keeps)
open Discv5.RecordChange.RISCV64 (copy_projection)

set_option maxRecDepth 35000
set_option maxHeartbeats 11000000

/-- The parent also owns the other writable node fields. Only the child
    stack and its digest slice are lent to the reseed routine. -/
structure SeedFootprint (layout : TranslatedMemory) (s : CPU) : Prop where
  stackAvailable : 688 ≤ (s.reg 2).toNat
  keyObserved : ∀ i : Fin 32, layout.observed (key s + BitVec.ofNat 64 i.val)

structure SeedApart (layout : TranslatedMemory) (p : CopyLayout)
    (which : LinkedImage) (base : Addr) (s : CPU) (q : Addr) : Prop where
  setup : ∀ a ∈ prefixData s, ¬writesAddress q a
  move : ∀ m, VirtualState layout m (copyEntered which base s) →
    ¬outputBacking p m (layout.backing q).toNat
  hash : ∀ child : CPU, child.reg 2 = Discv5.Reseed.RISCV64.frame s → child.reg 11 = key s →
    ¬(callerStack child).Contains q ∧ ¬(callerOutput child).Contains q

theorem init_registers {layout : TranslatedMemory} {which : LinkedImage} {base : Addr}
    {p : CopyLayout} {s child : CPU} {m copied : RegisterMachine} {events}
    (grant : Entry p (copyBase which base) m)
    (copy : Discv5.Copy.RISCV64.Call (copyBase which base) m copied events)
    (view : VirtualState layout m (copyEntered which base s))
    (sha : CallResult (shaEntered which base (copyAfter layout copied s)) child (reseedMessage s)) :
    ∀ j : Reg, j = 3 ∨ j = 4 → (run restoreOps child).reg j = s.reg j := by
  have project := copy_projection grant copy view
  intro j choice
  have first : (prefixState s).reg j = s.reg j := by
    apply block_keeps
    rcases choice with rfl | rfl <;> decide +kernel
  have middle : (copyAfter layout copied s).reg j = (copyEntered which base s).reg j := by
    have same : (Discv5.RecordChange.RISCV64.projection layout copied (copyEntered which base s)).reg j =
        (copyEntered which base s).reg j := by
      rcases choice with rfl | rfl
      · exact project.gp
      · exact project.tp
    unfold Discv5.RecordChange.RISCV64.projection at same
    rw [projected_reg] at same
    rw [copyAfter,projected_reg]
    exact same
  have next : (resumeState (copyAfter layout copied s)).reg j = (copyAfter layout copied s).reg j := by
    apply block_keeps
    rcases choice with rfl | rfl <;> decide +kernel
  rw [block_keeps child j restoreOps (by rcases choice with rfl | rfl <;> decide +kernel),
    sha.untouched j (by rcases choice with rfl | rfl <;> decide +kernel)]
  have jump (r : Child) (t : CPU) : (callState which r base t).reg j = t.reg j := by
    rcases choice with rfl | rfl <;> simp (config := {decide := true}) [callState,CPU.put,CPU.reg]
  rw [shaEntered,jump,next,middle,copyEntered,jump,first]

/-- Strengthen the native Reseed schedule for the platform registers carried
    through Init. Use the same copy and SHA witnesses as the digest proof. -/
theorem initReseed_scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : CopyLayout} {which : LinkedImage} {base : Addr} {s : CPU} {m : RegisterMachine}
    (entry : ReseedEntry layout p which base s m)
    (peer : ReseedPeerEntry layout ordinary p which base s m) (plan : ReseedSchedule layout ordinary)
    (footprint : SeedFootprint layout s) :
    ∃ final out observations,
      ScheduledReseedRun layout ordinary p which base plan m observations final ∧
      ReseedTraceShape which base s observations ∧ VirtualState layout final out ∧ out.pc = s.reg 1 ∧ out.reg 2 = s.reg 2 ∧
      (∀ slot ∈ saveLocations, slot.1 ≠ 0 → out.reg slot.1 = s.reg slot.1) ∧
      physicalDigest layout (key s) final = (reseedReference s).map UInt8.toBitVec ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission s out ∧
      (∀ j : Reg, j = 3 ∨ j = 4 → out.reg j = s.reg j) ∧
      ∀ q, SeedApart layout p which base s q → out.mem.read8 q = s.mem.read8 q := by
  obtain ⟨beforeCopy,copyIn,prefixRun,copyJump,atCopy,copySys,copyRam⟩ :=
    scheduledBeforeCopy entry peer plan
  have copyAdmission := peer.copyEntry copyIn copySys copyRam atCopy
  obtain ⟨copied,events,copyRun,count,projection,message,pc,sp,k,loaded,stable,slots,
      protectedRead,midSys,midRam⟩ := finishCopy entry.geometry entry.copy copyAdmission atCopy
  have copyTicks : plan.copy.length = events.length := plan.copyTicks.trans count.symm
  have copyScheduled := scheduledCopy copyAdmission copyRun (peer.copyPeer copyIn atCopy) plan.copy copyTicks
  let copyDone := applyHistory plan.copy.reverse copied
  have copyProjected : VirtualState layout copyDone (copyAfter layout copied s) :=
    applyHistory_view plan.copy.reverse projection
  have copiedSystem := (copySys.trans midSys).trans (applyHistory_system plan.copy.reverse copied)
  have copyFramed := (copyRam.trans (frame_widen midRam peer.memory.ownsOrdinary)).trans
    (applyHistory_frame plan.copy.reverse copied)
  obtain ⟨beforeSHA,sha,localResume,shaJump,atSha,shaSys,shaRam⟩ :=
    scheduledBeforeSHA entry peer plan copyProjected copiedSystem copyFramed loaded stable pc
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
    rw [resumeMemory, protectedRead _ (entry.shaCopyProtected copyIn atCopy i within)]
    unfold setupMemory prefixState Arm64.Memory.read8
    rw [local_frame]
    · exact entry.shaLoaded i within
    · intro a found
      rw [prefix_trace] at found
      exact entry.shaPrefixProtected i within a found
  have cpuEager : KeepsEager s.mem cpu.mem := by
    rw [resumeMemory]
    exact copy_after_eager layout copied s
  have admission := entry.sha cpu cpu_pc stack input output ret cpuPermission cpuEager shaLoaded
  have systemAtSHA := copiedSystem.trans shaSys
  have frameAtSHA := copyFramed.trans shaRam
  have shaEntry := admission.caller (sha_message message) input
  have ticks : plan.sha.length = callSteps (reseedMessage s).bytes.size := by
    rw [reseed_length]
    exact plan.shaTicks
  obtain ⟨afterSHA,childOut,shaInstructions,shaRun,_,shaView,shaResult,shaWrites,childSys,childRam,childPerm⟩ :=
    observedSHA_call shaEntry admission.fetchTail peer.memory systemAtSHA cpuPermission frameAtSHA atSha plan.sha ticks
  have live : WrapperLoaded which base cpu.mem := resumeMemory.symm ▸ loaded
  have exec := (sameExec cpuPermission _ _).trans entry.geometry.executable
  have saved : ∀ slot ∈ saveLocations, cpu.mem.read64 (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1 :=
    fun slot member => resumeMemory.symm ▸ slots slot member
  have afterPermission : SamePermission s childOut := fun a => (cpuPermission a).trans (childPerm a)
  let ready := prepareRestore (entry.restore _ admission stack output) live exec shaResult shaWrites stack ret saved
  have restorePath := restoreSites_path (ready.stack.symm ▸ frame_aligned entry.geometry.frame)
    ready.readSlots ready.code ready.execute entry.geometry.fit entry.geometry.aligned ready.atRestore
  obtain ⟨final,restoreRun,finalView,lastSys,lastRam⟩ := restorePath.observe_peer peer.memory shaView
    (systemAtSHA.trans childSys) afterPermission (frameAtSHA.trans childRam) plan.restore plan.restoreTicks
  obtain ⟨returned,stackRestored,registers,memory⟩ :=
    restore_abi s childOut ready.stack entry.returnEven ready.values
  have digest := shaResult.digest
  rw [output] at digest
  have physical := (physicalDigest_view finalView footprint.keyObserved).trans (memory.symm ▸ digest)
  have beforeShape : observeLocal s prefixSites = insertLocalFetches base prefixSites (prefixData s) := by
    rw [(prefixSites_path entry.geometry).1.observations,prefix_trace]
  have copyShape : events.flatMap nativeCopyObservation = publicCopyTrace which base s := by
    obtain ⟨dst,source,len,_⟩ := copy_registers_concrete atCopy
    unfold publicCopyTrace
    rw [actualCopyTrace copyAdmission copyRun,dst,source,len]
  have resumeShape : observeLocal (copyAfter layout copied s) resumeSites =
      insertLocalFetches base resumeSites [] := by
    rw [(resumeSites_path entry.geometry loaded stable pc).1.observations,
      resume_is_shaArgs, (arguments_trace _).2]
  have restoreShape : observeLocal childOut restoreSites = insertLocalFetches base restoreSites
      (saveLocations.map fun slot => Access.read (frame s + BitVec.ofNat 64 slot.2) .double) := by
    rw [restorePath.observations,restore_data,ready.stack]
  have outside (q : Addr) (apart : SeedApart layout p which base s q) :
      (run restoreOps childOut).mem.read8 q = s.mem.read8 q := by
    obtain ⟨low,dst⟩ := apart.hash cpu stack output
    rw [memory,Crypto.ARM64.Imported.read8_of_cell _ (shaWrites _ low dst),
      resumeMemory,protectedRead _ (apart.move copyIn atCopy)]
    unfold setupMemory prefixState Arm64.Memory.read8
    rw [local_frame]
    intro a found
    rw [prefix_trace] at found
    exact apart.setup a found
  exact ⟨final,run restoreOps childOut,_,.intro prefixRun copyJump copyScheduled (copyObservation_safe copyAdmission copyRun)
      localResume shaJump shaRun restoreRun,
    ⟨beforeShape,rfl,copyShape,resumeShape,rfl,⟨cpu,shaEntry,ret,stack,input,output,rfl⟩,restoreShape⟩,
    finalView,returned,stackRestored,registers,physical,
    (systemAtSHA.trans childSys).trans lastSys,(frameAtSHA.trans childRam).trans lastRam,
    (by unfold SamePermission; rw [memory]; exact afterPermission),
    init_registers copyAdmission copyRun atCopy shaResult,outside⟩

end Discv5.Init.RISCV64
