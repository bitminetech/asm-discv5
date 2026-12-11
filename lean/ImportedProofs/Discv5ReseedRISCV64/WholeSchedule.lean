import ImportedProofs.Discv5ReseedRISCV64.NativeOutput
import ImportedProofs.Discv5ReseedRISCV64.PublicLocal
import ImportedProofs.Discv5ReseedRISCV64.ObservedSHA
import ImportedProofs.Discv5ReseedRISCV64.CopySchedule

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Entry outputBacking)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (memoryBytes32)

set_option maxRecDepth 28000
set_option maxHeartbeats 11000000

structure ReseedSchedule (layout : TranslatedMemory) (ordinary : Addr → Prop) where
  beforeCopy : List (Option (PeerWrite layout ordinary))
  copyJAL : Option (PeerWrite layout ordinary)
  copy : List (Option (PeerWrite layout ordinary))
  beforeSHA : List (Option (PeerWrite layout ordinary))
  shaJAL : Option (PeerWrite layout ordinary)
  sha : List (Option (PeerWrite layout ordinary))
  restore : List (Option (PeerWrite layout ordinary))
  beforeCopyTicks : beforeCopy.length = prefixSites.length
  copyTicks : copy.length = 226
  beforeSHATicks : beforeSHA.length = resumeSites.length
  shaTicks : sha.length = callSteps 64
  restoreTicks : restore.length = restoreSites.length

structure ReseedObservation where
  beforeCopy : List Access
  copyBranch : List Access
  copy : List Access
  beforeSHA : List Access
  shaBranch : List Access
  sha : List Access
  restore : List Access
  deriving DecidableEq

def ReseedObservation.events (trace : ReseedObservation) : List Access :=
  trace.beforeCopy ++ trace.copyBranch ++ trace.copy ++ trace.beforeSHA ++ trace.shaBranch ++ trace.sha ++ trace.restore

def observeBranch (which : LinkedImage) (base : Addr) (child : Child) : List Access :=
  fetchGranules (base + BitVec.ofNat 64 (callSite which child).offset) (callSite which child).encoding.width

def publicCopyTrace (which : LinkedImage) (base : Addr) (s : CPU) : List Access :=
  (Discv5.Copy.RISCV64.publicTrace (copyBase which base) 32 (copyOutput s) (s.reg 11)).flatMap nativeCopyObservation

structure ReseedTraceShape (which : LinkedImage) (base : Addr) (s : CPU)
    (trace : ReseedObservation) : Prop where
  prefixShape : trace.beforeCopy = insertLocalFetches base prefixSites (prefixData s)
  copyBranch : trace.copyBranch = observeBranch which base .copy
  copyShape : trace.copy = publicCopyTrace which base s
  resumeShape : trace.beforeSHA = insertLocalFetches base resumeSites []
  shaBranch : trace.shaBranch = observeBranch which base .sha
  shaShape : ∃ state, CallerEntry (shaBase which base) state (reseedMessage s) 88 ∧
    state.reg 1 = base + 90#64 ∧ state.reg 2 = frame s ∧ state.reg 10 = frame s + 112#64 ∧
    state.reg 11 = key s ∧ trace.sha = publicSHAObserve state (reseedMessage s).bytes.size
  restoreShape : trace.restore = insertLocalFetches base restoreSites
    (saveLocations.map fun slot => Access.read (frame s + BitVec.ofNat 64 slot.2) .double)

structure ReseedPeerEntry (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : CopyLayout)
    (which : LinkedImage) (base : Addr) (s : CPU) (m : RegisterMachine) : Prop where
  memory : PeerPlatform layout ordinary m s
  copyEntry : ∀ q, SystemRegistersAgree m q → RAMFrame ordinary m q →
    VirtualState layout q (copyEntered which base s) → Entry p (copyBase which base) q
  copyPeer : ∀ q, VirtualState layout q (copyEntered which base s) →
    ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p (copyBase which base) q peer

inductive ScheduledReseedRun (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (p : CopyLayout) (which : LinkedImage) (base : Addr) (schedule : ReseedSchedule layout ordinary) :
    RegisterMachine → ReseedObservation → RegisterMachine → Prop where
  | intro {m beforeCopy copyIn copyOut beforeSHA shaIn shaOut final}
      {beforeCopyTrace beforeSHATrace shaTrace restoreTrace : List Access}
      {copyEvents : List Discv5.Copy.RISCV64.Access} {shaInstructions : List instruction}
      (prefixRun : ObservedPeerLocalPath layout ordinary which base m schedule.beforeCopy
        prefixSites beforeCopyTrace beforeCopy)
      (copyBranch : ObservedPeerBranch layout ordinary which .copy base beforeCopy schedule.copyJAL copyIn)
      (copyRun : ScheduledCopyPath layout ordinary (copyBase which base) copyIn schedule.copy copyEvents copyOut)
      (copyAuthorized : ∀ a ∈ copyEvents.flatMap nativeCopyObservation,
        CopyObservationGranted p (copyBase which base) copyIn a)
      (resumeRun : ObservedPeerLocalPath layout ordinary which base copyOut schedule.beforeSHA
        resumeSites beforeSHATrace beforeSHA)
      (shaBranch : ObservedPeerBranch layout ordinary which .sha base beforeSHA schedule.shaJAL shaIn)
      (shaRun : ObservedPeerSHAPath layout ordinary (shaBase which base) shaIn schedule.sha
        shaInstructions shaTrace shaOut)
      (restoreRun : ObservedPeerLocalPath layout ordinary which base shaOut schedule.restore
        restoreSites restoreTrace final) :
      ScheduledReseedRun layout ordinary p which base schedule m
        ⟨beforeCopyTrace,observeBranch which base .copy,copyEvents.flatMap nativeCopyObservation,
          beforeSHATrace,observeBranch which base .sha,shaTrace,restoreTrace⟩ final

theorem applyHistory_view {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (history : List (Option (PeerWrite layout ordinary))) {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) : VirtualState layout (applyHistory history m) s := by
  induction history with
  | nil => exact view
  | cons peer prior ih => exact applyPeer_view ih peer

theorem applyHistory_system {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (history : List (Option (PeerWrite layout ordinary))) (m : RegisterMachine) :
    SystemRegistersAgree m (applyHistory history m) := by
  induction history with
  | nil => exact fun _ _ => rfl
  | cons peer prior ih => exact ih.trans (applyPeer_sys (applyHistory prior m) peer)

theorem applyHistory_frame {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (history : List (Option (PeerWrite layout ordinary))) (m : RegisterMachine) :
    RAMFrame ordinary m (applyHistory history m) := by
  induction history with
  | nil => exact RAMFrame.refl _ _
  | cons peer prior ih => exact ih.trans (applyPeer_frame (applyHistory prior m) peer)

theorem scheduledBeforeCopy {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : CopyLayout} {which : LinkedImage} {base : Addr} {s : CPU} {m : RegisterMachine}
    (entry : ReseedEntry layout p which base s m) (peer : ReseedPeerEntry layout ordinary p which base s m)
    (plan : ReseedSchedule layout ordinary) :
    ∃ before after,
      ObservedPeerLocalPath layout ordinary which base m plan.beforeCopy prefixSites (observeLocal s prefixSites) before ∧
      ObservedPeerBranch layout ordinary which .copy base before plan.copyJAL after ∧
      VirtualState layout after (copyEntered which base s) ∧
      SystemRegistersAgree m after ∧ RAMFrame ordinary m after := by
  obtain ⟨path,stop⟩ := prefixSites_path entry.geometry
  obtain ⟨before,ran,state,system,ram⟩ := path.observe_peer peer.memory entry.initial
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) plan.beforeCopy plan.beforeCopyTicks
  have pos : (prefixState s).pc = base + BitVec.ofNat 64 (callSite which .copy).offset := by
    cases which <;> exact stop
  have loaded := prefix_loaded entry.geometry
  have permissions := prefix_permissions_unchanged s
  have exec := (sameExec permissions _ _).trans entry.geometry.executable
  obtain ⟨even,fetch⟩ := localFetchPermissions (call_site_linked which .copy).1 pos
    entry.geometry.fit entry.geometry.aligned loaded exec
  obtain ⟨after,jumped,atCopy,callSystem,callFrame⟩ := enterChild_peer peer.memory
    which .copy base pos loaded state system permissions ram fetch even entry.copy.copyAligned plan.copyJAL
  exact ⟨before,after,ran,jumped,atCopy,system.trans callSystem,ram.trans callFrame⟩

theorem scheduledBeforeSHA {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : CopyLayout} {which : LinkedImage} {base : Addr} {s afterCopy : CPU} {m copied : RegisterMachine}
    (entry : ReseedEntry layout p which base s m) (peer : ReseedPeerEntry layout ordinary p which base s m)
    (plan : ReseedSchedule layout ordinary)
    (projection : VirtualState layout copied afterCopy) (sys : SystemRegistersAgree m copied)
    (frame : RAMFrame ordinary m copied) (loaded : WrapperLoaded which base afterCopy.mem)
    (stable : SamePermission s afterCopy) (pc : afterCopy.pc = base + 80#64) :
    ∃ before after,
      ObservedPeerLocalPath layout ordinary which base copied plan.beforeSHA resumeSites
        (observeLocal afterCopy resumeSites) before ∧
      ObservedPeerBranch layout ordinary which .sha base before plan.shaJAL after ∧
      VirtualState layout after (shaEntered which base afterCopy) ∧
      SystemRegistersAgree copied after ∧ RAMFrame ordinary copied after := by
  obtain ⟨path,stop⟩ := resumeSites_path entry.geometry loaded stable pc
  obtain ⟨before,ran,state,system,ram⟩ := path.observe_peer peer.memory projection sys stable frame
    plan.beforeSHA plan.beforeSHATicks
  have pos : (resumeState afterCopy).pc = base + BitVec.ofNat 64 (callSite which .sha).offset := by
    cases which <;> exact stop
  have memory := resumed_memory afterCopy
  have loadResumed : WrapperLoaded which base (resumeState afterCopy).mem := memory.symm ▸ loaded
  have still : SamePermission s (resumeState afterCopy) := by
    intro p
    rw [memory]
    exact stable p
  have exec := (sameExec still _ _).trans entry.geometry.executable
  obtain ⟨even,fetch⟩ := localFetchPermissions (call_site_linked which .sha).1 pos
    entry.geometry.fit entry.geometry.aligned loadResumed exec
  obtain ⟨after,jumped,atSHA,callSys,callFrame⟩ := enterChild_peer peer.memory which .sha base pos
    loadResumed state (sys.trans system) still (frame.trans ram) fetch even entry.shaEven plan.shaJAL
  exact ⟨before,after,ran,jumped,atSHA,system.trans callSys,ram.trans callFrame⟩

attribute [local irreducible] copyAfter prefixState shaEntered setupMemory

theorem nativeReseed_scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : CopyLayout} {which : LinkedImage} {base : Addr} {s : CPU} {m : RegisterMachine}
    (entry : ReseedEntry layout p which base s m)
    (peer : ReseedPeerEntry layout ordinary p which base s m) (plan : ReseedSchedule layout ordinary)
    (footprint : ReseedFootprint layout s) :
    ∃ final out observations,
      ScheduledReseedRun layout ordinary p which base plan m observations final ∧
      ReseedTraceShape which base s observations ∧ VirtualState layout final out ∧ out.pc = s.reg 1 ∧ out.reg 2 = s.reg 2 ∧
      (∀ slot ∈ saveLocations, slot.1 ≠ 0 → out.reg slot.1 = s.reg slot.1) ∧
      physicalDigest layout (key s) final = (reseedReference s).map UInt8.toBitVec ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final := by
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
  have admit := entry.sha cpu cpu_pc stack input output ret cpuPermission cpuEager shaLoaded
  have systemAtSHA := copiedSystem.trans shaSys
  have frameAtSHA := copyFramed.trans shaRam
  have shaEntry := admit.caller (sha_message message) input
  have ticks : plan.sha.length = callSteps (reseedMessage s).bytes.size := by
    rw [reseed_length]
    exact plan.shaTicks
  obtain ⟨afterSHA,childOut,shaInstructions,shaRun,_,shaView,shaResult,shaWrites,childSys,childRam,childPerm⟩ :=
    observedSHA_call shaEntry admit.fetchTail peer.memory systemAtSHA cpuPermission frameAtSHA atSha plan.sha ticks
  have live : WrapperLoaded which base cpu.mem := resumeMemory.symm ▸ loaded
  have exec := (sameExec cpuPermission _ _).trans entry.geometry.executable
  have saved : ∀ slot ∈ saveLocations, cpu.mem.read64 (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1 :=
    fun slot member => resumeMemory.symm ▸ slots slot member
  have afterPermission : SamePermission s childOut := fun a => (cpuPermission a).trans (childPerm a)
  let ready := prepareRestore (entry.restore _ admit stack output) live exec shaResult shaWrites stack ret saved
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
  exact ⟨final,run restoreOps childOut,_,.intro prefixRun copyJump copyScheduled (copyObservation_safe copyAdmission copyRun)
      localResume shaJump shaRun restoreRun,
    ⟨beforeShape,rfl,copyShape,resumeShape,rfl,⟨cpu,shaEntry,ret,stack,input,output,rfl⟩,restoreShape⟩,
    finalView,returned,stackRestored,registers,physical,
    (systemAtSHA.trans childSys).trans lastSys,(frameAtSHA.trans childRam).trans lastRam⟩

end Discv5.Reseed.RISCV64
