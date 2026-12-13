import Proofs.Discv5ShellReceiveARM64WindowsPeer

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.ARM64.Linux
  (Apart patch patch_allPerm patch_readable patch_read32 patch_read64 patch_write64 apart_prefix apart_suffix)
open Discv5.ShellNow.ARM64.System
  (Loaded mainRegion importRegion slotRegion frameStart frameExtent Completion restoreMem
    epilogueState continuation execute trace_public)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem loaded_patch {s : State} {start peer : Address} {text : List (BitVec 32)}
    (loaded : Loaded text start s.mem) (away : Apart peer start (text.length * 4)) (byte : BitVec 8) :
    Loaded text start (patch s peer byte).mem := by
  intro slot
  obtain ⟨aligned, executable, word⟩ := loaded slot
  have apart := apart_suffix (off := 4 * slot.val) (k := 4) away (by have := slot.isLt; omega)
  refine ⟨aligned, (patch_allPerm _ _ _ _ _ _).trans executable, ?_⟩
  exact (patch_read32 _ peer _ byte apart).trans word

private theorem child_stack {api table socket deadline owner s peer}
    (entry : Entry api table socket deadline owner) (away : Peer api owner peer)
    (saved : s.sp = localBase owner) : Apart peer (frameStart .windows s) 80 := by
  have base : frameStart .windows s = (stack owner).base := by
    change s.sp - 64 - 16 = owner.sp - 304
    rw [saved, localBase]
    bv_decide
  have available := peer_region away (region := stack owner) (by simp [ownerWrites])
    (entry.regionsValid _ (by simp [ownerWrites]))
  rw [base]
  exact apart_prefix available (by change 80 ≤ 304; decide)

private theorem clock_entry_peer {api table socket deadline owner s peer}
    (entry : Entry api table socket deadline owner) (away : Peer api owner peer)
    (pc : s.pc = clockPC owner.pc) (saved : s.sp = localBase owner)
    (native : Discv5.ShellNow.ARM64.System.Entry .windows api.clock s)
    (byte : BitVec 8) : Discv5.ShellNow.ARM64.System.Entry .windows api.clock (patch s peer byte) := by
  have mapped : s.pc = (clockState owner).pc := pc
  have mainLinked : mainRegion .windows s ∈ linkedCode owner := by simp [mainRegion, mapped, linkedCode]
  have importLinked : importRegion .windows s ∈ linkedCode owner := by simp [importRegion, mapped, linkedCode]
  have slotLinked : slotRegion .windows s ∈ stableData owner := by simp [slotRegion, mapped, stableData]
  have main := peer_region away (region := mainRegion .windows s) (by simp [mainLinked]) native.mainValid
  have thunk := peer_region away (region := importRegion .windows s) (by simp [importLinked]) native.importValid
  have slot := peer_region away (region := slotRegion .windows s) (by simp [slotLinked]) native.slotValid
  have scratch := child_stack entry away saved
  exact { native with
    main := loaded_patch native.main main byte
    imported := loaded_patch native.imported thunk byte
    readSlot := (patch_readable _ _ _ _ _ slot).trans native.readSlot
    address := (patch_read64 _ _ _ _ slot).trans native.address
    apiExecutable := (patch_allPerm _ _ _ _ _ _).trans native.apiExecutable
    stackRead := (patch_readable _ _ _ _ _ scratch).trans native.stackRead
    stackWrite := (patch_allPerm _ _ _ _ _ _).trans native.stackWrite
    continuationExec := (patch_allPerm _ _ _ _ _ _).trans native.continuationExec }

private theorem completion_patch (c : Completion) (s : State) (peer : Address) (byte : BitVec 8)
    (apart : Apart peer (s.readReg64 .x0) 8) :
    c.stateFor .windows (patch s peer byte) = patch (c.stateFor .windows s) peer byte := by
  have put := patch_write64 s.mem peer (s.readReg64 .x0) byte c.value apart
  change (((c.state s).writeReg64 .x0 (c.scratch 0)).setMem
    ((s.mem.write8 peer byte).write64 (s.readReg64 .x0) c.value)) =
    (((c.state s).writeReg64 .x0 (c.scratch 0)).setMem
    ((s.mem.write64 (s.readReg64 .x0) c.value).write8 peer byte))
  rw [put]

private theorem clock_result_patch (api : Address) (c : Completion) (s : State)
    (peer : Address) (byte : BitVec 8) (scratch : Apart peer (frameStart .windows s) 80) :
    epilogueState .windows api c (patch s peer byte) =
      patch (epilogueState .windows api c s) peer byte := by
  have saved : Discv5.Bucket.ARM64.savedBytes (patch s peer byte) 4 =
      Discv5.Bucket.ARM64.savedBytes s 4 := rfl
  have saveApart : Apart peer (Discv5.ShellNow.ARM64.System.stack s) 64 := by
    have suffix :=  apart_suffix (off := 16) (k := 64) scratch (by decide)
    have equal : frameStart .windows s + BitVec.ofNat 64 16 =
        Discv5.ShellNow.ARM64.System.stack s := by
      change (s.sp - 64) - 16 + 16 = s.sp - 64
      bv_decide
    exact equal ▸ suffix
  have saveAlong : Discv5.ShellNow.ARM64.System.saved (patch s peer byte) 4 =
      patch (Discv5.ShellNow.ARM64.System.saved s 4) peer byte := by
    unfold Discv5.ShellNow.ARM64.System.saved
    rw [saved]
    have place := Discv5.StoreBE.ARM64.writeBytes_commute_patch s.mem
      (Discv5.ShellNow.ARM64.System.stack s) peer (Discv5.Bucket.ARM64.savedBytes s 4) byte
      (fun i fit => (saveApart i (by simpa [Discv5.Bucket.ARM64.savedBytes] using fit)).symm)
    have stored : (patch s peer byte).setMem ((patch s peer byte).mem.writeBytes
      (Discv5.ShellNow.ARM64.System.stack s) (Discv5.Bucket.ARM64.savedBytes s 4)) =
      patch (s.setMem (s.mem.writeBytes (Discv5.ShellNow.ARM64.System.stack s)
        (Discv5.Bucket.ARM64.savedBytes s 4))) peer byte := by
      change s.setMem ((s.mem.write8 peer byte).writeBytes
        (Discv5.ShellNow.ARM64.System.stack s) (Discv5.Bucket.ARM64.savedBytes s 4)) =
        s.setMem ((s.mem.writeBytes (Discv5.ShellNow.ARM64.System.stack s)
          (Discv5.Bucket.ARM64.savedBytes s 4)).write8 peer byte)
      rw [place]
    rw [show Discv5.ShellNow.ARM64.System.stack (patch s peer byte) =
      Discv5.ShellNow.ARM64.System.stack s from rfl, stored]
    rfl
  open Discv5.ShellNow.ARM64.System in
  have callAlong : importedCall .windows api (patch s peer byte) (atThunk .windows (patch s peer byte)) =
      patch (importedCall .windows api s (atThunk .windows s)) peer byte := by
    unfold importedCall addressLoaded pageLoaded atThunk callerReady winAllocated
    rw [saveAlong]
    rfl
  open Discv5.ShellNow.ARM64.System in
  have resumedAlong : resumed .windows api c (patch s peer byte) =
      patch (resumed .windows api c s) peer byte := by
    unfold resumed
    rw [callAlong]
    let caller := importedCall .windows api s (atThunk .windows s)
    have ptr : caller.readReg64 .x0 = frameStart .windows s := rfl
    exact completion_patch c caller peer byte (ptr.symm ▸ apart_prefix scratch (by decide))

  open Discv5.ShellNow.ARM64.System in
  unfold epilogueState summary
  rw [resumedAlong]
  rfl

theorem clock_child_patch {api table socket deadline owner s t peer trace}
    (entry : Entry api table socket deadline owner) (away : Peer api owner peer)
    (pc : s.pc = clockPC owner.pc) (saved : s.sp = localBase owner)
    (native : Discv5.ShellNow.ARM64.System.Entry .windows api.clock s)
    (c : Completion) (byte : BitVec 8)
    (run : Discv5.ShellNow.ARM64.System.Returned .windows s.pc api.clock (continuation s) c s trace t) :
    Discv5.ShellNow.ARM64.System.Entry .windows api.clock (patch s peer byte) ∧
    Discv5.ShellNow.ARM64.System.Returned .windows s.pc api.clock (continuation s) c (patch s peer byte) trace (patch t peer byte) := by
  have patched := clock_entry_peer entry away pc saved native byte
  obtain ⟨rfl, rfl⟩ := run.unique (execute c native)
  refine ⟨patched, ?_⟩
  have sameTrace := trace_public (target := .windows) (api := api.clock) (other := api.clock)
    (s := patch s peer byte) (u := s) ⟨rfl, rfl, rfl, rfl⟩
  have actual := execute c patched
  rw [sameTrace, clock_result_patch _ _ _ _ _ (child_stack entry away saved)] at actual
  exact actual

end Discv5.ShellReceive.ARM64.Windows
