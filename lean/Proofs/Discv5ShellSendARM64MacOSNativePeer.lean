import Proofs.Discv5ShellSendARM64MacOSPeerEval
import Proofs.Discv5ShellCloseARM64MacOSLoader

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 write64_bytes wordBytes offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same canRead_same write32_bytes word32Bytes)
open Discv5.StoreBE.ARM64 (writeBytes_commute_patch)
open Discv5.ShellSend.ARM64.Windows (permPatch cellsPatch)

set_option maxRecDepth 7000

def resolveSlot (base : Address) (loader : Loader) (name : Import) (s : State) : State :=
  s.setMem (s.mem.write64 (lazySlot base name) (loader.api name))

theorem resolveIdempotent (base : Address) (loader : Loader) (name : Import) (s : State) :
    resolveSlot base loader name (resolveSlot base loader name s) = resolveSlot base loader name s := by
  unfold resolveSlot
  change s.setMem ((s.mem.write64 (lazySlot base name) (loader.api name)).write64
    (lazySlot base name) (loader.api name)) = _
  rw [Discv5.ShellClose.ARM64.MacOS.write64Idempotent]

theorem sameImportResolved (base : Address) (loader : Loader) (env : Environment) (name : Import) (s : State) :
    boundReturn base loader env name (resolveSlot base loader name s) = boundReturn base loader env name s := by
  unfold boundReturn resolveSlot
  have idempotent := Discv5.ShellClose.ARM64.MacOS.write64Idempotent s.mem (lazySlot base name) (loader.api name)
  rw [show (s.setMem (s.mem.write64 (lazySlot base name) (loader.api name))).mem =
    s.mem.write64 (lazySlot base name) (loader.api name) by rfl, idempotent]
  rfl

theorem boundArgumentsAfterResolution {loader table socket act s u}
    (entry : Entry loader table socket act s) (name : Import)
    (stack : u.sp = (helperStack s).base) (before : BindArguments s.pc name u) :
    BindArguments s.pc name (resolveSlot s.pc loader name u) := by
  let r : Region := ⟨lazySlot s.pc name, 8⟩
  have member : r ∈ loaderData s.pc := by cases name <;> simp [r, loaderData]
  have validSlot := entry.valid r (List.mem_append_left _ (List.mem_append_right _ member))
  have validStack := entry.valid (helperStack s) (by simp)
  have apart := entry.disjointWrites (helperStack s) (by simp) r
    (List.mem_append_left _ (List.mem_append_right _ member))
  have stable : ∀ i < 16, (resolveSlot s.pc loader name u).mem.cells (u.sp + BitVec.ofNat 64 i) =
      u.mem.cells (u.sp + BitVec.ofNat 64 i) := by
    intro i fit
    apply Discv5.Bucket.ARM64.write64_outside
    rintro ⟨j, smaller, eq⟩
    have sr := offset_in validStack (show i < (helperStack s).size from fit)
    have lr := offset_in validSlot (show j < r.size from smaller)
    rw [stack] at eq
    apply apart _ _ sr
    rw [eq]
    exact lr
  refine ⟨before.1, (canRead_same u.sp 16 stable).trans before.2.1,
    (read64_same u.sp (fun i fit => stable i (by omega))).trans before.2.2.1, ?_, ?_⟩
  · change (resolveSlot s.pc loader name u).mem.read64 (u.sp + 8#64) = _
    refine (read64_same _ ?_).trans before.2.2.2.1
    intro i fit
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 (8+i) = 8#64 + BitVec.ofNat 64 i from BitVec.ofNat_add ..]
    exact stable (8+i) (by omega)
  · have perms : ∀ a, (resolveSlot s.pc loader name u).mem.perm a = u.mem.perm a := by
      intro a
      unfold resolveSlot
      change (u.mem.write64 _ _).perm a = u.mem.perm a
      rw [write64_bytes, Discv5.Copy.ARM64.writeBytes_perm]
    have same (n : Nat) (a : Address) :
        (resolveSlot s.pc loader name u).mem.allPerm (fun p => p.w && !p.x) a n =
          u.mem.allPerm (fun p => p.w && !p.x) a n := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih => simp only [Memory.allPerm, perms, ih]
    exact (same 8 (lazySlot s.pc name)).trans before.2.2.2.2

theorem bindRace {loader table socket act s u} (entry : Entry loader table socket act s)
    (env : Environment) (name : Import) (phase : ErrorState) (running : u.status = .Running)
    (away : u.pc ≠ continuation s) (target : u.pc = loader.binder)
    (stack : u.sp = (helperStack s).base) (args : BindArguments s.pc name u) :
    Replay env loader s.pc (continuation s) phase (resolveSlot s.pc loader name u)
      [.bind u.pc name (bindIndex name) u.sp (lazySlot s.pc name)] [] phase
      (boundReturn s.pc loader env name u) := by
  rw [← sameImportResolved s.pc loader env name u]
  exact .bind name running away target (boundArgumentsAfterResolution entry name stack args) (.done _ _)

theorem resolvedSample (base : Address) (loader : Loader) (name : Import) (u : State)
    (readable : u.mem.canRead (lazySlot base name) 8 = true) :
    let current := resolveSlot base loader name (stubPage base name u)
    (program base).evalInst (stubInstructions name)[1]! current =
      ((current.writeReg64 (.gpr 16) (loader.api name)).setPC (sitePC (stubPC base name) 2)) := by
  let current := resolveSlot base loader name (stubPage base name u)
  have address : current.readReg64 (.gpr 16) + slotOffset name = lazySlot base name := by
    rfl
  have permit : current.mem.canRead (current.readReg64 (.gpr 16) + slotOffset name) 8 = true := by
    rw [address]
    exact word_readable _ _ _ _ _ readable
  change (program base).evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (slotOffset name))) current = _
  have effect : (program base).evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (slotOffset name))) current =
      (current.writeReg64 (.gpr 16) (current.mem.read64 (current.readReg64 (.gpr 16) + slotOffset name))).advancePC :=
    Discv5.IPLAN.ARM64.ldr64_effect base current 16 16 (slotOffset name) permit
  rw [effect, address]
  have got : current.mem.read64 (lazySlot base name) = loader.api name := read64_write64 _ _ _
  rw [got]
  change (current.writeReg64 (.gpr 16) (loader.api name)).setPC
    (sitePC (stubPC base name) 1 + 4#64) = _
  rw [show sitePC (stubPC base name) 1 + 4#64 = sitePC (stubPC base name) 2 from Discv5.ShellSockaddr.ARM64.site_advance _ _]

private theorem readBytesPatch (m : Memory) (first a : Address) (b : BitVec 8) (n : Nat)
    (apart : ∀ i < n, first + BitVec.ofNat 64 i ≠ a) :
    readBytes (m.write8 a b) first n = readBytes m first n := by
  apply List.map_congr_left
  intro i hi
  simp only [Memory.read8, cellsPatch m a first b n apart i (List.mem_range.mp hi)]

theorem transferredPatch (c : Completion) (s : State) (a : Address) (b : BitVec 8)
    (payload : ∀ i < (arguments s).payloadLength.toNat, (arguments s).payloadAddress + BitVec.ofNat 64 i ≠ a)
    (destination : ∀ i < (arguments s).destinationLength.toNat,
      (arguments s).destinationAddress + BitVec.ofNat 64 i ≠ a) :
    transferred c (patch s a b) = transferred c s := by
  change SendEffect.mk (arguments s)
      (readBytes (s.mem.write8 a b) (arguments s).payloadAddress (arguments s).payloadLength.toNat)
      (readBytes (s.mem.write8 a b) (arguments s).destinationAddress (arguments s).destinationLength.toNat) c = _
  rw [readBytesPatch _ _ _ _ _ payload, readBytesPatch _ _ _ _ _ destination]
  rfl

theorem sendReturnPatch (loader : Loader) (env : Environment) (s : State) (a : Address) (b : BitVec 8)
    (tls : ∀ i < 4, loader.threadErrno + BitVec.ofNat 64 i ≠ a) :
    sendReturn loader env (patch s a b) = patch (sendReturn loader env s) a b := by
  unfold sendReturn
  split
  · rfl
  · rename_i e _
    have same : (s.mem.write8 a b).write32 loader.threadErrno e.toBitVec =
        (s.mem.write32 loader.threadErrno e.toBitVec).write8 a b := by
      rw [write32_bytes, write32_bytes]
      exact writeBytes_commute_patch _ _ _ _ _ (fun i fit => (tls i fit).symm)
    change (env.sendClobber.return (reply env.completion) s).setMem
      ((s.mem.write8 a b).write32 loader.threadErrno e.toBitVec) = _
    rw [same]
    rfl

theorem boundReturnPatch (base : Address) (loader : Loader) (env : Environment) (name : Import)
    (s : State) (a : Address) (b : BitVec 8) (slot : ∀ i < 8, lazySlot base name + BitVec.ofNat 64 i ≠ a) :
    boundReturn base loader env name (patch s a b) = patch (boundReturn base loader env name s) a b := by
  have same : (s.mem.write8 a b).write64 (lazySlot base name) (loader.api name) =
      (s.mem.write64 (lazySlot base name) (loader.api name)).write8 a b := by
    rw [write64_bytes, write64_bytes]
    exact writeBytes_commute_patch _ _ _ _ _ (fun i fit => (slot i fit).symm)
  unfold boundReturn patch
  simp only [State.setMem]
  rw [same]

theorem bindArgumentsPatch {base : Address} {name : Import} {s : State} {a : Address} (b : BitVec 8)
    (args : BindArguments base name s) (stack : ∀ i < 16, s.sp + BitVec.ofNat 64 i ≠ a) :
    BindArguments base name (patch s a b) := by
  have first := cellsPatch s.mem a s.sp b 8 (fun i hi => stack i (by omega))
  have second := cellsPatch s.mem a (s.sp + 8#64) b 8 (fun i hi => by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 (8+i) = 8#64 + BitVec.ofNat 64 i from BitVec.ofNat_add ..]
    exact stack (8+i) (by omega))
  exact ⟨args.1, (canRead_same s.sp 16 (cellsPatch s.mem a s.sp b 16 stack)).trans args.2.1,
    (read64_same _ first).trans args.2.2.1, (read64_same _ second).trans args.2.2.2.1,
    (permPatch s.mem a (lazySlot base name) b (fun p => p.w && !p.x) 8).trans args.2.2.2.2⟩

end Discv5.ShellSend.ARM64.MacOS
