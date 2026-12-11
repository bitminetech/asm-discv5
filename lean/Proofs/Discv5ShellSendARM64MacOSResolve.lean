import Proofs.Discv5ShellSendARM64MacOSBindHelper

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 6500

def boundState (loader : Loader) (env : Environment) (s : State) (name : Import) (u : State) : State :=
  boundReturn s.pc loader env name (atBinder loader s (sharedHelper s.pc name u))

theorem incomingIndex (s u : State) (name : Import) :
    (sharedHelper s.pc name u).readReg64 (.gpr 16) = (bindIndex name).zeroExtend 64 := rfl

theorem binderSP (loader : Loader) (s u : State) :
    (atBinder loader s u).sp = (helperStack s).base := rfl

theorem binderLR (loader : Loader) (s u : State) (name : Import) :
    (atBinder loader s (sharedHelper s.pc name u)).readReg64 .lr = u.readReg64 .lr := rfl

private theorem cookieIndex (base : Address) (u : State) :
    (cookieReady base u).readReg64 (.gpr 16) = u.readReg64 (.gpr 16) := rfl

private theorem cookieValue (base : Address) (u : State) :
    (cookieReady base u).readReg64 (.gpr 17) = loaderCookie base := rfl

private theorem helperMemory (loader : Loader) (s u : State) :
    (atBinder loader s u).mem =
      (u.mem.write64 (helperStack s).base (u.readReg64 (.gpr 16))).write64
        ((helperStack s).base + 8#64) (loaderCookie s.pc) := by
  change (u.mem.write64 (helperStack s).base
    ((cookieReady s.pc u).readReg64 (.gpr 16))).write64
    ((helperStack s).base + 8#64) ((cookieReady s.pc u).readReg64 (.gpr 17)) = _
  rw [cookieIndex, cookieValue]

theorem binderMemory (loader : Loader) (s u : State) (name : Import) :
    (atBinder loader s (sharedHelper s.pc name u)).mem =
      (u.mem.write64 (helperStack s).base ((bindIndex name).zeroExtend 64)).write64
        ((helperStack s).base + 8#64) (loaderCookie s.pc) := by
  have index := incomingIndex s u name
  exact (helperMemory loader s (sharedHelper s.pc name u)).trans
    (congrArg (fun value => (u.mem.write64 (helperStack s).base value).write64
      ((helperStack s).base + 8#64) (loaderCookie s.pc)) index)

theorem boundSP (loader : Loader) (env : Environment) (s u : State) (name : Import) :
    (boundState loader env s name u).sp = (frame s).base := by
  unfold boundState boundReturn
  change (atBinder loader s (sharedHelper s.pc name u)).sp + 16#64 = _
  rw [binderSP]
  change s.sp - 208#64 + 16#64 = s.sp - 192#64
  bv_omega

private theorem helperHalves (e : Entry loader table socket action s) (i : Nat) (hi : i < 8) :
    ¬ Discv5.Zero.ARM64.Within ((helperStack s).base + 8#64) 8 ((helperStack s).base + BitVec.ofNat 64 i) := by
  have valid := e.valid (helperStack s) (by simp)
  intro ⟨j, hj, hEq⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hEq
  have numbers := congrArg BitVec.toNat hEq
  have lo : (helperStack s).base.toNat + i < 2^64 := by
    have h : (helperStack s).base.toNat + 16 ≤ 2^64 := valid
    omega
  have upp : (helperStack s).base.toNat + (8+j) < 2^64 := by
    have h : (helperStack s).base.toNat + 16 ≤ 2^64 := valid
    omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at numbers
  rw [Nat.mod_eq_of_lt (show 8+j < 2^64 by omega), Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt lo, Nat.mod_eq_of_lt upp] at numbers
  omega

def importTrace (loader : Loader) (s : State) (name : Import) : List Observation :=
  stubTrace s.pc name ++ match loader.binding name with
  | .resolved => []
  | .unresolved => helperTrace s.pc name ++ commonTrace s ++
      [.bind loader.binder name (bindIndex name) (helperStack s).base (lazySlot s.pc name)]

def importState (loader : Loader) (env : Environment) (s : State) (name : Import) (u : State) : State :=
  let installed := afterStub s.pc name (importTarget loader s.pc name) u
  match loader.binding name with
  | .resolved => installed
  | .unresolved => boundState loader env s name installed

private theorem assembledBindArguments (base stack : Address) (name : Import) (bind : State)
    (sp : bind.sp = stack) (ret : bind.readReg64 .lr = lazyResume base name)
    (read : bind.mem.canRead stack 16 = true)
    (low : bind.mem.read64 stack = (bindIndex name).zeroExtend 64)
    (high : bind.mem.read64 (stack + 8) = loaderCookie base)
    (write : bind.mem.canWrite (lazySlot base name) 8 = true) :
    BindArguments base name bind := by
  unfold BindArguments
  rw [sp]
  exact ⟨ret, read, low, high, write⟩

private theorem bindStackData {loader table socket act s} {after bind : State}
    (entry : Entry loader table socket act s) (name : Import)
    (backing : bind.mem = (after.mem.write64 (helperStack s).base ((bindIndex name).zeroExtend 64)).write64
      ((helperStack s).base + 8#64) (loaderCookie s.pc)) :
    bind.mem.read64 (helperStack s).base = (bindIndex name).zeroExtend 64 ∧
      bind.mem.read64 ((helperStack s).base + 8) = loaderCookie s.pc := by
  rw [backing]
  refine ⟨?_, read64_write64 _ _ _⟩
  rw [read64_write64_disjoint _ _ _ _ (helperHalves entry)]
  exact read64_write64 _ _ _

private theorem bindStackPerm {loader table socket act s bind}
    (entry : Entry loader table socket act s) (name : Import)
    (unresolved : loader.binding name = .unresolved) (mem : MemoryFrame loader s bind) :
    bind.mem.canRead (helperStack s).base 16 = true ∧ bind.mem.canWrite (lazySlot s.pc name) 8 = true := by
  refine ⟨mem.2.2 _ _ (entry.helperRead name unresolved), ?_⟩
  have grant : s.mem.canWrite (Region.mk (lazySlot s.pc name) 8).base
      (Region.mk (lazySlot s.pc name) 8).size = true := entry.slotWrite name unresolved
  simpa only [BitVec.add_zero] using write_permission mem grant (off := 0) (width := 8) (by change 8 ≤ 8; decide)

private theorem bindFrameOfMemory {loader s source target} (frame : MemoryFrame loader s source)
    (same : target.mem = source.mem) : MemoryFrame loader s target := by
  unfold MemoryFrame at *
  rw [same]
  exact frame

private theorem sharedMemory (s u : State) (name : Import) :
    (sharedHelper s.pc name u).mem = u.mem := rfl

private theorem savedMemory (loader : Loader) (s u : State) :
    (atBinder loader s u).mem = (helperSaved s u).mem := rfl

theorem binderArgs {loader table socket act s after} (entry : Entry loader table socket act s)
    (name : Import) (unresolved : loader.binding name = .unresolved)
    (stable : MemoryFrame loader s after) (lr : after.readReg64 .lr = lazyResume s.pc name) :
    BindArguments s.pc name (atBinder loader s (sharedHelper s.pc name after)) := by
  let shared := sharedHelper s.pc name after
  let bind := atBinder loader s shared
  have source : MemoryFrame loader s shared := bindFrameOfMemory stable (sharedMemory s after name)
  have mem : MemoryFrame loader s bind :=
    bindFrameOfMemory (helperFrame entry (u := shared) source name unresolved) (savedMemory loader s shared)
  have words := bindStackData (bind := bind) (after := after) entry name (binderMemory loader s after name)
  have permissions := bindStackPerm (bind := bind) entry name unresolved mem
  exact assembledBindArguments s.pc _ name bind (binderSP _ _ _)
    ((binderLR loader s after name).trans lr) permissions.1 words.1 words.2 permissions.2

theorem runBinder {loader table socket act s after} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState) (name : Import)
    (unresolved : loader.binding name = .unresolved)
    (stable : MemoryFrame loader s after) (live : after.status = .Running)
    (lr : after.readReg64 .lr = lazyResume s.pc name) :
    let bind := atBinder loader s (sharedHelper s.pc name after)
    Replay env loader s.pc (continuation s) phase bind
      [.bind loader.binder name (bindIndex name) (helperStack s).base (lazySlot s.pc name)] [] phase
      (boundState loader env s name after) := by
  let bind := atBinder loader s (sharedHelper s.pc name after)
  change Replay env loader s.pc (continuation s) phase bind _ [] phase _
  have outside : bind.pc ≠ continuation s := by
    change loader.binder ≠ continuation s
    intro eq
    have nodup := entry.distinctReturns
    simp [eq] at nodup
  have stack : bind.sp = (helperStack s).base := binderSP _ _ _
  have args := binderArgs entry name unresolved stable lr
  have transition : Replay env loader s.pc (continuation s) phase bind
      [.bind loader.binder name (bindIndex name) bind.sp (lazySlot s.pc name)] [] phase
      (boundState loader env s name after) :=
    Replay.bind name live outside rfl args (.done _ _)
  exact Eq.mp (congrArg (fun sp =>
    Replay env loader s.pc (continuation s) phase bind
      [.bind loader.binder name (bindIndex name) sp (lazySlot s.pc name)] [] phase
      (boundState loader env s name after)) stack) transition

theorem executeImport {loader table socket act s u} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState) (name : Import)
    (stable : MemoryFrame loader s u) (pc : u.pc = stubPC s.pc name) (live : u.status = .Running)
    (sp : u.sp = (frame s).base) (lr : u.readReg64 .lr = lazyResume s.pc name)
    (slot : u.mem.read64 (lazySlot s.pc name) = importTarget loader s.pc name) :
    Replay env loader s.pc (continuation s) phase u (importTrace loader s name) [] phase
      (importState loader env s name u) := by
  let after := afterStub s.pc name (importTarget loader s.pc name) u
  have stub := executeStub entry env phase name stable pc live slot
  unfold importTrace importState
  cases h : loader.binding name
  · have pcHelper : after.pc = helperPC s.pc name := by
      change importTarget loader s.pc name = _
      simp [importTarget, h, Binding.address]
    have afterMem : MemoryFrame loader s after := stable
    have helper := executeHelper entry env phase name afterMem pcHelper live
    let shared := sharedHelper s.pc name after
    have sharedMem : MemoryFrame loader s shared := stable
    have common := executeCommon entry env phase sharedMem name h (u := shared) rfl sp live
    exact stub.append (helper.append (common.append (runBinder entry env phase name h afterMem live lr)))
  · exact stub

end Discv5.ShellSend.ARM64.MacOS
