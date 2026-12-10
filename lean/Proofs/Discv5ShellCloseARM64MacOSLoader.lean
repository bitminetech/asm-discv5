import Proofs.Discv5ShellCloseARM64MacOSConcurrent

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Binding Completion Resolve)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Bucket.ARM64 (write64_bytes wordBytes offset_in)
open Discv5.StoreBE.ARM64 (writeBytes_commute_patch)
open Discv5.ENREndpoint.ARM64 (canRead_same read64_same)

set_option maxRecDepth 7000

private theorem write8Idempotent (m : Memory) (a : Address) (b : BitVec 8) :
    (m.write8 a b).write8 a b = m.write8 a b := by
  ext p
  by_cases same : p = a
  · subst p
    cases h : m.cells a with
    | none => simp [Memory.write8, Memory.rawPerm, h]
    | some pair => obtain ⟨perm, value⟩ := pair; cases perm <;> simp [Memory.write8, Memory.rawPerm, h]
  · simp [Memory.write8, same]

private theorem writeBytesIdempotent (m : Memory) (a : Address) (bytes : List (BitVec 8))
    (fit : bytes.length < 2^64) :
    (m.writeBytes a bytes).writeBytes a bytes = m.writeBytes a bytes := by
  induction bytes generalizing m a with
  | nil => rfl
  | cons b tail ih =>
    have away (i : Nat) (inside : i < tail.length) : a ≠ a + 1#64 + BitVec.ofNat 64 i := by
      intro bad
      have same : 0#64 = BitVec.ofNat 64 (1+i) := by
        apply (BitVec.add_right_inj a).mp
        rw [BitVec.add_zero, BitVec.ofNat_add, ← BitVec.add_assoc]
        exact bad
      have word := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat] at word
      have bound : 1+i < 2^64 := by simp only [List.length_cons] at fit; omega
      rw [Nat.mod_eq_of_lt bound] at word
      omega
    simp only [Memory.writeBytes]
    rw [← writeBytes_commute_patch _ _ _ _ _ away, write8Idempotent]
    exact ih _ _ (by simp only [List.length_cons] at fit; omega)

theorem write64Idempotent (m : Memory) (a v : Address) :
    (m.write64 a v).write64 a v = m.write64 a v := by
  rw [write64_bytes, write64_bytes]
  exact writeBytesIdempotent m a (wordBytes v) (by change 8 < 2^64; decide)

def resolvedState (base api : Address) (u : State) : State :=
  u.setMem (u.mem.write64 (lazySlot base) api)

theorem resolvedSlot (base api : Address) (u : State) :
    (resolvedState base api u).mem.read64 (lazySlot base) = api := by
  unfold resolvedState
  exact Discv5.Bucket.ARM64.read64_write64 u.mem (lazySlot base) api

theorem resolver_idempotent (base api : Address) (u : State) :
    resolvedState base api (resolvedState base api u) = resolvedState base api u := by
  unfold resolvedState
  change u.setMem ((u.mem.write64 (lazySlot base) api).write64 (lazySlot base) api) = _
  rw [write64Idempotent]

theorem bind_peer_resolves_first (base api : Address) (regs : Registers) (u : State) :
    bindReturn base api regs (resolvedState base api u) = bindReturn base api regs u := by
  unfold bindReturn resolvedState
  have idempotent := write64Idempotent u.mem (lazySlot base) api
  change { bindReturn base api regs u with mem := (u.mem.write64 (lazySlot base) api).write64 (lazySlot base) api } =
    bindReturn base api regs u
  rw [idempotent]
  rfl

private theorem sampleFrom (base api : Address) (u : State)
    (addr : u.readReg64 (.gpr 16) + 0x30 = lazySlot base)
    (readable : u.mem.canRead (lazySlot base) 8 = true) :
    let v := resolvedState base api u
    ((program base).evalInst stubInstructions[1]! v).readReg64 (.gpr 16) = api := by
  let v := resolvedState base api u
  have exactAddress : v.readReg64 (.gpr 16) + 0x30 = lazySlot base := addr
  have permitted : v.mem.canRead (v.readReg64 (.gpr 16) + 0x30) 8 = true := by
    rw [exactAddress]
    exact (write64_writes u.mem (lazySlot base) api).2.2 _ _ readable
  have executes : (program base).evalInst stubInstructions[1]! v =
      (v.writeReg64 (.gpr 16) (v.mem.read64 (v.readReg64 (.gpr 16) + 0x30))).advancePC :=
    Discv5.IPLAN.ARM64.ldr64_effect base v 16 16 0x30 permitted
  change ((program base).evalInst stubInstructions[1]! v).readReg64 (.gpr 16) = _
  rw [executes, exactAddress]
  change v.mem.read64 (lazySlot base) = _
  exact resolvedSlot base api u

private theorem stubAddrFrom (s u : State) :
    (stubPageFrom s u).readReg64 (.gpr 16) + 0x30 = lazySlot s.pc := by
  change imagePage (stubPC s.pc) + 0xa000 + 0x30 = _
  rw [BitVec.add_assoc]
  rfl

theorem sample_resolved {loader : Loader} {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry loader owned table s) :
    let u := resolvedState s.pc loader.closeAPI (stubPage s)
    ((program s.pc).evalInst stubInstructions[1]! u).readReg64 (.gpr 16) = loader.closeAPI :=
  sampleFrom s.pc loader.closeAPI (stubPage s) (stubAddrFrom s (atStub s))
    (((congrArg (fun m => m.canRead (lazySlot s.pc) 8) (stubPage_mem s))).trans
      ((savedWrites s 4 (by decide)).2.2 _ _ entry.slotRead))

private theorem argsAfterSlot (base api : Address) (u : State) (original : BindArguments base u)
    (stable : ∀ n < 16, (resolvedState base api u).mem.cells (u.sp + BitVec.ofNat 64 n) =
      u.mem.cells (u.sp + BitVec.ofNat 64 n)) :
    BindArguments base (resolvedState base api u) := by
  have writes := write64_writes u.mem (lazySlot base) api
  refine ⟨original.1, (canRead_same u.sp 16 stable).trans original.2.1,
    (read64_same u.sp (fun i small => stable i (by omega))).trans original.2.2.1, ?_, ?_⟩
  · change (resolvedState base api u).mem.read64 (u.sp + 8#64) = _
    refine (read64_same (u.sp + 8#64) ?_).trans original.2.2.2.1
    intro i small
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 (8+i) = 8#64 + BitVec.ofNat 64 i from BitVec.ofNat_add ..]
    exact stable (8+i) (by omega)
  · exact (permissions_unchanged writes.2.1 _ _ _).trans original.2.2.2.2

theorem bind_arguments_survive_resolution {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (mode : loader.binding = .unresolved) :
    BindArguments s.pc (resolvedState s.pc loader.closeAPI (atBinder loader s)) := by
  let u := atBinder loader s
  apply argsAfterSlot _ _ u (helper_arguments entry mode)
  have stack : u.sp = (frame s).base := rfl
  have lazy := entry.stable ⟨lazySlot s.pc,8⟩ (by simp [loaderData])
  have writes := write64_writes u.mem (lazySlot s.pc) loader.closeAPI
  intro n bound
  apply writes.1
  intro r member hit
  simp only [List.mem_singleton] at member
  subst r
  obtain ⟨i,small,eq⟩ := hit
  have onStack : (frame s).Contains (u.sp + BitVec.ofNat 64 n) := by
    apply frameContains entry
    rw [stack]
    exact ⟨n, by omega, rfl⟩
  have atSlot := offset_in lazy.1 small
  rw [← eq] at atSlot
  exact lazy.2.1 _ atSlot onStack

private theorem raceStep (base stop : Address) (loader : Loader) (regs : Registers)
    (u : State) {c : Completion} (running : u.status = .Running)
    (outside : loader.binderAPI ≠ stop) (binder : u.pc = loader.binderAPI)
    (arguments : BindArguments base (resolvedState base loader.closeAPI u)) :
    Step base stop loader regs c (resolvedState base loader.closeAPI u)
      (bindEvent base u) (bindReturn base loader.closeAPI regs u) := by
  have one : Step base stop loader regs c (resolvedState base loader.closeAPI u)
      (bindEvent base u) (bindReturn base loader.closeAPI regs (resolvedState base loader.closeAPI u)) :=
    .bind running (fun eq => outside (binder.symm.trans eq)) binder arguments
  exact (congrArg (Step base stop loader regs c (resolvedState base loader.closeAPI u) (bindEvent base u))
    (bind_peer_resolves_first base loader.closeAPI regs u)).mp one

theorem lazyRace {loader : Loader} {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry loader owned table s) (mode : loader.binding = .unresolved)
    (regs : Registers) (c : Completion) :
    Step s.pc (continuation s) loader regs c (resolvedState s.pc loader.closeAPI (atBinder loader s))
      (bindEvent s.pc (atBinder loader s)) (bindReturn s.pc loader.closeAPI regs (atBinder loader s)) := by
  have outside : loader.binderAPI ≠ continuation s := by
    have apart := entry.separateReturns
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    exact Ne.symm apart.1.2
  exact raceStep _ _ _ _ (atBinder loader s) entry.running outside rfl
    (bind_arguments_survive_resolution entry mode)

end Discv5.ShellClose.ARM64.MacOS
