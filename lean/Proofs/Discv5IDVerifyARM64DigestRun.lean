import Proofs.Discv5IDVerifyARM64PublicHash

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open AES128GHASH.RV64 (octets)

private theorem writeSizedReadable (m : Memory) (width : MemWidth) (a value p : BitVec 64) (n : Nat)
    (read : m.canRead p n = true) : (m.writeSized width a value).canRead p n = true := by
  cases width <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64] <;>
    repeat' apply canRead_write8
  all_goals exact read

private theorem hashOperationRead {op : Instr} (allowed : Discv5.Hash.ARM64.WrapperOperation op)
    (s : State) (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    (execInstWithSvc noSyscalls op s).mem.canRead p n = true := by
  have pure {i : Instr} (free : memoryFreeInstruction i = true) :
      (execInstWithSvc noSyscalls i s).mem.canRead p n = true := by
    have mem := congrArg State.mem (memory_free_setMem i free s s.mem)
    simp only [locality_setMem_self, locality_mem_setMem] at mem
    rwa [mem]
  cases allowed with
  | call _ => exact read
  | permitted allowed =>
    cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed
    all_goals try exact read
    all_goals try exact pure rfl
    all_goals simp only [execInstWithSvc, execLdr, execStr, execLdp, execStp]
    all_goals repeat' split
    all_goals try exact read
    all_goals simp only [mem_advance, locality_mem_writeReg64, locality_mem_setMem]
    all_goals repeat' apply writeSizedReadable
    all_goals exact read

private theorem hashPathRead {p : Program} {s t : State} {trace : List InstructionObservation}
    (run : Discv5.Hash.ARM64.FetchedPath p s trace t) (address : BitVec 64) (n : Nat)
    (read : s.mem.canRead address n = true) : t.mem.canRead address n = true := by
  induction run with
  | nil => exact read
  | step allowed _ _ _ ih => exact ih (hashOperationRead allowed _ address n read)

private theorem hashPathPerm {p : Program} {s t : State} {trace : List InstructionObservation}
    (run : Discv5.Hash.ARM64.FetchedPath p s trace t) (address : BitVec 64) :
    t.mem.perm address = s.mem.perm address := by
  induction run with
  | nil => rfl
  | step allowed _ _ _ ih =>
    cases allowed with
    | call _ => exact ih
    | permitted valid => exact ih.trans (permitted_preserves_permissions _ valid _ address)

set_option maxHeartbeats 2000000 in
theorem hashMemoryAccess {base copy sha keccak : BitVec 64} {calls : Discv5.Hash.ARM64.CallWords}
    {s t : State} {trace : Discv5.Hash.ARM64.CallTrace}
    (entry : Discv5.Hash.ARM64.Entry base copy sha keccak calls s)
    (done : Discv5.Hash.ARM64.Completed base copy sha keccak calls s t trace) :
    (∀ p, t.mem.perm p = s.mem.perm p) ∧
      (∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true) := by
  obtain ⟨copied, digest, entered, copyRun, dispatched, hashed, returned⟩ := done.observed
  have serial := done.result entry
  have started := entered.fetchedPath (Discv5.Hash.ARM64.copy_entry entry.raw).cursor.live.running
  have returnPath := returned.fetchedPath serial.result.running
  have hashPath := hashed.fetchedPath returnPath.live
  have dispatch := dispatched.fetchedPath hashPath.live
  have admitted := Discv5.Hash.ARM64.copy_entry entry.raw
  have copyPerm := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ admitted copyRun).2.2
  exact ⟨fun p => (hashPathPerm returnPath p).trans ((hashPathPerm hashPath p).trans
    ((hashPathPerm dispatch p).trans ((copyPerm p).trans (hashPathPerm started p)))),
    fun p n read => hashPathRead returnPath p n (hashPathRead hashPath p n
      (hashPathRead dispatch p n (copy_readable admitted copyRun p n (hashPathRead started p n read))))⟩

def readVector (m : Memory) (p : BitVec 64) (n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun i => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val))

def inputs (s : State) : Input :=
  ⟨readVector s.mem (s.readReg64 .x0) 33, readVector s.mem (s.readReg64 .x1) 63,
    readVector s.mem (s.readReg64 .x2) 1064, readVector s.mem (s.readReg64 .x3) 32⟩

theorem readVector_octets (m : Memory) (p : BitVec 64) (n : Nat) :
    (readVector m p n).toList = octets m p n := by
  apply List.ext_getElem
  · simp [octets]
  · intro i hi hj
    have fit : i < n := by simpa using hi
    rw [octets_getElem _ _ _ _ fit]
    simp [readVector]

private theorem readVector_extract (m : Memory) (p : BitVec 64) (n first last : Nat)
    (fit : last ≤ n) (ordered : first ≤ last) :
    ((⟨(readVector m p n).toArray⟩ : ByteArray).extract first last).data.toList =
      octets m (p + BitVec.ofNat 64 first) (last - first) := by
  apply List.ext_getElem
  · simp [octets]
    omega
  · intro i hi hj
    have fits : i < last - first := by simpa [octets] using hj
    rw [octets_getElem _ _ _ _ fits]
    simp [readVector, BitVec.ofNat_add, BitVec.add_assoc]

theorem inputs_ephemeral (s : State) :
    (inputs s).ephemeralKey.data.toList = octets s.mem (s.readReg64 .x2 + 160#64) 33 :=
  readVector_extract _ _ _ _ _ (by decide) (by decide)

theorem inputs_signature (s : State) :
    (inputs s).signature.data.toList = octets s.mem (s.readReg64 .x2 + 96#64) 64 :=
  readVector_extract _ _ _ _ _ (by decide) (by decide)

theorem hashInput {initial s : State} (regs : HashRegisters initial s)
    (payload : octets s.mem (hashBuffer initial).base 155 =
      "discovery v5 identity proof".toUTF8.data.toList ++ octets initial.mem (initial.readReg64 .x1) 63 ++
        octets initial.mem (initial.readReg64 .x2 + 160#64) 33 ++ octets initial.mem (initial.readReg64 .x3) 32) :
    Discv5.Hash.ARM64.input s = (inputs initial).preimage := by
  have bytes : ∀ {x y : ByteArray}, x.data.toList = y.data.toList → x = y := by
    intro x y h
    cases x
    cases y
    congr
    exact Array.toList_inj.mp h
  apply bytes
  unfold Discv5.Hash.ARM64.input
  change (Discv5.Hash.ARM64.rawInput s.mem (s.readReg64 .x0) (Discv5.Hash.ARM64.count s)).data.toList = _
  rw [regs.source, regs.count, rawInput_octets, payload]
  simp only [Input.preimage, ByteArray.data_append, Array.toList_append, inputs_ephemeral]
  change "discovery v5 identity proof".toUTF8.data.toList ++ octets initial.mem (initial.readReg64 .x1) 63 ++
      octets initial.mem (initial.readReg64 .x2 + 160#64) 33 ++ octets initial.mem (initial.readReg64 .x3) 32 =
    "discovery v5 identity proof".toUTF8.data.toList ++
      (readVector initial.mem (initial.readReg64 .x1) 63).toList ++
      octets initial.mem (initial.readReg64 .x2 + 160#64) 33 ++
      (readVector initial.mem (initial.readReg64 .x3) 32).toList
  rw [readVector_octets, readVector_octets]

structure Hashed (initial out : State) : Prop where
  live : out.status = .Running
  pc : out.pc = initial.pc + 0x80#64
  sp : out.sp = initial.sp - 288#64
  key : out.readReg64 .x19 = initial.readReg64 .x0
  header : out.readReg64 .x20 = initial.readReg64 .x2
  output : out.readReg64 .x24 = initial.readReg64 .x4
  digest : memoryBytes32 out.mem (digestBuffer initial).base = (inputs initial).digest.map UInt8.toBitVec
  savedCells : ∀ p, (saved initial).Contains p → out.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem initial 96).cells p
  outside : ∀ p, ¬ (stack initial).Contains p → out.mem.cells p = initial.mem.cells p
  permissions : ∀ p, out.mem.perm p = initial.mem.perm p
  readable : ∀ p n, initial.mem.canRead p n = true → out.mem.canRead p n = true
  platform : SystemFrame initial out

theorem hashTrace {layout : LinkLayout} {base : BitVec 64} {s t : State}
    {scope : Crypto.Baseline.BorrowScope}
    {trace : Discv5.Hash.ARM64.CallTrace}
    (entry : Discv5.Hash.ARM64.Entry (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) s)
    (done : Discv5.Hash.ARM64.Completed (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) s t trace)
    (bound : trace.length ≤ n)
    (held : ∀ p, (Discv5.Hash.ARM64.wrapperScope (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) s).protected p → scope.protected p)
    (writes : ∀ p, (Discv5.Hash.ARM64.wrapperScope (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) s).exclusive p → scope.exclusive p) :
    BoundedTrace (program base layout) s t n scope := by
  obtain ⟨copied, digest, entered, copyRun, dispatched, hashed, returned⟩ := done.observed
  have serial := done.result entry
  have admitted := Discv5.Hash.ARM64.copy_entry entry.raw
  have started := entered.fetchedPath admitted.cursor.live.running
  have returnPath := returned.fetchedPath serial.result.running
  have hashPath := hashed.fetchedPath returnPath.live
  have dispatch := dispatched.fetchedPath hashPath.live
  have enter := hash_fetched_trace (base := base) (layout := layout) started
  obtain ⟨copyEvents, copyPath, same⟩ := copy_fetched_trace (base := base) (layout := layout) admitted copyRun
  have len := congrArg List.length same
  simp only [List.length_map] at len
  let events := trace.entered ++ copyEvents ++ trace.dispatched ++ trace.digest ++ trace.returned
  have path := ((((enter.append copyPath).append (hash_fetched_trace dispatch)).append
    (hash_fetched_trace hashPath)).append (hash_fetched_trace returnPath))
  refine ⟨events, path, ?_, ?_⟩
  · simp only [events, List.length_append, len]
    unfold Discv5.Hash.ARM64.CallTrace.length at bound
    exact bound
  · intro e h
    have found := List.mem_map_of_mem (f := observedAccessEvent) h
    have mapped : events.map observedAccessEvent = trace.accesses := by
      simp only [events, Discv5.Hash.ARM64.CallTrace.accesses, List.map_append, same]
    rw [mapped] at found
    have grant := Discv5.Hash.ARM64.memory_accesses entry done _ found
    exact ⟨fun p hp => held p (grant.1 p hp), fun p hp => writes p (grant.2.1 p hp),
      grant.2.2.1, grant.2.2.2⟩

def hashInstructionBound : Nat := 13323

structure HashExecution (layout : LinkLayout) (initial child out : State)
    (trace : Discv5.Hash.ARM64.CallTrace) : Prop where
  entry : Discv5.Hash.ARM64.Entry (hashAddress initial.pc) (copyAddress initial.pc)
    (hashShaAddress layout initial.pc) (hashKeccakAddress layout initial.pc) (hashCalls layout) child
  result : Discv5.Hash.ARM64.Completed (hashAddress initial.pc) (copyAddress initial.pc)
    (hashShaAddress layout initial.pc) (hashKeccakAddress layout initial.pc) (hashCalls layout) child out trace

set_option maxHeartbeats 2000000 in
theorem hashRun {layout : LinkLayout} {initial child : State}
    (entry : CallerEntry layout initial) (images : DigestLinked layout initial)
    (body : Body initial child) (regs : HashRegisters initial child)
    (payload : Discv5.Hash.ARM64.input child = (inputs initial).preimage) :
    ∃ out, BoundedTrace (program initial.pc layout) child out hashInstructionBound (callScope layout initial) ∧ Hashed initial out ∧
      ∃ trace, HashExecution layout initial child out trace := by
  have admitted := hashEntry entry images body regs
  obtain ⟨out, trace, done, running, _, estimated⟩ :=
    _root_.ARM64.discv5_hash.equal.termination _ _ _ _ _ _ admitted
  obtain ⟨location, abi, _, digest⟩ := hash_completion (inputs initial) admitted done regs.selector payload
  have safe := (_root_.ARM64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ admitted done).2
  obtain ⟨perms, reads⟩ := hashMemoryAccess admitted done
  have after (reg : Fin 13) : nonvolatile out reg = nonvolatile child reg := congrFun abi.nonvolatile reg
  have platform : SystemFrame child out := by
    refine ⟨?_, abi.vectors, abi.fpsr, abi.threadPointer⟩
    intro reg keep
    have eq : reg = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
    subst reg
    exact after ⟨0, by decide⟩
  have k : out.readReg64 .x19 = child.readReg64 .x19 := after ⟨1, by decide⟩
  have h : out.readReg64 .x20 = child.readReg64 .x20 := after ⟨2, by decide⟩
  have o : out.readReg64 .x24 = child.readReg64 .x24 := after ⟨6, by decide⟩
  have bounds := entry.stackGrant.toReadable.valid
  have owned : Discv5.Hash.ARM64.stackOwned child = regionSlice (stack initial) 1008 848 :=
    (hash_stack_start regs).trans (hashStack_slice initial)
  have written : Discv5.Hash.ARM64.digestRegion child = regionSlice (stack initial) 2016 32 := by
    unfold Discv5.Hash.ARM64.digestRegion
    rw [regs.destination]
    exact digestWindow initial
  have saves p (hp : (saved initial).Contains p) :
      out.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem initial 96).cells p := by
    apply (safe p _ _).trans (body.savedCells p hp)
    · intro beneath
      rw [owned] at beneath
      have apart := Crypto.HMACSHA256.regionSlices_disjoint _ 1008 848 2048 96 bounds
        (by decide) (by change 2048 + 96 ≤ 2144; decide)
      exact apart p ⟨beneath, savedWindow initial ▸ hp⟩
    · intro hashed
      rw [written] at hashed
      have apart := Crypto.HMACSHA256.regionSlices_disjoint _ 2016 32 2048 96 bounds
        (by decide) (by change 2048 + 96 ≤ 2144; decide)
      exact apart p ⟨hashed, savedWindow initial ▸ hp⟩
  have bounded : trace.length ≤ hashInstructionBound := by
    unfold Discv5.Hash.ARM64.instructionBound Discv5.Hash.ARM64.digestBound at estimated
    rw [regs.selector, regs.count] at estimated
    exact estimated
  have held p (hp : (Discv5.Hash.ARM64.wrapperScope (hashAddress initial.pc) (copyAddress initial.pc)
      (hashShaAddress layout initial.pc) (hashKeccakAddress layout initial.pc) child).protected p) :
      (callScope layout initial).protected p := by
    rcases hp with (wrapper | copy | sha | keccak | source) | (scratch | digest)
    · exact .inl (.inr (.inr (.inl wrapper)))
    · exact .inl (.inr (.inl copy))
    · exact .inl (.inr (.inr (.inr (.inl sha))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl keccak)))))
    · have sourceShape : Discv5.Hash.ARM64.sourceRegion child =
          regionSlice (stack initial) 1856 155 := by
        unfold Discv5.Hash.ARM64.sourceRegion
        rw [regs.source, regs.count]
        have base : (hashBuffer initial).base = (regionSlice (stack initial) 1856 155).base := by
          change initial.sp - 288#64 = initial.sp - 2144#64 + 1856#64
          have same (p : BitVec 64) : p - 288#64 = p - 2144#64 + 1856#64 := by bv_decide
          exact same initial.sp
        rw [base]
        rfl
      exact .inr (.inl (regionSlice_inside _ 1856 155 bounds (by change 1856 + 155 ≤ 2144; decide)
        p (sourceShape ▸ source)))
    · exact .inr (.inl (regionSlice_inside _ 1008 848 bounds (by change 1008 + 848 ≤ 2144; decide)
        p (owned ▸ scratch)))
    · exact .inr (.inl (regionSlice_inside _ 2016 32 bounds (by change 2016 + 32 ≤ 2144; decide)
        p (written ▸ digest)))
  have writes p (hp : (Discv5.Hash.ARM64.wrapperScope (hashAddress initial.pc) (copyAddress initial.pc)
      (hashShaAddress layout initial.pc) (hashKeccakAddress layout initial.pc) child).exclusive p) :
      (callScope layout initial).exclusive p := by
    rcases hp with scratch | digest
    · exact .inl (regionSlice_inside _ 1008 848 bounds (by change 1008 + 848 ≤ 2144; decide)
        p (owned ▸ scratch))
    · exact .inl (regionSlice_inside _ 2016 32 bounds (by change 2016 + 32 ≤ 2144; decide)
        p (written ▸ digest))
  exact ⟨out, hashTrace admitted done bounded held writes, ⟨running, location.trans regs.link, abi.stack.trans body.sp,
    k.trans body.key, h.trans body.header, o.trans body.output, regs.destination ▸ digest, saves,
    (fun p outside => (safe p
      (fun hp => outside (regionSlice_inside _ 1008 848 bounds (by change 1008 + 848 ≤ 2144; decide)
        p (owned ▸ hp)))
      (fun hp => outside (regionSlice_inside _ 2016 32 bounds (by change 2016 + 32 ≤ 2144; decide)
        p (written ▸ hp)))).trans (body.outside entry p outside)),
    fun p => (perms p).trans (body.permissions p), fun p n read => reads p n (body.readable p n read), body.platform.trans platform⟩, trace, admitted, done⟩

theorem CallerEntry.hashPayload {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    (images : DigestLinked layout s) :
    ∃ out, BoundedTrace (program s.pc layout) s out (818 + 5 + hashInstructionBound) (callScope layout s) ∧ Hashed s out := by
  obtain ⟨copied, ran, body, pc, preimage, _⟩ := entry.copyPayload
  obtain ⟨branch, registers, childBody, _⟩ := prepareHash entry body pc
  obtain ⟨out, run, results, _⟩ := hashRun entry images childBody registers (hashInput registers preimage)
  exact ⟨out, (ran.append branch).append run, results⟩

end Discv5.IDVerify.ARM64
