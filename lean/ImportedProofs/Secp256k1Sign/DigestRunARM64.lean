import ImportedProofs.Secp256k1Sign.DigestARM64
import Proofs.Discv5IDVerifyARM64DigestRun

namespace Discv5.IDSign.ARM64
open Discv5.IDVerify.ARM64 (FetchedTrace BoundedTrace hashSetup hashCode hash_setup_effect
  hash_setup_platform rawInput_octets hashMemoryAccess readVector readVector_octets)
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000


open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open AES128GHASH.RV64 (octets)

def inputs (s : State) : Input :=
  ⟨readVector s.mem (s.readReg64 .x0) 32, readVector s.mem (s.readReg64 .x1) 63,
    readVector s.mem (s.readReg64 .x2) 33, readVector s.mem (s.readReg64 .x3) 32⟩

theorem inputs_ephemeral (s : State) :
    (inputs s).ephemeralKey.toArray.toList = octets s.mem (s.readReg64 .x2) 33 :=
  readVector_octets _ _ _

theorem hashInput {initial s : State} (regs : HashRegisters initial s)
    (payload : octets s.mem (hashBuffer initial).base 155 =
      "discovery v5 identity proof".toUTF8.data.toList ++ octets initial.mem (initial.readReg64 .x1) 63 ++
        octets initial.mem (initial.readReg64 .x2) 33 ++ octets initial.mem (initial.readReg64 .x3) 32) :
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
      octets initial.mem (initial.readReg64 .x2) 33 ++ octets initial.mem (initial.readReg64 .x3) 32 =
    "discovery v5 identity proof".toUTF8.data.toList ++
      (readVector initial.mem (initial.readReg64 .x1) 63).toList ++
      octets initial.mem (initial.readReg64 .x2) 33 ++
      (readVector initial.mem (initial.readReg64 .x3) 32).toList
  rw [readVector_octets, readVector_octets]

structure Hashed (initial out : State) : Prop where
  live : out.status = .Running
  pc : out.pc = initial.pc + 0x7c#64
  sp : out.sp = initial.sp - 288#64
  key : out.readReg64 .x19 = initial.readReg64 .x0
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
    ∃ out, BoundedTrace (program initial.pc layout) child out hashInstructionBound (prefixScope layout initial) ∧ Hashed initial out ∧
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
  have o : out.readReg64 .x24 = child.readReg64 .x24 := after ⟨6, by decide⟩
  have bounds := entry.stackGrant.toReadable.valid
  have owned : Discv5.Hash.ARM64.stackOwned child = regionSlice (stack initial) 1184 848 :=
    (hash_stack_start regs).trans (hashStack_slice initial)
  have written : Discv5.Hash.ARM64.digestRegion child = regionSlice (stack initial) 2192 32 := by
    unfold Discv5.Hash.ARM64.digestRegion
    rw [regs.destination]
    exact digestWindow initial
  have saves p (hp : (saved initial).Contains p) :
      out.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem initial 96).cells p := by
    apply (safe p _ _).trans (body.savedCells p hp)
    · intro beneath
      rw [owned] at beneath
      have apart := Crypto.HMACSHA256.regionSlices_disjoint _ 1184 848 2224 96 bounds
        (by decide) (by change 2224 + 96 ≤ 2320; decide)
      exact apart p ⟨beneath, savedWindow initial ▸ hp⟩
    · intro hashed
      rw [written] at hashed
      have apart := Crypto.HMACSHA256.regionSlices_disjoint _ 2192 32 2224 96 bounds
        (by decide) (by change 2224 + 96 ≤ 2320; decide)
      exact apart p ⟨hashed, savedWindow initial ▸ hp⟩
  have bounded : trace.length ≤ hashInstructionBound := by
    unfold Discv5.Hash.ARM64.instructionBound Discv5.Hash.ARM64.digestBound at estimated
    rw [regs.selector, regs.count] at estimated
    exact estimated
  have held p (hp : (Discv5.Hash.ARM64.wrapperScope (hashAddress initial.pc) (copyAddress initial.pc)
      (hashShaAddress layout initial.pc) (hashKeccakAddress layout initial.pc) child).protected p) :
      (prefixScope layout initial).protected p := by
    rcases hp with (wrapper | copy | sha | keccak | source) | (scratch | digest)
    · exact .inl (.inr (.inr (.inl wrapper)))
    · exact .inl (.inr (.inl copy))
    · exact .inl (.inr (.inr (.inr (.inl sha))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl keccak)))))
    · have sourceShape : Discv5.Hash.ARM64.sourceRegion child =
          regionSlice (stack initial) 2032 155 := by
        unfold Discv5.Hash.ARM64.sourceRegion
        rw [regs.source, regs.count]
        have base : (hashBuffer initial).base = (regionSlice (stack initial) 2032 155).base := by
          change initial.sp - 288#64 = initial.sp - 2320#64 + 2032#64
          have same (p : BitVec 64) : p - 288#64 = p - 2320#64 + 2032#64 := by bv_omega
          exact same initial.sp
        rw [base]
        rfl
      exact .inr (.inl (regionSlice_inside _ 2032 155 bounds (by change 2032 + 155 ≤ 2320; decide)
        p (sourceShape ▸ source)))
    · exact .inr (.inl (regionSlice_inside _ 1184 848 bounds (by change 1184 + 848 ≤ 2320; decide)
        p (owned ▸ scratch)))
    · exact .inr (.inl (regionSlice_inside _ 2192 32 bounds (by change 2192 + 32 ≤ 2320; decide)
        p (written ▸ digest)))
  have writes p (hp : (Discv5.Hash.ARM64.wrapperScope (hashAddress initial.pc) (copyAddress initial.pc)
      (hashShaAddress layout initial.pc) (hashKeccakAddress layout initial.pc) child).exclusive p) :
      (prefixScope layout initial).exclusive p := by
    rcases hp with scratch | digest
    · exact .inl (regionSlice_inside _ 1184 848 bounds (by change 1184 + 848 ≤ 2320; decide)
        p (owned ▸ scratch))
    · exact .inl (regionSlice_inside _ 2192 32 bounds (by change 2192 + 32 ≤ 2320; decide)
        p (written ▸ digest))
  exact ⟨out, hashTrace admitted done bounded held writes, ⟨running, location.trans regs.link, abi.stack.trans body.sp,
    k.trans body.key, o.trans body.output, regs.destination ▸ digest, saves,
    (fun p outside => (safe p
      (fun hp => outside (regionSlice_inside _ 1184 848 bounds (by change 1184 + 848 ≤ 2320; decide)
        p (owned ▸ hp)))
      (fun hp => outside (regionSlice_inside _ 2192 32 bounds (by change 2192 + 32 ≤ 2320; decide)
        p (written ▸ hp)))).trans (body.outside entry p outside)),
    fun p => (perms p).trans (body.permissions p), fun p n read => reads p n (body.readable p n read), body.platform.trans platform⟩, trace, admitted, done⟩

theorem CallerEntry.hashPayload {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    (images : DigestLinked layout s) :
    ∃ out, BoundedTrace (program s.pc layout) s out (817 + 5 + hashInstructionBound) (prefixScope layout s) ∧ Hashed s out := by
  obtain ⟨copied, ran, body, pc, preimage, _⟩ := entry.copyPayload
  obtain ⟨branch, registers, childBody, _⟩ := prepareHash entry body pc
  obtain ⟨out, run, results, _⟩ := hashRun entry images childBody registers (hashInput registers preimage)
  exact ⟨out, (ran.append branch).append run, results⟩

end Discv5.IDSign.ARM64
