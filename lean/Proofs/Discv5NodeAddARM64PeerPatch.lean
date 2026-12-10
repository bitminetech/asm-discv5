import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64FitsPolicy
import Proofs.Discv5NodeAddARM64Supported
import Proofs.Discv5CopyARM64Concurrency

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem patch_allPerm (m : Memory) (a p : Address) (b : BitVec 8)
    (test : Option Perm → Bool) (width : Nat) :
    (m.write8 a b).allPerm test p width = m.allPerm test p width := by
  induction width generalizing p with
  | zero => rfl
  | succ width ih => simp only [Memory.allPerm, Discv5.StoreBE.ARM64.write8_perm, ih]

theorem patch_fetch (base : Address) (s : State) (peer : Address) (byte : BitVec 8)
    (separate : ∀ j < 4, s.pc + BitVec.ofNat 64 j ≠ peer) :
    (program base).fetchMem (patch s peer byte).mem (patch s peer byte).pc =
      (program base).fetchMem s.mem s.pc := by
  have cell (j : Nat) (hj : j < 4) :
      (patch s peer byte).mem.cells (s.pc + BitVec.ofNat 64 j) = s.mem.cells (s.pc + BitVec.ofNat 64 j) :=
    by simp [patch, State.setMem, Memory.write8, separate j hj]
  have word : (patch s peer byte).mem.read32 s.pc = s.mem.read32 s.pc := by
    simp only [Memory.read32, Memory.read8]
    rw [cell 0 (by decide), cell 1 (by decide), cell 2 (by decide), cell 3 (by decide)]
  have executable : (patch s peer byte).mem.canExec s.pc 4 = s.mem.canExec s.pc 4 :=
    patch_allPerm s.mem peer s.pc byte (·.x) 4
  change (program base).fetchMem (patch s peer byte).mem s.pc = _
  simp only [Program.fetchMem, executable, word]

theorem patch_readable (m : Memory) (a p : Address) (b : BitVec 8) (width : Nat)
    (apart : ∀ i < width, p + BitVec.ofNat 64 i ≠ a) :
    (m.write8 a b).canRead p width = m.canRead p width := by
  change (m.writeBytes a [b]).canRead p width = _
  apply Discv5.Copy.ARM64.writeBytes_readable
  rintro q ⟨i, hi, rfl⟩ ⟨j, hj, equal⟩
  have zero : j = 0 := by simp at hj; omega
  subst j
  exact apart i hi (by simpa using equal)

theorem patch_read8 (m : Memory) (a p : Address) (b : BitVec 8) (apart : p ≠ a) :
    (m.write8 a b).read8 p = m.read8 p := by
  simp [Memory.read8, Memory.write8, apart]

theorem patch_read64 (m : Memory) (a p : Address) (b : BitVec 8)
    (apart : ∀ i < 8, p + BitVec.ofNat 64 i ≠ a) :
    (m.write8 a b).read64 p = m.read64 p := by
  simp only [Memory.read64]
  have h (i : Nat) (hi : i < 8) := patch_read8 m a (p + BitVec.ofNat 64 i) b (apart i hi)
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem patch_write64 (m : Memory) (a p : Address) (b : BitVec 8) (v : Address)
    (apart : ∀ i < 8, p + BitVec.ofNat 64 i ≠ a) :
    (m.write8 a b).write64 p v = (m.write64 p v).write8 a b := by
  let bytes := (List.range 8).map fun i => v.extractLsb' (8 * i) 8
  have arrange (m : Memory) : m.write64 p v = m.writeBytes p bytes := by
    simp [bytes, Memory.write64, Memory.writeBytes, List.range_succ_eq_map, BitVec.add_assoc]
  rw [arrange, arrange]
  apply Discv5.StoreBE.ARM64.writeBytes_commute_patch
  intro i hi
  exact (apart i (by simpa [bytes] using hi)).symm


@[simp] theorem patch_readReg64 (s : State) (a : Address) (b : BitVec 8) (r : Reg) :
    (patch s a b).readReg64 r = s.readReg64 r := by cases r <;> rfl

@[simp] theorem patch_readReg (s : State) (a : Address) (b : BitVec 8) (w : Width) (r : Reg) :
    (patch s a b).readReg w r = s.readReg w r := by cases w <;> simp [State.readReg, State.readReg32]

@[simp] theorem patch_writeReg64 (s : State) (a : Address) (b : BitVec 8) (r : Reg) (v : BitVec 64) :
    (patch s a b).writeReg64 r v = patch (s.writeReg64 r v) a b := by cases r <;> rfl

@[simp] theorem patch_writeReg (s : State) (a : Address) (b : BitVec 8) (w : Width) (r : Reg) (v : BitVec 64) :
    (patch s a b).writeReg w r v = patch (s.writeReg w r v) a b := by simp [State.writeReg]

@[simp] theorem patch_advance (s : State) (a : Address) (b : BitVec 8) :
    (patch s a b).advancePC = patch s.advancePC a b := rfl

@[simp] theorem patch_setPC (s : State) (a : Address) (b : BitVec 8) (pc : Address) :
    (patch s a b).setPC pc = patch (s.setPC pc) a b := rfl

@[simp] theorem patch_setPState (s : State) (a : Address) (b : BitVec 8) (p : PState) :
    (patch s a b).setPState p = patch (s.setPState p) a b := rfl

@[simp] theorem patch_pc (s : State) (a : Address) (b : BitVec 8) : (patch s a b).pc = s.pc := rfl
@[simp] theorem patch_pstate (s : State) (a : Address) (b : BitVec 8) : (patch s a b).pstate = s.pstate := rfl

@[simp] theorem patch_if (p : Prop) [Decidable p] (s t : State) (a : Address) (b : BitVec 8) :
    patch (if p then s else t) a b = if p then patch s a b else patch t a b := by
  split <;> rfl

def PureInstruction : Instr → Prop
  | .logicalShift .. | .addSubImm .. | .addSubShift .. | .moveWide .. |
    .dataProc3 .. | .dataProc1 .. | .logicalImm .. | .tbz .. | .bCond .. | .b .. | .bl .. | .adr .. | .cbz .. |
    .condSelect .. | .bitfield .. | .dataProc2 .. | .ret .. => True
  | _ => False

theorem pure_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (i : Instr) (pure : PureInstruction i) :
    (program base).evalInst i (patch s a b) = patch ((program base).evalInst i s) a b := by
  cases i <;> simp only [PureInstruction] at pure <;> try contradiction
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [patch_readReg, patch_readReg64, patch_writeReg, patch_writeReg64,
    patch_advance, patch_setPC, patch_setPState]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm, patch_readReg,
    patch_readReg64, patch_pc, patch_pstate, patch_writeReg, patch_writeReg64,
    patch_advance, patch_setPC, patch_setPState, patch_if]
  all_goals repeat' split <;> simp_all [patch, State.setMem, State.readReg, State.readReg32,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState]
  all_goals repeat' split <;> simp_all

@[simp] theorem patch_addr (s : State) (a : Address) (b : BitVec 8) (mode : AddrMode) :
    evalAddrMode (patch s a b) mode = evalAddrMode s mode := by
  cases mode <;> simp [evalAddrMode]

@[simp] theorem patch_alignment (s : State) (a : Address) (b : BitVec 8) (mode : AddrMode) :
    checkAddrSPAligned (patch s a b) mode = checkAddrSPAligned s mode := by
  unfold checkAddrSPAligned checkRegSPAligned
  cases mode.baseReg <;> rfl

@[simp] theorem patch_status (s : State) (a : Address) (b : BitVec 8) (status : ExecStatus) :
    (patch s a b).setStatus status = patch (s.setStatus status) a b := rfl

theorem patch_readSized (m : Memory) (a p : Address) (b : BitVec 8) (sz : MemWidth) (signed : Bool)
    (size : sz = .B8 ∨ sz = .W32 ∨ sz = .X64)
    (apart : ∀ i < sz.bytes, p + BitVec.ofNat 64 i ≠ a) :
    (m.write8 a b).readSized sz signed p = m.readSized sz signed p := by
  rcases size with rfl | rfl | rfl
  · have one : p ≠ a := by simpa using apart 0 (by decide)
    simp [Memory.readSized, patch_read8 m a p b one]
  · have data : (m.write8 a b).read32 p = m.read32 p := by
      simp only [Memory.read32]
      have h (i : Nat) (hi : i < 4) := patch_read8 m a (p + BitVec.ofNat 64 i) b (apart i hi)
      rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    simp [Memory.readSized, data]
  · simp [Memory.readSized, patch_read64 m a p b apart]

theorem load_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (w : Width) (sz : MemWidth) (signed : Bool) (rt : Reg) (mode : AddrMode)
    (size : sz = .B8 ∨ sz = .W32 ∨ sz = .X64)
    (apart : ∀ i < sz.bytes, (evalAddrMode s mode).1 + BitVec.ofNat 64 i ≠ a) :
    (program base).evalInst (.ldr w sz signed rt mode) (patch s a b) =
      patch ((program base).evalInst (.ldr w sz signed rt mode) s) a b := by
  have readable := patch_readable s.mem a (evalAddrMode s mode).1 b sz.bytes apart
  have data := patch_readSized s.mem a (evalAddrMode s mode).1 b sz signed size apart
  simp only [Program.evalInst, execInstWithSvc, execLdr, patch_alignment, patch_addr, patch_if,
    patch_status, patch_readReg, patch_readReg64, patch_writeReg, patch_writeReg64,
    patch_advance, patch_setPC, patch_setPState]
  change (if !checkAddrSPAligned s mode then _ else _) = _
  change (patch s a b).mem.canRead (evalAddrMode s mode).1 sz.bytes = _ at readable
  change (patch s a b).mem.readSized sz signed (evalAddrMode s mode).1 = _ at data
  rw [readable, data]
  repeat' split <;> simp_all

theorem patch_writeSized (m : Memory) (a p : Address) (b : BitVec 8) (sz : MemWidth) (v : Address)
    (size : sz = .B8 ∨ sz = .W32 ∨ sz = .X64)
    (apart : ∀ i < sz.bytes, p + BitVec.ofNat 64 i ≠ a) :
    (m.write8 a b).writeSized sz p v = (m.writeSized sz p v).write8 a b := by
  rcases size with rfl | rfl | rfl
  · have one : a ≠ p := by
      have h := apart 0 (by decide)
      simpa using h.symm
    simpa [Memory.writeSized] using Discv5.StoreBE.ARM64.write8_commute m a p b (v.truncate 8) one
  · let bytes := (List.range 4).map fun i => (v.truncate 32).extractLsb' (8 * i) 8
    have arrange (m : Memory) : m.writeSized .W32 p v = m.writeBytes p bytes := by
      simp [bytes, Memory.writeSized, Memory.write32, Memory.writeBytes, List.range_succ_eq_map, BitVec.add_assoc]
    rw [arrange, arrange]
    apply Discv5.StoreBE.ARM64.writeBytes_commute_patch
    intro i hi
    exact (apart i (by simpa [bytes] using hi)).symm
  · exact patch_write64 m a p b v apart

@[simp] theorem patch_setMem (s : State) (m : Memory) (a : Address) (b : BitVec 8) :
    patch (s.setMem m) a b = s.setMem (m.write8 a b) := rfl

theorem store_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (sz : MemWidth) (rt : Reg) (mode : AddrMode)
    (size : sz = .B8 ∨ sz = .W32 ∨ sz = .X64)
    (apart : ∀ i < sz.bytes, (evalAddrMode s mode).1 + BitVec.ofNat 64 i ≠ a) :
    (program base).evalInst (.str sz rt mode) (patch s a b) =
      patch ((program base).evalInst (.str sz rt mode) s) a b := by
  have writable : (patch s a b).mem.canWrite (evalAddrMode s mode).1 sz.bytes =
      s.mem.canWrite (evalAddrMode s mode).1 sz.bytes := patch_allPerm _ _ _ _ _ _
  have memory := patch_writeSized s.mem a (evalAddrMode s mode).1 b sz (s.readReg64 rt) size apart
  change (patch s a b).mem.writeSized sz (evalAddrMode s mode).1 (s.readReg64 rt) = _ at memory
  simp only [Program.evalInst, execInstWithSvc, execStr, patch_alignment, patch_addr, patch_if,
    patch_status, patch_readReg, patch_readReg64, patch_writeReg, patch_writeReg64,
    patch_advance, patch_setPC, patch_setPState]
  rw [writable, memory]
  repeat' split <;> simp_all [patch, State.setMem, State.writeReg64, State.advancePC]

theorem apart_pair_first {p a : Address} (apart : ∀ i < 16, p + BitVec.ofNat 64 i ≠ a) :
    ∀ i < 8, p + BitVec.ofNat 64 i ≠ a := by
  intro i hi
  exact apart i (by omega)

theorem apart_pair_second {p a : Address} (apart : ∀ i < 16, p + BitVec.ofNat 64 i ≠ a) :
    ∀ i < 8, p + 8#64 + BitVec.ofNat 64 i ≠ a := by
  intro i hi
  rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact apart (8+i) (by omega)

theorem load_pair_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (rt1 rt2 : Reg) (mode : AddrMode)
    (apart : ∀ i < 16, (evalAddrMode s mode).1 + BitVec.ofNat 64 i ≠ a) :
    (program base).evalInst (.ldp .W64 false rt1 rt2 mode) (patch s a b) =
      patch ((program base).evalInst (.ldp .W64 false rt1 rt2 mode) s) a b := by
  let p := (evalAddrMode s mode).1
  have first := apart_pair_first apart
  have second := apart_pair_second apart
  have read1 := patch_readable s.mem a p b 8 first
  have read2 := patch_readable s.mem a (p+8#64) b 8 second
  have val1 := patch_read64 s.mem a p b first
  have val2 := patch_read64 s.mem a (p+8#64) b second
  change (patch s a b).mem.canRead p 8 = _ at read1
  change (patch s a b).mem.canRead (p+8#64) 8 = _ at read2
  change (patch s a b).mem.read64 p = _ at val1
  change (patch s a b).mem.read64 (p+8#64) = _ at val2
  simp only [Program.evalInst, execInstWithSvc, execLdp, patch_alignment, patch_addr, patch_if,
    patch_status, patch_readReg, patch_readReg64, patch_writeReg, patch_writeReg64,
    patch_advance, patch_setPC, patch_setPState, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
    Memory.readSized]
  change (if !checkAddrSPAligned s mode then _ else _) = _
  rw [read1, read2, val1, val2]
  repeat' split <;> simp_all
  all_goals rfl

theorem store_pair_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (rt1 rt2 : Reg) (mode : AddrMode)
    (apart : ∀ i < 16, (evalAddrMode s mode).1 + BitVec.ofNat 64 i ≠ a) :
    (program base).evalInst (.stp .W64 rt1 rt2 mode) (patch s a b) =
      patch ((program base).evalInst (.stp .W64 rt1 rt2 mode) s) a b := by
  let p := (evalAddrMode s mode).1
  have first := apart_pair_first apart
  have second := apart_pair_second apart
  have write1 : (patch s a b).mem.canWrite p 8 = s.mem.canWrite p 8 := patch_allPerm _ _ _ _ _ _
  have write2 : (patch s a b).mem.canWrite (p+8#64) 8 = s.mem.canWrite (p+8#64) 8 := patch_allPerm _ _ _ _ _ _
  have mem1 := patch_write64 s.mem a p b (s.readReg64 rt1) first
  have mem2 := patch_write64 (s.mem.write64 p (s.readReg64 rt1)) a (p+8#64) b (s.readReg64 rt2) second
  change (patch s a b).mem.write64 p (s.readReg64 rt1) = _ at mem1
  simp only [Program.evalInst, execInstWithSvc, execStp, patch_alignment, patch_addr, patch_if,
    patch_status, patch_readReg, patch_readReg64, patch_writeReg, patch_writeReg64,
    patch_advance, patch_setPC, patch_setPState, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
    Memory.writeSized]
  change (if !checkAddrSPAligned s mode then _ else _) = _
  rw [write1, write2, mem1, mem2]
  repeat' split <;> simp_all [patch, State.setMem, State.writeReg64, State.advancePC]
  all_goals rfl

theorem supported_patch (base : Address) (s : State) (a : Address) (b : BitVec 8)
    (i : Instr) (supported : supportedInstruction i = true)
    (apart : PeerSeparate a (observe s i)) :
    (program base).evalInst i (patch s a b) = patch ((program base).evalInst i s) a b := by
  replace supported : supportedKind i = true := (Bool.and_eq_true_iff.mp supported).1
  cases i <;> simp only [supportedKind] at supported <;> try contradiction
  all_goals try exact pure_patch base s a b _ (by trivial)
  case ldr w sz signed rt mode =>
    cases sz <;> try simp only [supportedKind] at supported <;> try contradiction
    all_goals apply load_patch
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact apart.2.1 _ _ rfl
  case str sz rt mode =>
    cases sz <;> try simp only [supportedKind] at supported <;> try contradiction
    all_goals apply store_patch
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact apart.2.2 _ _ rfl
  case ldp w signed rt1 rt2 mode =>
    cases w <;> cases signed <;> try simp only [supportedKind] at supported <;> try contradiction
    apply load_pair_patch
    exact apart.2.1 _ _ rfl
  case stp w rt1 rt2 mode =>
    cases w <;> try simp only [supportedKind] at supported <;> try contradiction
    apply store_pair_patch
    exact apart.2.2 _ _ rfl

theorem patch_observe (s : State) (a : Address) (b : BitVec 8) (i : Instr) :
    observe (patch s a b) i = observe s i := by
  cases i <;> simp [observe, Discv5.Bucket.ARM64.observe, patch_addr, patch_pc]
  all_goals repeat' split <;> simp_all [patch, State.setMem]





theorem SupportedRetires.patch {base stop peer : Address} {s t : State}
    {events : List Access} (byte : BitVec 8)
    (run : SupportedRetires base stop s events t)
    (separate : ∀ event ∈ events, PeerSeparate peer event) :
    SupportedRetires base stop (patch s peer byte) events (patch t peer byte) := by
  induction run with
  | done => exact .done _
  | @next current final events away i supported live fetch tail ih =>
    have apart := separate (observe current i) (by simp)
    have fetchApart : ∀ j < 4, current.pc + BitVec.ofNat 64 j ≠ peer := by
      have h := apart.1
      simp only [observe] at h
      repeat' split at h <;> simp_all [Discv5.Bucket.ARM64.observe]
      all_goals repeat' split at h <;> simp_all
    have patchedFetch := (patch_fetch base current peer byte fetchApart).trans fetch
    have rest := ih (fun event member => separate event (by simp [member]))
    rw [← supported_patch base current peer byte i supported apart] at rest
    have head := SupportedRetires.next (s := Discv5.NodeAdd.ARM64.patch current peer byte) away i supported live patchedFetch rest
    simpa only [patch_observe] using head

theorem SupportedRetires.suffix {base stop : Address} {s u t : State} {events : List Access} {n : Nat}
    (whole : SupportedRetires base stop s events t) (atStop : t.pc = stop)
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) n s u) :
    SupportedRetires base stop u (events.drop n) t := by
  induction whole generalizing n u with
  | done =>
    cases segment with
    | done => exact .done _
    | next away => exact (away atStop).elim
  | @next current final trace initialAway i supported live fetch rest ih =>
    cases segment with
    | done => exact .next initialAway i supported live fetch rest
    | @next k current next u away step more =>
      cases step_unique base (.exec live fetch) step
      simpa using ih atStop more


theorem AccessRetires.supported {initial : State} {base stop : Address} {s t : State}
    {events : List Access} (run : AccessRetires base stop s events t)
    (loans : LoanRetires initial base stop events.length s t) :
    SupportedRetires base stop s events t := by
  induction run with
  | done => exact .done _
  | @next current final events away i live fetch tail ih =>
    cases loans with
    | @next n current final j live' away' fetch' loan localEffect supported rest =>
      have same : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      exact .next away i supported live fetch (ih rest)

theorem Replay.supportedRetires {initial : State} {base stop : Address} {s t : State} {events : List Event}
    (children : CheckedChildren) (run : Replay base stop s events t)
    (away : ∀ event ∈ events, eventPC event ≠ stop)
    (loans : ∀ event ∈ events, DataLoaned initial event) :
    SupportedRetires base stop s (events.map eventAccess) t := by
  have access := run.accessRetires children away
  have data := run.loanRetires children away loans
  apply access.supported
  simpa only [List.length_map] using data

theorem native_supported_retires {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (completed : Completed s t events) :
    SupportedRetires s.pc (continuation s) s (events.map eventAccess) t :=
  completed.1.supportedRetires children (completed.1.events_away entry children)
    (native_replay_prefix_data_loaned entry children completed.1)


theorem supported_peer_separate {initial current final : State} {events : List Access} {n : Nat}
    (entry : Entry initial enr) (children : CheckedChildren)
    (segment : RetiresUntil (program initial.pc) (fun st => st.pc = continuation initial) n initial current)
    (run : SupportedRetires initial.pc (continuation initial) current events final)
    (peer : Address)
    (outsideCode : ∀ r ∈ codeRegions initial, ¬r.Contains peer)
    (outsideRead : ∀ r ∈ readRegions initial, ¬r.Contains peer)
    (outsideWrite : ∀ r ∈ writeRegions initial, ¬r.Contains peer) :
    ∀ event ∈ events, PeerSeparate peer event := by
  induction run generalizing n with
  | done => simp
  | @next current final events away i supported live fetch tail ih =>
    have grants := native_prefix_loan_grants entry children segment away
    obtain ⟨j, fetched, loan, _, _, _, _, _, r, member, code⟩ := grants
    have same : i = j := Option.some.inj (fetch.symm.trans fetched)
    subst j
    have codeApart : ∀ k < 4, current.pc + BitVec.ofNat 64 k ≠ peer := by
      intro k hk eq
      exact outsideCode r member (eq ▸ code k hk)
    have head : PeerSeparate peer (observe current i) := by
      constructor
      · intro k hk
        have h := codeApart k hk
        cases i <;> simp_all [observe,Discv5.Bucket.ARM64.observe]
        all_goals repeat' split <;> simp_all
      constructor
      · intro p w read k hk eq
        obtain ⟨region, member, inside⟩ := loan.1 p w read k hk
        exact outsideRead region member (eq ▸ inside)
      · intro p w write k hk eq
        obtain ⟨region, member, inside⟩ := loan.2 p w write k hk
        exact outsideWrite region member (eq ▸ inside)
    have one : RetiresUntil (program initial.pc) (fun st => st.pc = continuation initial) 1 current
        ((program initial.pc).evalInst i current) := .next away (.exec live fetch) (.done _)
    have rest := ih (segment.append one)
    intro event mem
    rcases List.mem_cons.mp mem with eq | mem
    · subst event; exact head
    · exact rest event mem

theorem native_peer_patch_at_prefix {s t u : State} {events : List Event} {n : Nat}
    (entry : Entry s enr) (children : CheckedChildren) (completed : Completed s t events)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u)
    (peer : Address) (byte : BitVec 8)
    (outsideCode : ∀ r ∈ codeRegions s, ¬r.Contains peer)
    (outsideRead : ∀ r ∈ readRegions s, ¬r.Contains peer)
    (outsideWrite : ∀ r ∈ writeRegions s, ¬r.Contains peer) :
    SupportedRetires s.pc (continuation s) (patch u peer byte)
      ((events.map eventAccess).drop n) (patch t peer byte) := by
  have whole := native_supported_retires entry children completed
  apply (whole.suffix completed.2.1 segment).patch byte
  intro event member
  exact supported_peer_separate entry children (.done s) whole peer outsideCode outsideRead outsideWrite
    event (List.mem_of_mem_drop member)

end Discv5.NodeAdd.ARM64
