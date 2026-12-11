import ImportedProofs.Discv5ReseedX86_64.Audit

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64

structure AuditedSerial (base destination : Val) (branch : UInt32) (s finished : Cpu)
    (authority : Authority) (before call sha after : List Event) : Prop where
  serial : SerialExecution base destination branch s finished authority before call sha after
  beforeScope : Audited (scope base destination s) before
  callScope : Audited (scope base destination s) call
  shaScope : Audited (scope base destination s) sha
  afterScope : Audited (scope base destination s) after
  beforePublic : before = preparationTrace base s 0 0 prefixOps
  callPublic : call = branchTrace base destination s
  afterPublic : after = restorationTrace base s 132 0 suffixOps

theorem native_child_scope (base destination : Val) (branch : UInt32) (s out : Cpu)
    (authority : Authority) (entry : Entry base destination branch s authority) (sha : List Event)
    (native : NativeSerial destination (child base destination s) out (message s) 88 authority sha) :
    Audited (scope base destination s) sha := by
  intro e he
  have rights := native.owned _ he
  exact ⟨fun p h => call_protected base destination s entry.live entry.stackBelow p (rights.1 p h),
    fun p h => call_exclusive base destination s entry.live p (rights.2.1 p h), rights.2.2⟩

theorem audited_serial (base destination : Val) (branch : UInt32) (s : Cpu) (authority : Authority)
    (entry : Entry base destination branch s authority) :
    ∃ finished before call sha after, AuditedSerial base destination branch s finished authority before call sha after := by
  obtain ⟨called, sha, ran, result⟩ := serial_result base destination branch s authority entry
  obtain ⟨before, init, ownsBefore, publicBefore⟩ := setup_audited base destination branch s authority entry
  obtain ⟨call, branched, ownsCall, publicCall⟩ := branch_audited base destination branch s authority entry
  obtain ⟨after, exit, ownsAfter, publicAfter⟩ := restore_audited base destination branch s called authority entry ran.result
  exact ⟨restore called, before, call, sha, after, {
    serial := ⟨⟨restore called, called, init, branched, ran, exit, rfl⟩, result⟩
    beforeScope := ownsBefore
    callScope := ownsCall
    shaScope := native_child_scope base destination branch s called authority entry sha ran
    afterScope := ownsAfter
    beforePublic := publicBefore
    callPublic := publicCall
    afterPublic := publicAfter }⟩

theorem wrapper_exec_rights (base destination : Val) (branch : UInt32) (s start out : Cpu)
    (authority : Authority) (entry : Entry base destination branch s authority) (events : List Event)
    (path : WrapperPath base branch start events out) :
    ∀ e ∈ events, ∀ p, DataByte ⟨false, e.1, e.2.1.len⟩ p →
      canonical p = true ∧ authority.executable p := by
  induction path with
  | nil => simp
  | @cons start next out i accesses tail live fetched executed observed rest ih =>
    intro e member p atByte
    rcases List.mem_cons.mp member with rfl | later
    · have inside := fetched_in_wrapper fetched entry.wrapperValid p atByte
      exact ⟨entry.canonical _ (Or.inl (Or.inl inside)), entry.executable _ (Or.inl inside)⟩
    · exact ih _ later _ atByte

theorem audited_authorized (base destination : Val) (branch : UInt32) (s finished : Cpu)
    (authority : Authority) (entry : Entry base destination branch s authority)
    (before call sha after : List Event)
    (ran : AuditedSerial base destination branch s finished authority before call sha after) :
    ∀ e ∈ before ++ call ++ sha ++ after, Authorized authority e := by
  obtain ⟨ready, called, init, branched, crypto, restored, _⟩ := ran.serial.intermediate
  have dataRights (trace : List Event) (owned : Audited (scope base destination s) trace)
      (e : Event) (mem : e ∈ trace) :
      (∀ p, ObservedByte e.2.2 false p → canonical p = true ∧ authority.readable p) ∧
      (∀ p, ObservedByte e.2.2 true p → canonical p = true ∧ authority.writable p) := by
    have allowed := owned e mem
    constructor
    · intro p access
      have inside := allowed.1 p (Or.inr access)
      exact ⟨entry.canonical _ inside, entry.readable _ inside⟩
    · intro p access
      have inside := allowed.2.1 p access
      exact ⟨entry.canonical _ (Or.inr inside), entry.writable _ inside⟩
  intro e member
  simp only [List.mem_append] at member
  rcases member with ((first | next) | inside) | last
  · exact ⟨wrapper_exec_rights base destination branch s _ _ authority entry _ init e first, dataRights _ ran.beforeScope e first⟩
  · exact ⟨wrapper_exec_rights base destination branch s _ _ authority entry _ branched e next, dataRights _ ran.callScope e next⟩
  · exact ⟨(fun p there => (crypto.fetch p ⟨_,inside,there⟩).symm), dataRights _ ran.shaScope e inside⟩
  · exact ⟨wrapper_exec_rights base destination branch s _ _ authority entry _ restored e last, dataRights _ ran.afterScope e last⟩

theorem scheduled_serial (base destination : Val) (branch : UInt32) (s finished : Cpu)
    (authority : Authority) (before call sha after : List Event)
    (ran : AuditedSerial base destination branch s finished authority before call sha after)
    (env : Environment (scope base destination s)) (tick : Nat) (initialMem : Mem)
    (incoming : KeepsBorrowed (scope base destination s) s.mem.read initialMem.read) :
    ∃ m, WholeSchedule base destination branch s {s with mem := initialMem}
        {finished with mem := m} env tick before call sha after ∧
      KeepsBorrowed (scope base destination s) finished.mem.read m.read := by
  obtain ⟨ready, called, init, branched, crypto, restored, rfl⟩ := ran.serial.intermediate
  obtain ⟨prepared, setupRun, initial⟩ := init.schedule env ran.beforeScope tick initialMem incoming
  obtain ⟨callMem, branchRun, sent⟩ := branched.schedule env ran.callScope (tick + before.length) prepared initial
  obtain ⟨shaMem, hashRun, digested⟩ :=
    crypto.execution.schedule env ran.shaScope (tick + before.length + call.length) callMem sent
  obtain ⟨finalMem, restoreRun, restoredCells⟩ :=
    restored.schedule env ran.afterScope (tick + before.length + call.length + sha.length) shaMem digested
  exact ⟨finalMem, ⟨⟨_,_,_, setupRun, branchRun, hashRun, restoreRun⟩⟩, restoredCells⟩

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64

theorem wrapper_platform (i : Instr) (s : Cpu) (live : s.ms = none) (allowed : WrapperInstruction i) :
    platformState (X86.step i s) = platformState s := by
  rcases allowed with scalar | ⟨delta,op⟩
  · exact scalar_platform_frame i s scalar
  · cases i with
    | mk opcode len =>
      change opcode = .call (.rel delta) at op
      subst opcode
      let target := s.rip + BitVec.ofNat 64 len + delta
      cases canon : canonical target <;>
        simp [X86.step,Cpu.stopped,live,target,canon,Cpu.halt,Cpu.push,Cpu.writeMem,Cpu.setReg,
          Cpu.setRip,Size.bytes,Value.writeView,platformState]

theorem WrapperPath.platform {base branch s events out} (run : WrapperPath base branch s events out) :
    platformState out = platformState s := by
  induction run with
  | nil => rfl
  | cons live fetched executed observed rest ih =>
    exact ih.trans (executed ▸ wrapper_platform _ _ live (fetched_wrapper fetched))

theorem SerialExecution.platform {base destination branch s finished authority before call sha after}
    (actual : SerialExecution base destination branch s finished authority before call sha after) :
    platformState finished = platformState s := by
  obtain ⟨ready, called, setup, link, sha, restore, rfl⟩ := actual.intermediate
  exact restore.platform.trans (sha.platform.trans (link.platform.trans setup.platform))

end Discv5.Reseed.X86_64
