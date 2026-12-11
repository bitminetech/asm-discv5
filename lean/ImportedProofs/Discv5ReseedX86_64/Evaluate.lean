import ImportedProofs.Discv5ReseedX86_64.Public

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64

theorem WrapperPath.evaluated {base branch s events finished}
    (run : WrapperPath base branch s events finished) :
    evaluateWrapper base branch events.length s = some (finished,events) := by
  induction run with
  | nil => rfl
  | cons live fetched executed observed rest ih =>
    rw [← executed] at ih
    simp [evaluateWrapper,live,fetched,observed,ih]

theorem preparationTrace_length (base : Val) (orig : Cpu) (pc removed : Nat) (ops : List PrepareOp) :
    (preparationTrace base orig pc removed ops).length = ops.length := by
  induction ops generalizing pc removed with
  | nil => rfl
  | cons op rest ih =>
    simp only [preparationTrace,List.length_cons,ih]

theorem restorationTrace_length (base : Val) (orig : Cpu) (pc up : Nat) (ops : List RestoreOp) :
    (restorationTrace base orig pc up ops).length = ops.length + 1 := by
  induction ops generalizing pc up with
  | nil => rfl
  | cons op rest ih =>
    simp only [restorationTrace,List.length_cons,ih]

theorem audited_completed {base destination branch s finished authority before call sha after}
    (actual : AuditedSerial base destination branch s finished authority before call sha after) :
    Completed base destination branch s finished before call sha after := by
  obtain ⟨ready, called, init, branched, hashed, done, rfl⟩ := actual.serial.intermediate
  have beforeLength : before.length = 29 := by rw [actual.beforePublic, preparationTrace_length]; rfl
  have branchLength : call.length = 1 := by rw [actual.callPublic]; rfl
  have afterLength : after.length = 8 := by rw [actual.afterPublic, restorationTrace_length]; rfl
  have first := init.evaluated
  have branch := branched.evaluated
  have last := done.evaluated
  rw [beforeLength] at first
  rw [branchLength] at branch
  rw [afterLength] at last
  simp [Completed,evaluate,first,branch,hashed.returned,last,hashed.publicTrace]

theorem canonical {base destination branch s authority}
    (entry : Entry base destination branch s authority) :
    ∃ finished before call sha after,
      Completed base destination branch s finished before call sha after ∧
      AuditedSerial base destination branch s finished authority before call sha after := by
  obtain ⟨finished,before,call,sha,after,run⟩ := audited_serial base destination branch s authority entry
  exact ⟨finished,before,call,sha,after,audited_completed run,run⟩

theorem Completed.audited {base destination branch s finished authority before call sha after}
    (entry : Entry base destination branch s authority)
    (done : Completed base destination branch s finished before call sha after) :
    AuditedSerial base destination branch s finished authority before call sha after := by
  obtain ⟨endState,first,branchTrace,callee,tail,eval,audit⟩ := canonical entry
  have same := Option.some.inj (done.symm.trans eval)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := (Prod.mk.injEq ..).mp same
  exact audit

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (memoryBytes32 caller_region_contains_offset)

theorem Result.abi {s out : Cpu} (outcome : Result s out) : abi s out :=
  ⟨outcome.live,outcome.pc,outcome.stack,outcome.rbx,outcome.rbp,
    outcome.r12,outcome.r13,outcome.r14,outcome.r15⟩

theorem scheduled_key {base destination branch s out authority m}
    (entry : Entry base destination branch s authority)
    (result : Result s out)
    (stable : KeepsBorrowed (scope base destination s) out.mem.read m.read) :
    keyOutput s {out with mem := m} := by
  unfold keyOutput
  rw [← result.digest]
  apply Vector.ext
  intro i inside
  simp only [memoryBytes32, Vector.getElem_ofFn, byteView_read]
  exact stable _ (Or.inr (Or.inr
    (caller_region_contains_offset (keyRegion s) entry.keyValid i inside)))

theorem projected_concurrent {base destination branch s finished authority before call sha after}
    (entry : Entry base destination branch s authority)
    (done : AuditedSerial base destination branch s finished authority before call sha after)
    (env : Environment (scope base destination s)) (tick : Nat) (initialMem : Mem)
    (incoming : KeepsBorrowed (scope base destination s) s.mem.read initialMem.read) :
    ∃ m, WholeSchedule base destination branch s {s with mem := initialMem}
        {finished with mem := m} env tick before call sha after ∧
      KeepsBorrowed (scope base destination s) finished.mem.read m.read ∧
      abi s {finished with mem := m} ∧ keyOutput s {finished with mem := m} := by
  obtain ⟨m,actual,this⟩ := scheduled_serial base destination branch s finished authority before call sha after done env tick initialMem incoming
  exact ⟨m,actual,this,done.serial.result.abi,scheduled_key entry done.serial.result this⟩

theorem disclosure {s t l r : Cpu} (first : keyOutput s l) (second : keyOutput t r)
    (keys : keyBytes s = keyBytes t) (entropy : entropyBytes s = entropyBytes t) :
    memoryBytes32 (byteView l.mem) (stateKey s) = memoryBytes32 (byteView r.mem) (stateKey t) := by
  unfold keyOutput at first second
  rw [first, second]
  have bytes : (message s).bytes = (message t).bytes := by rw [concat_bytes, concat_bytes, keys, entropy]
  simp only [Crypto.Reference.sha256, bytes]

end Discv5.Reseed.X86_64
