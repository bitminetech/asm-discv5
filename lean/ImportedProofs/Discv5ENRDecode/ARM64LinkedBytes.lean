import ImportedProofs.Discv5ENRDecode.ARM64HashReplay
import ImportedProofs.Discv5ENRDecode.ARM64Fetch
import Equal.Discv5RLPHeaderARM64
import Proofs.Discv5CopyARM64Replay
import ImportedProofs.Discv5HashARM64.Serial

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192

private theorem sameFetch (p q : Program) (s : State) (a : p.externAt? s.pc = none)
    (b : q.externAt? s.pc = none) : p.fetchMem s.mem s.pc = q.fetchMem s.mem s.pc := by
  simp only [Program.fetchMem, a, b]

private theorem replayCopy {start stop : BitVec 64} {s out : State}
    {trace : List Discv5.Copy.ARM64.Observation}
    (path : Discv5.Copy.ARM64.Replay start stop s trace out) (base : BitVec 64)
    (target : Callee → BitVec 64) : Steps (program base target) s out := by
  induction path with
  | done => exact .refl _
  | @next before _ op _ live _ fetched _ ih =>
    have eq := sameFetch (Discv5.Copy.ARM64.program start) (program base target) before rfl (noHooks _ _ _)
    exact .step (.exec live (eq ▸ fetched)) ih

/-- The checked copy supplies both its written bytes and its native advanced
destination. The latter is consumed by ENR's content-length computation. -/
theorem copyRunsInCaller {base : BitVec 64} {target : Callee → BitVec 64}
    {s : State} {n : Nat}
    (atCall : s.pc = target .copy)
    (entry : Discv5.Copy.ARM64.Cursor (target .copy) (s.readReg64 .lr) s n) :
    ∃ out trace, Steps (program base target) s out ∧
      Discv5.Copy.ARM64.Replay (target .copy) (s.readReg64 .lr) s trace out ∧
      out.pc = s.readReg64 .lr ∧ Discv5.Copy.ARM64.kept out = Discv5.Copy.ARM64.kept s ∧
      out.mem = s.mem.writeBytes (s.readReg64 .x0)
        (Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 .x1) n) ∧
      out.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 n := by
  obtain ⟨out, path, ret, keep, memory, cursor⟩ := Discv5.Copy.ARM64.wholeCall entry atCall
  exact ⟨out, _, replayCopy path base target, path, ret, keep, memory, cursor⟩

private theorem replayHeader {start : BitVec 64} {s out : State}
    {trace : List Discv5.RLPHeader.ARM64.Access}
    (path : Discv5.RLPHeader.ARM64.Retires start s trace out) (base : BitVec 64)
    (target : Callee → BitVec 64) : Steps (program base target) s out := by
  induction path with
  | done => exact .refl _
  | @next before after _ _ op live fetched member evaluated _ _ _ ih =>
    have eq := sameFetch (Discv5.RLPHeader.ARM64.program start) (program base target) before rfl (noHooks _ _ _)
    have eval : (program base target).evalInst op before = after := by
      rw [← evaluated]
      simp only [Discv5.RLPHeader.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact .step (eval ▸ .exec live (eq ▸ fetched)) ih

open Discv5.RLPHeader.ARM64 (Completed continuation length tag output Preserves)
open Discv5.RLPHeader (ethlibReference)

/-- Reuse the admitted header writer and its locked EthLib equality.
The caller reaches the linked continuation with the canonical prefix
in memory and x0 pointing immediately after that prefix. -/
theorem headerRunsInCaller {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (atCall : s.pc = target .rlpHeader) (entry : Discv5.RLPHeader.ARM64.Entry s) :
    ∃ out trace, Steps (program base target) s out ∧ Completed s out trace ∧
      trace.length ≤ 45 ∧ out.pc = continuation s ∧ out.sp = s.sp ∧
      out.status = .Running ∧ Preserves s out ∧
      out.mem = s.mem.writeBytes (output s).base (ethlibReference (length s) (tag s)) ∧
      out.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (ethlibReference (length s) (tag s)).length := by
  have equal := _root_.ARM64.discv5_rlp_header.equal
  obtain ⟨out, trace, completed, bound, _, _⟩ := equal.termination s entry
  obtain ⟨ret, stack, running, preserve⟩ := equal.abi s out trace entry completed
  obtain ⟨memory, cursor⟩ := equal.reference s out trace entry completed
  have path := completed.1
  rw [atCall] at path
  exact ⟨out, trace, replayHeader path base target, completed, bound, ret, stack, running,
    preserve, memory, cursor⟩

private theorem replayHash {start : BitVec 64} {calls : Discv5.Hash.ARM64.CallWords} {s out : State}
    (path : Steps (Discv5.Hash.ARM64.program start calls) s out) (base : BitVec 64)
    (target : Callee → BitVec 64) : Steps (program base target) s out := by
  induction path with
  | refl => exact .refl _
  | @step before _ _ first _ ih =>
    have plain : (Discv5.Hash.ARM64.program start calls).externAt? before.pc = none := rfl
    have eq := sameFetch (Discv5.Hash.ARM64.program start calls) (program base target) before plain (noHooks _ _ _)
    cases first with
    | exec live fetched => exact .step (.exec live (eq ▸ fetched)) ih
    | halt_unmapped live fetched _ => exact .step (.halt_unmapped live (eq ▸ fetched) (noHooks _ _ _)) ih
    | extern _ hook _ _ => rw [plain] at hook; contradiction
    | extern_fault _ hook _ => rw [plain] at hook; contradiction

/-- The checked hash wrapper already includes its nested copy and digest
calls. Reuse its physical instruction fetches and published digest. -/
structure PublishedHash (base : BitVec 64) (calls : Discv5.Hash.ARM64.CallWords)
    (s out : State) : Prop where
  serial : Discv5.Hash.ARM64.SerialResult base calls s out
  permissions : ∀ a, out.mem.perm a = s.mem.perm a
  published : ∀ i < 32, out.mem.isLazyFree
    (Discv5.Hash.ARM64.digestAddress s + BitVec.ofNat 64 i) = false

theorem hashRunsInCaller {base copy sha keccak : BitVec 64} {target : Callee → BitVec 64}
    {calls : Discv5.Hash.ARM64.CallWords} {s : State}
    (entry : HashCallGrants (target .hash) copy sha keccak calls s) (fpcr : BitVec 32) :
    ∃ out, Steps (program base target) s out ∧ PublishedHash (target .hash) calls s out := by
  obtain ⟨paint, known, clean, unpainted, ghost, source⟩ := entry.resources
  obtain ⟨out, _, result⟩ := replayHashCall paint known clean unpainted ghost entry.selected fpcr source
  exact ⟨out, replayHash result.serial.fetched base target, result.serial, result.permissions, result.published⟩

end Discv5.ENRDecode.ARM64
