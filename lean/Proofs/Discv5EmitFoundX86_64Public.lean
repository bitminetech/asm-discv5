import Proofs.Discv5EmitFoundX86_64Shape

namespace Discv5.EmitFound.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 950000

theorem action_public {g h : Grants} {actual : Nat} {s u : Cpu} (left : Entry g actual s) (right : Entry h actual u)
    (pub : SamePublic s u) :
    Discv5.Action.X86_64.SamePublic (actionEntryState s) (actionEntryState u) := by
  obtain ⟨pc, sp, _, _, _, count, scratch, buffer, capacity, used⟩ := pub
  obtain ⟨ascratch, abuffer, acapacity, aused⟩ := decoded_entry left
  obtain ⟨bscratch, bbuffer, bcapacity, bused⟩ := decoded_entry right
  exact ⟨congrArg actionPC pc, congrArg (· - 64#64) sp, (action_continuation s).trans ((congrArg actionResume pc).trans (action_continuation u).symm),
    ascratch.trans (scratch.trans bscratch.symm), abuffer.trans (buffer.trans bbuffer.symm),
    acapacity.trans (capacity.trans bcapacity.symm), aused.trans (used.trans bused.symm), (request_size left).trans ((congrArg length count).trans (request_size right).symm)⟩

theorem output_public {s u : Cpu} (pub : SamePublic s u) : (actionBytes s).base = (actionBytes u).base := by
  obtain ⟨_, _, _, _, _, _, _, buffer, _, used⟩ := pub
  change Discv5.Action.X86_64.output s = Discv5.Action.X86_64.output u
  unfold Discv5.Action.X86_64.output
  rw [buffer, used]

theorem fits_public {s u : Cpu} (pub : SamePublic s u) : Fits s ↔ Fits u := by
  obtain ⟨_, _, _, _, _, count, _, _, capacity, used⟩ := pub
  unfold Fits
  rw [capacity, used, count]

theorem enter_public {s u : Cpu} (pub : SamePublic s u) : enterTrace s = enterTrace u := by
  obtain ⟨pc, sp, _, base, _, _, _⟩ := pub
  simp only [enterTrace, spillTrace, spillEvent, plain, writeAccess, sitePC,
    Discv5.Bucket.X86_64.spillAddress, pc, sp, readAccess, lengthField, byteList, base]

theorem finish_public {s u : Cpu} (pub : SamePublic s u) : returnTrace s = returnTrace u := by
  obtain ⟨pc, sp, _⟩ := pub
  simp only [returnTrace, popTrace, popEvent, plain, readAccess, sitePC,
    Discv5.Bucket.X86_64.spillAddress, pc, sp]

theorem identifier_public {s u v w : Cpu} (pub : SamePublic s u)
    (out₁ : v.regs.rax = (actionBytes s).base) (out₂ : w.regs.rax = (actionBytes u).base) :
    identifierTrace s v = identifierTrace u w := by
  have same := output_public pub
  have pc := pub.1
  simp only [identifierTrace, writeAccess, plain, sitePC, Discv5.Bucket.X86_64.spillAddress, pc, pub.2.1, out₁, out₂, same]

theorem record_setup_public {s u v w : Cpu} (pub : SamePublic s u)
    (src₁ : v.regs.rbx = byteList s) (src₂ : w.regs.rbx = byteList u) :
    recordSetupTrace s v = recordSetupTrace u w := by
  obtain ⟨pc, sp, _, ptr, _⟩ := pub
  simp only [recordSetupTrace, readAccess, writeAccess, plain, sitePC,
    Discv5.Bucket.X86_64.spillAddress, pc, sp, src₁, src₂, byteList, ptr]

theorem identifier_copy_public {s u v w : Cpu} (pub : SamePublic s u)
    (out₁ : v.regs.rax = (actionBytes s).base) (out₂ : w.regs.rax = (actionBytes u).base)
    (src₁ : v.regs.r15 = s.regs.rdi) (src₂ : w.regs.r15 = u.regs.rdi) :
    Discv5.Copy.X86_64.PublicEq (idEntryState s v) (idEntryState u w) := by
  have same := output_public pub
  obtain ⟨pc, sp, _, ptr, _⟩ := pub
  refine ⟨congrArg copyPC pc, (id_dest out₁).trans ((congrArg (· + 16#64) same).trans (id_dest out₂).symm), ?_, rfl,
    congrArg (· - 64#64) sp,
    (id_continuation s v).trans ((congrArg idResume pc).trans (id_continuation u w).symm)⟩
  change v.regs.r15 + 2264#64 = w.regs.r15 + 2264#64
  rw [src₁, src₂, ptr]

theorem record_copy_public {s u v w : Cpu} (pub : SamePublic s u)
    (out₁ : v.regs.r12 = (actionBytes s).base) (out₂ : w.regs.r12 = (actionBytes u).base)
    (src₁ : v.regs.rbx = byteList s) (src₂ : w.regs.rbx = byteList u)
    (off₁ : v.mem.readSize .q (offsetField s) = cachedOffset s)
    (off₂ : w.mem.readSize .q (offsetField u) = cachedOffset u)
    (len₁ : v.regs.rbp = s.mem.readSize .q (lengthField s))
    (len₂ : w.regs.rbp = u.mem.readSize .q (lengthField u)) :
    Discv5.Copy.X86_64.PublicEq (recordEntryState s v) (recordEntryState u w) := by
  have same := output_public pub
  obtain ⟨pc, sp, _, ptr, off, size, _⟩ := pub
  refine ⟨congrArg copyPC pc, (record_dest out₁).trans ((congrArg (· + 56#64) same).trans (record_dest out₂).symm), ?_, ?_,
    congrArg (· - 64#64) sp,
    (record_continuation s v).trans ((congrArg copyResume pc).trans (record_continuation u w).symm)⟩
  · change v.mem.readSize .q (v.regs.rbx + 8#64) + v.regs.rbx = w.mem.readSize .q (w.regs.rbx + 8#64) + w.regs.rbx
    rw [src₁, src₂, show byteList s + 8#64 = offsetField s from rfl, show byteList u + 8#64 = offsetField u from rfl, off₁, off₂, off]
    simp only [byteList, ptr]
  · change v.regs.rbp = w.regs.rbp
    rw [len₁, len₂]
    exact BitVec.eq_of_toNat_eq size

theorem public_trace_between (action : CheckedAction) (copy : CheckedCopy) :
    ∀ g g₂ actual s u t v trace other, Entry g actual s → Entry g₂ actual u → SamePublic s u →
      Completed s t trace → Completed u v other → trace = other := by
  intro g g₂ actual s u t v trace other left right pub run otherRun
  obtain ⟨pre, post, ⟨a, acted⟩, branch⟩ := shape action copy left run
  obtain ⟨pre', post', ⟨b, acted'⟩, branch'⟩ := shape action copy right otherRun
  have actionEq := action.publicTrace g g₂ actual actual (actionEntryState s) (actionEntryState u) a b trace.action other.action
    (action_entry left) (action_entry right) (action_public left right pub) acted acted'
  have body : trace.identifier = other.identifier ∧ trace.idCopy = other.idCopy ∧
      trace.recordSetup = other.recordSetup ∧ trace.copy = other.copy := by
    by_cases fits : Fits s
    · rw [if_pos fits] at branch
      rw [if_pos ((fits_public pub).mp fits)] at branch'
      obtain ⟨m, n, x, h, h2, out, scratch, out2, src, off, len, validId, copiedId, valid, copied⟩ := branch
      obtain ⟨m', n', x', h', h2', out', scratch', out2', src', off', len', validId', copiedId', valid', copied'⟩ := branch'
      have idEq := copy.publicTrace (copyGrants g) (copyGrants g₂) (idEntryState s m) (idEntryState u m') n n' trace.idCopy other.idCopy validId validId'
        (identifier_copy_public pub out out' scratch scratch') copiedId copiedId'
      have dataEq := copy.publicTrace (copyGrants g) (copyGrants g₂) (recordEntryState s n) (recordEntryState u n') x x' trace.copy other.copy valid valid'
        (record_copy_public pub out2 out2' src src' off off' len len') copied copied'
      exact ⟨h.trans ((identifier_public pub out out').trans h'.symm), idEq.1,
        h2.trans ((record_setup_public pub src src').trans h2'.symm), dataEq.1⟩
    · rw [if_neg fits] at branch
      rw [if_neg (fun h => fits ((fits_public pub).mpr h))] at branch'
      exact ⟨branch.1.trans (by rw [branch'.1]; simp only [plain, sitePC, pub.1]),
        branch.2.1.trans branch'.2.1.symm, branch.2.2.1.trans branch'.2.2.1.symm, branch.2.2.2.trans branch'.2.2.2.symm⟩
  cases trace
  cases other
  congr
  all_goals first
    | exact pre.trans ((enter_public pub).trans pre'.symm)
    | exact actionEq
    | exact body.1
    | exact body.2.1
    | exact body.2.2.1
    | exact body.2.2.2
    | exact post.trans ((finish_public pub).trans post'.symm)

theorem public_trace (action : CheckedAction) (copy : CheckedCopy) :
    ∀ g actual s u t v trace other, Entry g actual s → Entry g actual u → SamePublic s u →
      Completed s t trace → Completed u v other → trace = other := by
  intro g
  exact public_trace_between action copy g g

end Discv5.EmitFound.X86_64
