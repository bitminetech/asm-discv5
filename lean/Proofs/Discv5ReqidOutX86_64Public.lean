import Proofs.Discv5ReqidOutX86_64Run

namespace Discv5.ReqidOut.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

private theorem prepare_public {a b : Cpu} (same : PublicEq a b) :
    prepareTrace a = prepareTrace b := by
  have len : lengthAddress a = lengthAddress b := congrArg (· + BitVec.ofNat 64 lengthOffset) same.scratch
  simp only [prepareTrace, prologueTrace, prologueEvent, spillAddress, len, same.rip, same.rsp]

private theorem finish_public {a b : Cpu} (same : PublicEq a b) :
    restoreTrace a = restoreTrace b := by
  simp only [restoreTrace, spillAddress, same.rip, same.rsp]

private theorem child_public {a b left right : Cpu} (same : PublicEq a b)
    (lc : Arguments a left) (rc : Arguments b right)
    (la : ChildArgs a left) (ra : ChildArgs b right) :
    RLPBytes.X86_64.SamePublic (childState a left) (childState b right) := by
  have destinationSame : destination a = destination b :=
    congrArg (· + BitVec.ofNat 64 destinationOffset) same.scratch
  have sourceSame : source a = source b :=
    congrArg (· + BitVec.ofNat 64 sourceOffset) same.scratch
  have calleePC : (childState a left).rip = (childState b right).rip := congrArg target same.rip
  have stack : (childState a left).regs.rsp = (childState b right).regs.rsp := by
    rw [entered_stack lc, entered_stack rc, spillAddress, spillAddress, same.rsp]
  have link : RLPBytes.X86_64.continuation (childState a left) =
      RLPBytes.X86_64.continuation (childState b right) := by rw [entered_link lc, entered_link rc, same.rip]
  exact ⟨calleePC, la.dst.trans (destinationSame.trans ra.dst.symm),
    la.src.trans (sourceSame.trans ra.src.symm), la.len.trans (same.length.trans ra.len.symm),
    la.bytes.trans (same.bytes.trans ra.bytes.symm), stack, link⟩

theorem public_trace (callee : RLPBytes.X86_64.EqualStatement) {au bu : Authority}
    {a b af bf : Cpu} {ta tb : List Access}
    (same : PublicEq a b) (left : Execution au a af ta) (right : Execution bu b bf tb) :
    ta = tb := by
  obtain ⟨as, ae, atr, ac, aa, aEntry, aDone, aTrace⟩ := left.childTrace
  obtain ⟨bs, be, btr, bc, ba, bEntry, bDone, bTrace⟩ := right.childTrace
  have sameChild := callee.publicTrace _ _ _ _ _ _ atr btr aEntry bEntry (child_public same ac bc aa ba) aDone bDone
  have event : callEvent a = callEvent b := by simp only [callEvent, spillAddress, same.rip, same.rsp]
  rw [aTrace, bTrace, prepare_public same, finish_public same, event, sameChild]

theorem peer_safe {auth : Authority} {s t : Cpu} {trace : List Access}
    (run : Execution auth s t trace) (peer : Address) (separate : Independent s peer) :
    (∀ e ∈ trace, (∀ i < e.length, e.pc + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p width, e.read = some (p, width) → ∀ i < width, p + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p width, e.write = some (p, width) → ∀ i < width, p + BitVec.ofNat 64 i ≠ peer)) ∧
    t.mem.read peer = s.mem.read peer := by
  refine ⟨?_, run.frame peer (separate (stack s) (by simp)) (separate (output s) (by simp))⟩
  intro e listed
  obtain ⟨_, fetch, read, write⟩ := run.grants e listed
  refine ⟨?_, ?_, ?_⟩
  · intro i hi eq
    rcases (fetch i hi).1 with caller | callee
    · exact separate (callerCode s) (by simp) (eq ▸ caller)
    · exact separate (calleeCode s) (by simp) (eq ▸ callee)
  · intro p width found i hi eq
    rcases (read p width found i hi).1 with src | len | frame | ret
    · exact separate (input s) (by simp) (eq ▸ src)
    · exact separate (lengthLoan s) (by simp) (eq ▸ len)
    · exact separate (stack s) (by simp) (eq ▸ frame)
    · exact separate (returnSlot s) (by simp) (eq ▸ ret)
  · intro p width found i hi eq
    rcases (write p width found i hi).1 with out | frame
    · exact separate (output s) (by simp) (eq ▸ out)
    · exact separate (stack s) (by simp) (eq ▸ frame)

theorem disclosed {au bu : Authority} {a b af bf : Cpu} {ta tb : List Access}
    (same : PublicEq a b) (left : Execution au a af ta) (right : Execution bu b bf tb) :
    af.regs.rax = bf.regs.rax ∧
    RLPBytes.X86_64.readBytes af.mem (destination a) (encoded a).length =
      RLPBytes.X86_64.readBytes bf.mem (destination b) (encoded b).length := by
  have dest : destination a = destination b :=
    congrArg (· + BitVec.ofNat 64 destinationOffset) same.scratch
  have pointer : endPointer (destination a) (identifier a) = endPointer (destination b) (identifier b) := by
    rw [dest, same.bytes]
  exact ⟨left.pointer.trans (pointer.trans right.pointer.symm),
    left.bytes.trans ((congrArg reference same.bytes).trans right.bytes.symm)⟩

end Discv5.ReqidOut.X86_64
