import Proofs.Discv5ReqidOutARM64Run

namespace Discv5.ReqidOut.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (write_same)
open Discv5.Bucket.ARM64 (setupTrace saveTrace)

set_option maxRecDepth 4096

private theorem prepare_public {a b : State} (same : PublicEq a b) :
    prepareTrace a = prepareTrace b := by
  have len : lengthAddress a = lengthAddress b := congrArg (· + BitVec.ofNat 64 lengthOffset) same.scratch
  simp only [prepareTrace, setupTrace, saveTrace, Discv5.Bucket.ARM64.stack, len, same.pc, same.sp]

private theorem finish_public {a b : State} (same : PublicEq a b) :
    finishTrace a = finishTrace b := by
  simp only [finishTrace, restoreTrace, restoreEvent, stack, same.pc, same.sp]

private theorem child_public {a b left right : State} (same : PublicEq a b)
    (lc : Cursor a 12 left) (rc : Cursor b 12 right)
    (la : ChildArgs a left) (ra : ChildArgs b right) :
    RLPBytes.ARM64.SamePublic (childState a left) (childState b right) := by
  have destinationSame : destination a = destination b :=
    congrArg (· + BitVec.ofNat 64 destinationOffset) same.scratch
  have sourceSame : source a = source b :=
    congrArg (· + BitVec.ofNat 64 sourceOffset) same.scratch
  have calleePC : (childState a left).pc = (childState b right).pc := congrArg target same.pc
  have st : (childState a left).sp = (childState b right).sp := by
    change left.sp = right.sp
    rw [lc.sp, rc.sp, stack, stack, same.sp]
  have retL : RLPBytes.ARM64.continuation (childState a left) = sitePC a.pc 13 :=
    write_same left 30 _ _ (by decide)
  have retR : RLPBytes.ARM64.continuation (childState b right) = sitePC b.pc 13 :=
    write_same right 30 _ _ (by decide)
  exact ⟨calleePC, la.dst.trans (destinationSame.trans ra.dst.symm),
    la.src.trans (sourceSame.trans ra.src.symm), la.len.trans (same.length.trans ra.len.symm),
    la.bytes.trans (same.bytes.trans ra.bytes.symm), st,
    retL.trans ((congrArg (fun pc => sitePC pc 13) same.pc).trans retR.symm)⟩

theorem public_trace (callee : RLPBytes.ARM64.EqualStatement) {a b af bf : State} {ta tb : List Access}
    (same : PublicEq a b) (left : Execution a af ta) (right : Execution b bf tb) :
    ta = tb := by
  obtain ⟨as, ae, childTraceA, ac, aa, aEntry, aDone, aTrace⟩ := left.childTrace
  obtain ⟨bs, be, childTraceB, bc, ba, bEntry, bDone, bTrace⟩ := right.childTrace
  have sameChild := callee.publicTrace _ _ _ _ childTraceA childTraceB aEntry bEntry (child_public same ac bc aa ba) aDone bDone
  have event : callEvent a = callEvent b := by unfold callEvent; rw [same.pc]
  rw [aTrace, bTrace, prepare_public same, finish_public same, event, sameChild]

theorem peer_safe {s t : State} {trace : List Access} (entry : Entry s) (run : Execution s t trace)
    (peer : Address) (separate : Independent s peer) :
    (∀ ev ∈ trace, (∀ i < 4, ev.pc + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p width, ev.read = some (p, width) → ∀ i < width, p + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p width, ev.write = some (p, width) → ∀ i < width, p + BitVec.ofNat 64 i ≠ peer)) ∧
    t.mem.cells peer = s.mem.cells peer := by
  refine ⟨?_, outside_frame entry run peer (separate (output s) (by simp))
    (separate (stack s) (by simp))⟩
  intro e listed
  obtain ⟨_, fetch, read, write⟩ := run.grants e listed
  refine ⟨?_, ?_, ?_⟩
  · intro i hi eq
    rcases fetch i hi with caller | callee
    · exact separate (callerCode s) (by simp) (eq ▸ caller)
    · exact separate (calleeCode s) (by simp) (eq ▸ callee)
  · intro p width found i hi eq
    rcases (read p width found).2 i hi with src | len | frame
    · exact separate (input s) (by simp) (eq ▸ src)
    · exact separate (lengthLoan s) (by simp) (eq ▸ len)
    · exact separate (stack s) (by simp) (eq ▸ frame)
  · intro p width found i hi eq
    rcases (write p width found).2 i hi with out | frame
    · exact separate (output s) (by simp) (eq ▸ out)
    · exact separate (stack s) (by simp) (eq ▸ frame)

theorem disclosed {a b af bf : State} {ta tb : List Access} (ae : Entry a) (be : Entry b)
    (same : PublicEq a b) (left : Execution a af ta) (right : Execution b bf tb) :
    af.readReg64 .x0 = bf.readReg64 .x0 ∧
    RLPBytes.ARM64.readBytes af.mem (destination a) (encoded a).length =
      RLPBytes.ARM64.readBytes bf.mem (destination b) (encoded b).length := by
  obtain ⟨pa, wa⟩ := reference_result ae left
  obtain ⟨pb, wb⟩ := reference_result be right
  have dest : destination a = destination b :=
    congrArg (· + BitVec.ofNat 64 destinationOffset) same.scratch
  have pointer : endPointer (destination a) (identifier a) = endPointer (destination b) (identifier b) := by
    rw [dest, same.bytes]
  exact ⟨pa.trans (pointer.trans pb.symm), wa.trans ((congrArg reference same.bytes).trans wb.symm)⟩

end Discv5.ReqidOut.ARM64
