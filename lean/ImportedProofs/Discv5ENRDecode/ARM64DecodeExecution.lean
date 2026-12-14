import ImportedProofs.Discv5ENRDecode.ARM64MappedAuthentication

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Discv5.Hash.ARM64 (CallWords)
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

/-- The functional result of executing the linked decoder, including the
    original caller's return address and byte-for-byte external frame. -/
structure DecodeExecution (base : BitVec 64) (target : Callee → BitVec 64)
    (scratch out stack : Region) (wire : ByteArray) (initial final : State) : Prop where
  path : Steps (program base target) initial final
  returned : AuthenticationReturn initial final (outcomeStatus (reference scratch.bytes wire))
  value : checkedPublication out final (reference scratch.bytes wire)
  initialized : ∀ record, reference scratch.bytes wire = .checked record →
    ∃ cleared, Steps (program base target) initial cleared ∧ Steps (program base target) cleared final ∧
      (∀ a, out.Contains a → cleared.mem.canRead a 1 = true)
  shortFrame : scratch.bytes < 10240 → ∀ a, ¬ stack.Contains a → final.mem.cells a = initial.mem.cells a
  frame : ∀ a, ¬ stack.Contains a → ¬ scratch.Contains a → ¬ out.Contains a →
    final.mem.cells a = initial.mem.cells a

theorem EntryBuffers.authenticationAtParserExit
    {base target encoded scratch out stack off wire initial entered returned s}
    {sha keccak : BitVec 64} {calls : CallWords}
    (entry : EntryBuffers base target encoded scratch out stack off wire initial)
    (enough : 10240 ≤ scratch.bytes)
    (mapping : ParserDataMap scratch out initial.mem)
    (images : AuthenticationImages base target sha keccak calls scratch out stack initial)
    (admitted : Discv5.RLPDecode.Site.enr.admits wire)
    (saved : EnteredCall base target initial entered)
    (loan : PairLoan base target encoded (parserTable scratch) out entered.sp)
    (cont : ParserContinuation base target encoded (parserTable scratch) out entered.sp off wire returned s)
    (ptr : returned.readReg64 .x20 = entered.readReg64 .x1)
    (permissions : ∀ a, s.mem.perm a = entered.mem.perm a)
    (cells : ∀ a, ¬ out.Contains a → ¬ (parserTable scratch).Contains a → ¬ Within (entered.sp + 96#64) 16 a →
        s.mem.cells a = entered.mem.cells a)
    (pc : s.pc = base + 0x3c8) :
    AuthenticationGrants base target (target .copy) sha keccak calls initial s := by
  obtain ⟨rows, n, parsed, shape, auth⟩ := cont.authentication loan pc
  have stackPtr := saved.sp.trans entry.frameAt
  have stackHere := auth.sp.trans stackPtr
  have scratchPtr := auth.scratch.trans (ptr.trans (saved.scratchPtr.trans entry.scratchPtr))
  have perm (a : BitVec 64) : s.mem.perm a = initial.mem.perm a := by
    rw [permissions, saved.memory, Discv5.Copy.ARM64.writeBytes_perm]
  have frame (a : BitVec 64) (st : ¬ stack.Contains a) (sc : ¬ scratch.Contains a) (o : ¬ out.Contains a) :
      s.mem.cells a = initial.mem.cells a := by
    refine (cells a o (fun h => sc (parserTable_contains entry.layout.scratchValid enough h)) ?_).trans
      (saved.outsideStack entry st)
    rw [stackPtr, BitVec.add_assoc]
    exact fun h => st (sliceInRegion entry.layout.stackValid (off := 1952) (n := 16)
      (by rw [entry.layout.stackWidth]) h)
  have loaded := images.move perm frame
  have aligned : s.sp.toNat % 16 = 0 := by
    rw [auth.sp, saved.sp]
    exact frameBase_aligned initial entry.stackAlign
  have stackMap : MutableMapping initial.mem stack :=
    ⟨entry.layout.stackValid, entry.stackRead, entry.stackWrite⟩
  have scratchMap : MutableMapping initial.mem scratch :=
    ⟨entry.layout.scratchValid, mapping.scratchRead, mapping.scratchWrite⟩
  have outMap : MutableMapping initial.mem out :=
    ⟨entry.result.1, mapping.outputRead, entry.outputWrite enough⟩
  have mem : AuthenticationMemory base target (target .copy) sha keccak calls encoded scratch out stack s :=
    ⟨entry.layout, scratchPtr, auth.outReg, stackHere, aligned, enough, entry.result.2.1, entry.result.2.2,
      stackMap.ofPerm perm, scratchMap.ofPerm perm, outMap.ofPerm perm,
      loaded.hash, loaded.hashStack, loaded.hashScratch, loaded.hashOut, auth.memory.caller,
      fun i hi => ⟨entry.stackCode i hi, images.callerScratch i hi, entry.outCode i hi⟩⟩
  have isolation := entry.layout.authenticationIsolation scratchPtr stackHere
    (table := parserTable scratch) rfl (parserTable_fits enough)
  have savedFrame := parserKeepsReturnFrame entry.layout saved.frame auth.sp stackPtr
    (table := parserTable scratch) rfl (parserTable_fits enough) cells
  exact mem.grants loaded entry.room.2.1 loan cont auth parsed shape admitted.2 isolation savedFrame

theorem EntryBuffers.decodeAdmitted {base target encoded scratch out stack off wire initial}
    {sha keccak : BitVec 64} {calls : CallWords}
    (entry : EntryBuffers base target encoded scratch out stack off wire initial)
    (enough : 10240 ≤ scratch.bytes) (admitted : Discv5.RLPDecode.Site.enr.admits wire)
    (mapping : ParserDataMap scratch out initial.mem)
    (parser : ParserCallImages base target scratch out stack initial.mem)
    (images : AuthenticationImages base target sha keccak calls scratch out stack initial)
    (bindings : ParserCalls base target) (auth : AuthenticationCalls base target) (fpcr : BitVec 32) :
    ∃ final, DecodeExecution base target scratch out stack wire initial final := by
  obtain ⟨entered, saved⟩ := entry.enter
  obtain ⟨loan, returned, s, path, cont, _, ptr, perm, cells, zero, first, second, initialized⟩ :=
    entry.runParser saved enough mapping parser bindings admitted
  have grants := entry.authenticationAtParserExit enough mapping images admitted saved loan cont ptr perm cells
  obtain ⟨final, rest, returnedABI, value, frame, last⟩ :=
    finishAfterAdmittedParser entry.layout (saved.sp.trans entry.frameAt)
      (saved.scratchPtr.trans entry.scratchPtr) rfl (parserTable_fits enough)
      loan admitted saved.frame path cont ptr zero cells auth grants fpcr enough
  exact ⟨final, appendSteps saved.path rest, returnedABI, value,
    fun _ _ => ⟨returned, appendSteps saved.path first, appendSteps second last, initialized⟩,
    fun short => (Nat.not_lt.mpr enough short).elim, fun a st sc o =>
    (frame a st sc o).trans (saved.outsideStack entry st)⟩

/-- All wire sizes and scratch capacities permitted by the layout.
    The input contents are unrestricted and temporary storage may be lazy. -/
theorem EntryBuffers.execute {base target encoded scratch out stack off wire initial}
    {sha keccak : BitVec 64} {calls : CallWords}
    (entry : EntryBuffers base target encoded scratch out stack off wire initial)
    (mapping : 10240 ≤ scratch.bytes → ParserDataMap scratch out initial.mem)
    (parser : ParserCallImages base target scratch out stack initial.mem)
    (images : AuthenticationImages base target sha keccak calls scratch out stack initial)
    (bindings : ParserCalls base target) (auth : AuthenticationCalls base target) (fpcr : BitVec 32) :
    ∃ final, DecodeExecution base target scratch out stack wire initial final := by
  by_cases short : scratch.bytes < 10240
  · obtain ⟨final, path, returned, outside⟩ := entry.shortCapacity short
    refine ⟨final, path, returned, ?_, ?_, fun _ => outside, fun a st _ _ => outside a st⟩
    · unfold reference referenceUsing
      rw [if_pos short]
      trivial
    · intro record ok
      unfold reference referenceUsing at ok
      rw [if_pos short] at ok
      contradiction
  have enough := Nat.le_of_not_lt short
  by_cases length : wire.size = 0 ∨ 300 < wire.size
  · obtain ⟨rejected, final, path, returned, _, outside⟩ :=
      entry.badRecordLength enough length parser.zero parser.zeroReturn parser.zeroStack parser.zeroOut bindings.zero
    refine ⟨final, path, returned, ?_, ?_, fun small => (short small).elim, fun a st _ o => outside a st o⟩
    · rw [rejected]
      trivial
    · intro record ok
      rw [rejected] at ok
      contradiction
  exact entry.decodeAdmitted enough (by change 0 < wire.size ∧ wire.size ≤ 300; omega)
    (mapping enough) parser images bindings auth fpcr

end Discv5.ENRDecode.ARM64
