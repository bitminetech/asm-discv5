import Proofs.Discv5CandidateInsertX86_64GrantsComplete

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192

theorem public_spill_address {s t : Cpu} (pub : SamePublic s t) (n : Nat) :
    Discv5.Bucket.X86_64.spillAddress s n = Discv5.Bucket.X86_64.spillAddress t n := by
  simp only [Discv5.Bucket.X86_64.spillAddress, pub.stack]

theorem public_prologue {s t : Cpu} (pub : SamePublic s t) (n : Nat) :
    prologueTrace s n = prologueTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prologueTrace, ih, prologueEvent, pub.pc, public_spill_address pub]

theorem public_pop {s t : Cpu} (pub : SamePublic s t) (n : Nat) :
    popTrace s n = popTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [popTrace, ih, popEvent, pub.pc, public_spill_address pub]

theorem public_fixed_traces {s t : Cpu} (pub : SamePublic s t) :
    prepareTrace s = prepareTrace t ∧ equalSetupTrace s = equalSetupTrace t ∧
      equalBranchTrace s = equalBranchTrace t ∧ rejectTrace s = rejectTrace t := by
  simp only [prepareTrace, equalSetupTrace, equalBranchTrace, rejectTrace, finishTrace,
    public_prologue pub, public_pop pub, pub.pc, pub.context, pub.stack, true_and]

theorem equal_child_public {a b : Authority} {s t u v : Cpu}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (left : EqualCall s u) (right : EqualCall t v) :
    Discv5.Requirements.ByteEqual.X86_64.PublicEq (enteredEqual s u) (enteredEqual t v) := by
  obtain ⟨_, _, spA, linkA⟩ := enter_equal first left
  obtain ⟨_, _, spB, linkB⟩ := enter_equal second right
  unfold Discv5.Requirements.ByteEqual.X86_64.PublicEq
    Discv5.Requirements.ByteEqual.X86_64.left Discv5.Requirements.ByteEqual.X86_64.right
    Discv5.Requirements.ByteEqual.X86_64.count Discv5.Requirements.ByteEqual.X86_64.stack
    Discv5.Requirements.ByteEqual.X86_64.returnPC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change equalPC s.rip = equalPC t.rip
    rw [pub.pc]
  · change u.regs.rdi = v.regs.rdi
    rw [left.left, right.left, pub.localAddress]
  · change u.regs.rsi = v.regs.rsi
    rw [left.right, right.right, pub.nodeAddress]
  · change u.regs.rdx.toNat = v.regs.rdx.toNat
    rw [left.length, right.length]
  · rw [spA, spB, public_spill_address pub]
  · change (enteredEqual s u).mem.readSize .q (enteredEqual s u).regs.rsp =
      (enteredEqual t v).mem.readSize .q (enteredEqual t v).regs.rsp
    rw [spA, spB, linkA, linkB, pub.pc]

theorem equal_child_trace_public {a b : Authority} {s t u v x y : Cpu}
    {asites bsites : List CalleeSite}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (left : EqualCall s u) (right : EqualCall t v)
    (runA : Discv5.Requirements.ByteEqual.X86_64.Completed (enteredEqual s u) x asites)
    (runB : Discv5.Requirements.ByteEqual.X86_64.Completed (enteredEqual t v) y bsites) :
    blend (equalPC s.rip) asites (Discv5.Model.ByteEqual.X86_64.dataReads (enteredEqual s u) asites) =
      blend (equalPC t.rip) bsites (Discv5.Model.ByteEqual.X86_64.dataReads (enteredEqual t v) bsites) := by
  obtain ⟨sites, reads⟩ := X86_64.discv5_equal.equal.publicTrace a.toAuthority b.toAuthority
    (enteredEqual s u) (enteredEqual t v) x y asites bsites
    (checkedEqualEntry first left) (checkedEqualEntry second right)
    (equal_child_public first second pub left right) runA runB
  rw [pub.pc, reads, sites]

private theorem public_pack_congr (a b : Nat → BitVec 8) (start count : Nat)
    (same : ∀ i, start ≤ i → i < start + count → a i = b i) :
    Discv5.Reference.Closer.pack a start count = Discv5.Reference.Closer.pack b start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    rw [Discv5.Reference.Closer.pack, Discv5.Reference.Closer.pack,
      same start (by omega) (by omega), ih (start + 1) (fun i lo hi => same i (by omega) (by omega))]

theorem public_word_of_identifier {m n : Mem} {left right : Address}
    (same : identifier m left = identifier n right) (i : Nat) (fit : i < 4) :
    Discv5.Model.Closer.X86_64.word m left i = Discv5.Model.Closer.X86_64.word n right i := by
  unfold Discv5.Model.Closer.X86_64.word
  rw [closer_word_bytes, closer_word_bytes]
  apply public_pack_congr
  intro k lower upper
  have kfit : 8 * i + k < 32 := by omega
  have byte := identifier_bytes.mp same (8 * i + k) kfit
  simpa [Discv5.Model.Closer.X86_64.offset, BitVec.add_assoc, ← BitVec.ofNat_add] using byte

#print axioms Discv5.CandidateInsert.X86_64.public_word_of_identifier

theorem closer_child_public {a b : Authority} {s t u v : Cpu} {index : Nat}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t) (inside : index < count s)
    (left : CloserCall s u index) (right : CloserCall t v index) :
    Discv5.Requirements.Closer.X86_64.PublicEq (enteredCloser s u) (enteredCloser t v) := by
  have insideB : index < count t := by rw [← pub.countEq]; exact inside
  obtain ⟨_, frameA, spA, linkA⟩ := enter_closer first left
  obtain ⟨_, frameB, spB, linkB⟩ := enter_closer second right
  have nodes : identifier (enteredCloser s u).mem (node s) = identifier (enteredCloser t v).mem (node t) := by
    rw [identifier_bytes.mpr (fun k hk => frameA.outside.nodeByte first k hk),
      identifier_bytes.mpr (fun k hk => frameB.outside.nodeByte second k hk), pub.incomingId]
  have slots : identifier (enteredCloser s u).mem (slot s index) = identifier (enteredCloser t v).mem (slot t index) := by
    rw [identifier_bytes.mpr (fun k hk => frameA.outside.slotByte first inside hk),
      identifier_bytes.mpr (fun k hk => frameB.outside.slotByte second insideB hk), pub.candidates index inside]
  have slotAddr : slot s index = slot t index := by simp only [slot, pub.lookupAddress]
  unfold Discv5.Requirements.Closer.X86_64.PublicEq
    Discv5.Requirements.Closer.X86_64.left Discv5.Requirements.Closer.X86_64.right
    Discv5.Requirements.Closer.X86_64.target Discv5.Requirements.Closer.X86_64.stack
    Discv5.Requirements.Closer.X86_64.continuation
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change closerPC s.rip = closerPC t.rip
    rw [pub.pc]
  · change u.regs.rdi = v.regs.rdi
    rw [left.left, right.left, pub.nodeAddress]
  · change u.regs.rsi = v.regs.rsi
    rw [left.right, right.right, slotAddr]
  · change u.regs.rdx = v.regs.rdx
    rw [left.target, right.target, pub.lookupAddress]
  · rw [spA, spB, public_spill_address pub]
  · change (enteredCloser s u).mem.readSize .q (enteredCloser s u).regs.rsp =
      (enteredCloser t v).mem.readSize .q (enteredCloser t v).regs.rsp
    rw [spA, spB, linkA, linkB, pub.pc]
  · intro i hi
    change Discv5.Model.Closer.X86_64.word (enteredCloser s u).mem u.regs.rdi i =
        Discv5.Model.Closer.X86_64.word (enteredCloser t v).mem v.regs.rdi i ∧
      Discv5.Model.Closer.X86_64.word (enteredCloser s u).mem u.regs.rsi i =
        Discv5.Model.Closer.X86_64.word (enteredCloser t v).mem v.regs.rsi i
    rw [left.left, right.left, left.right, right.right]
    exact ⟨public_word_of_identifier nodes i hi, public_word_of_identifier slots i hi⟩

theorem public_nearer {s t : Cpu} (pub : SamePublic s t) {i : Nat} (inside : i < count s) :
    nearerAt s i = nearerAt t i := by
  unfold nearerAt
  rw [nearer_eq_closer, nearer_eq_closer]
  simp only [readNode, readSlot] at ⊢
  rw [pub.incomingId, pub.candidates i inside, pub.targetId]

theorem closer_child_trace_public {a b : Authority} {s t u v x y : Cpu} {index : Nat}
    {leftEvents rightEvents : List Discv5.Model.Closer.X86_64.Observation}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t) (inside : index < count s)
    (left : CloserCall s u index) (right : CloserCall t v index)
    (runA : Discv5.Requirements.Closer.X86_64.Completed (enteredCloser s u) x leftEvents)
    (runB : Discv5.Requirements.Closer.X86_64.Completed (enteredCloser t v) y rightEvents) :
    leftEvents.map (closerAccess (closerPC s.rip)) = rightEvents.map (closerAccess (closerPC t.rip)) := by
  have insideB : index < count t := by rw [← pub.countEq]; exact inside
  have events := X86_64.discv5_closer.equal.publicTrace (closerAuthority a) (closerAuthority b)
    (enteredCloser s u) (enteredCloser t v) x y leftEvents rightEvents
    (checkedCloserEntry first inside left) (checkedCloserEntry second insideB right)
    (closer_child_public first second pub inside left right) runA runB
  rw [events, pub.pc]

#print axioms Discv5.CandidateInsert.X86_64.closer_child_trace_public
#print axioms Discv5.CandidateInsert.X86_64.public_nearer
#print axioms Discv5.CandidateInsert.X86_64.closer_child_public

theorem find_child_public {a b : Authority} {s t u v : Cpu}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (left : FindCall s u) (right : FindCall t v) :
    Discv5.CandidateFind.X86_64.PublicEq (enteredFind s u) (enteredFind t v) := by
  obtain ⟨_, frameA, spA, linkA⟩ := enter_find first left
  obtain ⟨_, frameB, spB, linkB⟩ := enter_find second right
  have countA : Discv5.CandidateFind.X86_64.count (enteredFind s u) = count s := by
    change ((enteredFind s u).mem.readSize .q (u.regs.rdi + 48#64)).toNat = _
    rw [left.left]
    change ((enteredFind s u).mem.readSize .q (countAddress s)).toNat = _
    rw [frameA.outside.countWord first]
    rfl
  have countB : Discv5.CandidateFind.X86_64.count (enteredFind t v) = count t := by
    change ((enteredFind t v).mem.readSize .q (v.regs.rdi + 48#64)).toNat = _
    rw [right.left]
    change ((enteredFind t v).mem.readSize .q (countAddress t)).toNat = _
    rw [frameB.outside.countWord second]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change findPC s.rip = findPC t.rip
    rw [pub.pc]
  · rw [spA, spB, public_spill_address pub]
  · change (enteredFind s u).mem.readSize .q (enteredFind s u).regs.rsp =
      (enteredFind t v).mem.readSize .q (enteredFind t v).regs.rsp
    rw [spA, spB, linkA, linkB, pub.pc]
  · rw [(find_inputs left).1, (find_inputs right).1, pub.lookupAddress]
  · rw [(find_inputs left).2, (find_inputs right).2, pub.nodeAddress]
  · rw [countA, countB, pub.countEq]
  · intro k hk
    change (enteredFind s u).mem.read (u.regs.rsi + BitVec.ofNat 64 k) =
      (enteredFind t v).mem.read (v.regs.rsi + BitVec.ofNat 64 k)
    rw [left.right, right.right, frameA.outside.nodeByte first k hk, frameB.outside.nodeByte second k hk]
    exact identifier_bytes.mp pub.incomingId k hk
  · intro i hi k hk
    rw [countA] at hi
    change (enteredFind s u).mem.read (Discv5.Reference.CandidateFind.slotAddress u.regs.rdi i + BitVec.ofNat 64 k) =
      (enteredFind t v).mem.read (Discv5.Reference.CandidateFind.slotAddress v.regs.rdi i + BitVec.ofNat 64 k)
    rw [left.left, right.left]
    change (enteredFind s u).mem.read (slot s i + BitVec.ofNat 64 k) =
      (enteredFind t v).mem.read (slot t i + BitVec.ofNat 64 k)
    rw [frameA.outside.slotByte first hi hk,
      frameB.outside.slotByte second (by rw [← pub.countEq]; exact hi) hk]
    exact identifier_bytes.mp (pub.candidates i hi) k hk

theorem find_child_trace_public {a b : Authority} {s t u v x y : Cpu} {leftTrace rightTrace : List Access}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (left : FindCall s u) (right : FindCall t v)
    (runA : Discv5.CandidateFind.X86_64.Completed (enteredFind s u) x leftTrace)
    (runB : Discv5.CandidateFind.X86_64.Completed (enteredFind t v) y rightTrace) :
    leftTrace = rightTrace ∧ x.regs.rax = y.regs.rax := by
  have result := X86_64.discv5_candidate_find.equal.disclosure a b (enteredFind s u) (enteredFind t v)
    x y leftTrace rightTrace (checkedFindEntry first left) (checkedFindEntry second right)
    (find_child_public first second pub left right) runA runB
  exact ⟨result.1, result.2.1⟩

#print axioms Discv5.CandidateInsert.X86_64.find_child_trace_public
#print axioms Discv5.CandidateInsert.X86_64.find_child_public

theorem local_public_trace {a b : Authority} {s t u v : Cpu} {x y : List Access}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (same : identifier s.mem (localId s) = identifier s.mem (node s))
    (runA : NativeTrace s.rip (continuation s) s x u) (doneA : u.rip = continuation s)
    (runB : NativeTrace t.rip (continuation t) t y v) (doneB : v.rip = continuation t) : x = y := by
  have same' : identifier t.mem (localId t) = identifier t.mem (node t) := by
    rw [← pub.localId, ← pub.incomingId]; exact same
  obtain ⟨p, prepA, argsA⟩ := prepare first
  obtain ⟨q, prepB, argsB⟩ := prepare second
  obtain ⟨c, setupA, readyA⟩ := equalSetup first argsA
  obtain ⟨d, setupB, readyB⟩ := equalSetup second argsB
  obtain ⟨callA, _, _, _⟩ := enter_equal first readyA
  obtain ⟨callB, _, _, _⟩ := enter_equal second readyB
  obtain ⟨eqA, sitesA, calleeA, postA, _, completeA⟩ := equalPost first readyA
  obtain ⟨eqB, sitesB, calleeB, postB, _, completeB⟩ := equalPost second readyB
  obtain ⟨branchA, branchRunA, splitA⟩ := equalBranch first postA
  obtain ⟨branchB, branchRunB, splitB⟩ := equalBranch second postB
  have matchedA : EqualBranched s branchA true := by simpa [same] using splitA
  have matchedB : EqualBranched t branchB true := by simpa [same'] using splitB
  obtain ⟨endA, tailA, abiA, _, _, _⟩ := reject first matchedA
  obtain ⟨endB, tailB, abiB, _, _, _⟩ := reject second matchedB
  have pathA := (((NativeTrace.ofReplay (prepA.append setupA)).append
      (NativeTrace.ofReplay callA)).append calleeA).append ((NativeTrace.ofReplay branchRunA).append tailA)
  have pathB := (((NativeTrace.ofReplay (prepB.append setupB)).append
      (NativeTrace.ofReplay callB)).append calleeB).append ((NativeTrace.ofReplay branchRunB).append tailB)
  obtain ⟨_, eqA⟩ := runA.unique pathA doneA abiA.1
  obtain ⟨_, eqB⟩ := runB.unique pathB doneB abiB.1
  rw [eqA, eqB]
  have fixed := public_fixed_traces pub
  have child := equal_child_trace_public first second pub readyA readyB completeA completeB
  rw [fixed.1, fixed.2.1, fixed.2.2.1, fixed.2.2.2, child, pub.pc, public_spill_address pub]

theorem duplicate_public_trace {a b : Authority} {s t u v : Cpu} {x y : List Access}
    (first : Entry a s) (second : Entry b t) (pub : SamePublic s t)
    (different : identifier s.mem (localId s) ≠ identifier s.mem (node s))
    (present : candidateResult s ≠ 0#64)
    (runA : NativeTrace s.rip (continuation s) s x u) (doneA : u.rip = continuation s)
    (runB : NativeTrace t.rip (continuation t) t y v) (doneB : v.rip = continuation t) : x = y := by
  have different' : identifier t.mem (localId t) ≠ identifier t.mem (node t) := by
    rw [← pub.localId, ← pub.incomingId]; exact different
  obtain ⟨p, prepA, argsA⟩ := prepare first
  obtain ⟨q, prepB, argsB⟩ := prepare second
  obtain ⟨c, setupA, readyA⟩ := equalSetup first argsA
  obtain ⟨d, setupB, readyB⟩ := equalSetup second argsB
  obtain ⟨callA, _, _, _⟩ := enter_equal first readyA
  obtain ⟨callB, _, _, _⟩ := enter_equal second readyB
  obtain ⟨eqA, sitesA, calleeA, postA, _, completeA⟩ := equalPost first readyA
  obtain ⟨eqB, sitesB, calleeB, postB, _, completeB⟩ := equalPost second readyB
  obtain ⟨branchA, branchRunA, splitA⟩ := equalBranch first postA
  obtain ⟨branchB, branchRunB, splitB⟩ := equalBranch second postB
  have unmatchedA : EqualBranched s branchA false := by simpa [different] using splitA
  have unmatchedB : EqualBranched t branchB false := by simpa [different'] using splitB
  obtain ⟨fA, findSetupA, findReadyA⟩ := findSetup first unmatchedA
  obtain ⟨fB, findSetupB, findReadyB⟩ := findSetup second unmatchedB
  obtain ⟨findCallA, _, _, _⟩ := enter_find first findReadyA
  obtain ⟨findCallB, _, _, _⟩ := enter_find second findReadyB
  obtain ⟨zA, traceA, nativeA, foundA, _, findCompleteA⟩ := findPost first findReadyA
  obtain ⟨zB, traceB, nativeB, foundB, _, findCompleteB⟩ := findPost second findReadyB
  have eqFind := find_child_trace_public first second pub findReadyA findReadyB findCompleteA findCompleteB
  have nonzeroA : zA.regs.rax ≠ 0#64 := by
    rw [foundA.value, findReference first findReadyA]
    exact present
  have nonzeroB : zB.regs.rax ≠ 0#64 := by rw [← eqFind.2]; exact nonzeroA
  obtain ⟨vA, findBranchA, splitFindA⟩ := findBranch first foundA
  obtain ⟨vB, findBranchB, splitFindB⟩ := findBranch second foundB
  have flagA : (zA.regs.rax != 0#64) = true := by simpa only [bne_iff_ne] using nonzeroA
  have flagB : (zB.regs.rax != 0#64) = true := by simpa only [bne_iff_ne] using nonzeroB
  have matchedA : FindBranched s vA true := by rw [← flagA]; exact splitFindA
  have matchedB : FindBranched t vB true := by rw [← flagB]; exact splitFindB
  obtain ⟨endA, tailA, abiA, _, _, _⟩ := findRejected first matchedA
  obtain ⟨endB, tailB, abiB, _, _, _⟩ := findRejected second matchedB
  have pathA := (((NativeTrace.ofReplay (prepA.append setupA)).append
    (NativeTrace.ofReplay callA)).append calleeA).append
      ((NativeTrace.ofReplay (branchRunA.append findSetupA)).append ((NativeTrace.ofReplay findCallA).append
        (nativeA.append ((NativeTrace.ofReplay findBranchA).append tailA))))
  have pathB := (((NativeTrace.ofReplay (prepB.append setupB)).append
    (NativeTrace.ofReplay callB)).append calleeB).append
      ((NativeTrace.ofReplay (branchRunB.append findSetupB)).append ((NativeTrace.ofReplay findCallB).append
        (nativeB.append ((NativeTrace.ofReplay findBranchB).append tailB))))
  obtain ⟨_, eqA⟩ := runA.unique pathA doneA abiA.1
  obtain ⟨_, eqB⟩ := runB.unique pathB doneB abiB.1
  rw [eqA, eqB]
  have fixed := public_fixed_traces pub
  have child := equal_child_trace_public first second pub readyA readyB completeA completeB
  rw [fixed.1, fixed.2.1, fixed.2.2.1, fixed.2.2.2, child, eqFind.1]
  simp only [findSetupTrace, findBranchTrace, pub.pc, public_spill_address pub]

#print axioms Discv5.CandidateInsert.X86_64.duplicate_public_trace
#print axioms Discv5.CandidateInsert.X86_64.local_public_trace
#print axioms Discv5.CandidateInsert.X86_64.equal_child_trace_public
#print axioms Discv5.CandidateInsert.X86_64.public_fixed_traces
end Discv5.CandidateInsert.X86_64
