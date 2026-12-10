import Proofs.Discv5NodeAddARM64Route

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)
open Discv5.Model.NodeCount.ARM64 (writeAt write_other eval_compare)
open Discv5.EntrySet.ARM64 (piece)

set_option maxHeartbeats 1700000

theorem Cursor.compare {initial s : State} {i j : Site} (entry : Entry initial enr)
    (cursor : Cursor initial i s) (left right : BitVec 5)
    (opcode : instructions[i.val]! = .addSubShift .W64 .SUBS .xzr (.gpr left) (.gpr right) .LSL 0)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let flags := compareFlags (s.readReg64 (.gpr left)) (s.readReg64 (.gpr right))
    let t := (s.setPState flags).setPC (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial j t := by
  let flags := compareFlags (s.readReg64 (.gpr left)) (s.readReg64 (.gpr right))
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      (s.setPState flags).setPC (sitePC initial.pc j) := by
    rw [opcode]
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.compare left right) s = _
    rw [eval_compare]
    change (s.setPState flags).setPC (s.pc+4#64) = _
    rw [cursor.pc,site_edge _ _ _ 4#64 edge]
  have path := cursor.retire entry effect rfl rfl rfl
  rw [opcode] at path
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] _ ∧ Cursor initial j _) at path
  rwa [cursor.pc] at path

theorem Cursor.conditional {initial s : State} {i j : Site} (entry : Entry initial enr)
    (cursor : Cursor initial i s) (condition : CondCode) (delta : Address) (taken : Bool)
    (opcode : instructions[i.val]! = .bCond condition delta) (test : ConditionHolds condition s.pstate = taken)
    (edge : BitVec.ofNat 64 (4*i.val)+(if taken then delta else 4#64) = BitVec.ofNat 64 (4*j.val)) :
    Replay initial.pc (continuation initial) s [marked initial i] (s.setPC (sitePC initial.pc j)) ∧
      Cursor initial j (s.setPC (sitePC initial.pc j)) := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s = s.setPC (sitePC initial.pc j) := by
    rw [opcode]
    change (if ConditionHolds condition s.pstate then s.setPC (s.pc+delta) else s.advancePC) = _
    rw [test]
    cases taken with
    | false =>
      change s.setPC (s.pc+4#64) = _
      rw [cursor.pc,site_edge _ _ _ 4#64 (by exact edge)]
    | true =>
      change s.setPC (s.pc+delta) = _
      rw [cursor.pc,site_edge _ _ _ delta (by exact edge)]
  have path := cursor.retire entry effect rfl rfl rfl
  rw [opcode] at path
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] _ ∧ Cursor initial j _) at path
  rwa [cursor.pc] at path

theorem cmp_ls (x y : Address) : ConditionHolds .LS (compareFlags x y) = decide (x.toNat≤y.toNat) := by
  change (!((compareFlags x y).c && !(compareFlags x y).z)) = _
  rw [compare_carry,compare_zero]
  have valueEq : (x = y) ↔ x.toNat = y.toNat := BitVec.toNat_inj.symm
  simp only [valueEq]
  by_cases equal : x.toNat = y.toNat
  · simp [equal]
  · by_cases lower : x.toNat≤y.toNat
    · have opposite : ¬y.toNat≤x.toNat := by omega
      simp [lower,opposite]
    · have opposite : y.toNat≤x.toNat := by omega
      simp [lower,opposite,equal]

def incomingSequence (enr : EthLib.Networking.Enr.Enr) : Address := BitVec.ofNat 64 enr.seq.toNat

def knownCmp (initial current : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) : State :=
  let old := ((view initial).slots i).sequence
  let a := writeAt current 9 old (sitePC initial.pc 28)
  let b := writeAt a 10 (incomingSequence enr) (sitePC initial.pc 29)
  (b.setPState (compareFlags (incomingSequence enr) old)).setPC (sitePC initial.pc 30)

def knownTrace (s : State) (i : Nat) : List Event :=
  [.caller ⟨sitePC s.pc 27,some (slotAddress (view s) i+112#64,8),none⟩,
    .caller ⟨sitePC s.pc 28,some (enrBase s+72#64,8),none⟩,marked s 29]

theorem known_cmp {s u : State} (entry : Entry s enr) (phase : RoutePhase s u enr)
    {i : Nat} (known : findIndex s enr = some i) :
    Replay s.pc (continuation s) u (knownTrace s i) (knownCmp s u enr i) ∧
      Cursor s 30 (knownCmp s u enr i) := by
  have cursor := phase.cursor
  have present : findIndex s enr ≠ none := by rw [known]; simp
  rw [if_neg present] at cursor
  have fit : i<442 := find_in_range (table:=(view s)) (record:=decodedRecord s enr) known
  have selection : u.readReg64 (.gpr 21) = slotAddress (view s) i := by
    rw [phase.selection,known]
    rfl
  have readOld : u.mem.canRead (u.readReg64 (.gpr 21)+112#64) 8 = true := by
    rw [selection]
    exact phase.frame.nodeRead entry fit (off:=112) (by decide)
  have readOldValue : u.mem.read64 (slotAddress (view s) i+112#64) = ((view s).slots i).sequence := by
    have word := phase.frame.loanWord entry (r:=tableLoan s) (by simp [readRegions]) (table_not_stack s)
      (448*i+112) (table_piece_fits fit (show 112+8≤448 by decide))
    change u.mem.read64 (nodePiece s i 112 8).base = s.mem.read64 (nodePiece s i 112 8).base at word
    rw [node_piece_base] at word
    exact word
  obtain ⟨first,next⟩ := cursor.load (j:=28) entry 9 21 112#64 (by decide) readOld rfl (by decide)
  rw [selection,readOldValue] at first next
  let a := writeAt u 9 ((view s).slots i).sequence (sitePC s.pc 28)
  have old : Cursor s 28 a := next
  have pointer : a.readReg64 (.gpr 19) = enrBase s :=
    (write_other _ 9 19 _ _ (by decide)).trans phase.enrPointer
  have readNew : a.mem.canRead (a.readReg64 (.gpr 19)+72#64) 8 = true := by
    rw [pointer]
    exact phase.frame.loanRead entry (r:=enrInput s) (by simp [readRegions]) (enr_not_stack s)
      72 8 (by change 72+8≤128; decide)
  obtain ⟨second,following⟩ := old.load (j:=29) entry 10 19 72#64 (by decide) readNew rfl (by decide)
  have readNewValue : a.mem.read64 (enrBase s+72#64) = incomingSequence enr :=
    (phase.frame.loanWord entry (r:=enrInput s) (by simp [readRegions]) (enr_not_stack s)
      72 (by change 72+8≤128; decide)).trans entry.sequence
  rw [pointer,readNewValue] at second following
  let b := writeAt a 10 (incomingSequence enr) (sitePC s.pc 29)
  have next : Cursor s 29 b := following
  obtain ⟨third,last⟩ := next.compare (j:=30) entry 10 9 rfl (by decide)
  have reg10 : b.readReg64 (.gpr 10) = incomingSequence enr :=
    Discv5.Model.NodeCount.ARM64.write_same _ _ _ _ (by decide)
  have reg9 : b.readReg64 (.gpr 9) = ((view s).slots i).sequence :=
    (write_other _ 10 9 _ _ (by decide)).trans (Discv5.Model.NodeCount.ARM64.write_same _ _ _ _ (by decide))
  rw [reg10,reg9] at third last
  exact ⟨first.append (second.append third),last⟩

theorem retain_stale {s u : State} (entry : Entry s enr) (phase : RoutePhase s u enr)
    {i : Nat} (known : findIndex s enr = some i)
    (stale : enr.seq.toNat≤((view s).slots i).sequence.toNat) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=slotAddress (view s) i ∧ StackFrame s t.mem ∧ t.sp=s.sp ∧
      (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) := by
  obtain ⟨compared,at30⟩ := known_cmp entry phase known
  have width : (incomingSequence enr).toNat = enr.seq.toNat := by
    unfold incomingSequence
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    exact enr.seq.toBitVec.isLt
  have test : ConditionHolds .LS (knownCmp s u enr i).pstate = true := by
    change ConditionHolds .LS (compareFlags (incomingSequence enr) ((view s).slots i).sequence) = true
    rw [cmp_ls,width,decide_eq_true stale]
  obtain ⟨branch,at104⟩ := at30.conditional (j:=104) entry .LS 296#64 true rfl test (by decide)
  let v := (knownCmp s u enr i).setPC (sitePC s.pc 104)
  have saved : AfterCursor s 104 v := ⟨at104.pc,at104.running,phase.saved,phase.sp⟩
  have parentResult : u.readReg64 .x0 = slotAddress (view s) i := by
    rw [phase.result,known]
    rfl
  have result : v.readReg64 .x0 = slotAddress (view s) i := by
    change (writeAt (writeAt u 9 ((view s).slots i).sequence (sitePC s.pc 28))
      10 (incomingSequence enr) (sitePC s.pc 29)).readReg64 (.gpr 0) = _
    rw [write_other _ 10 0 _ _ (by decide),write_other _ 9 0 _ _ (by decide)]
    exact parentResult
  obtain ⟨t,tail,pc,sp,live,memory,last,abi,_,_⟩ := finish entry saved
  exact ⟨t,_,(compared.append branch).append tail,pc,live,last.trans result,
    memory.symm ▸ phase.frame,sp,abi⟩

theorem Cursor.jump {initial s : State} {i j : Site} (entry : Entry initial enr)
    (cursor : Cursor initial i s) (delta : Address) (code : instructions[i.val]! = .b delta)
    (edge : BitVec.ofNat 64 (4*i.val)+delta = BitVec.ofNat 64 (4*j.val)) :
    Replay initial.pc (continuation initial) s [marked initial i] (s.setPC (sitePC initial.pc j)) ∧
      Cursor initial j (s.setPC (sitePC initial.pc j)) := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s = s.setPC (sitePC initial.pc j) := by
    rw [code]
    change s.setPC (s.pc+delta) = _
    rw [cursor.pc,site_edge _ _ _ delta edge]
  have path := cursor.retire entry effect rfl rfl rfl
  rw [code] at path
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] _ ∧ Cursor initial j _) at path
  rwa [cursor.pc] at path

end Discv5.NodeAdd.ARM64
