import Proofs.Discv5RequestMessageARM64FindNode
import Proofs.Discv5RequestMessageARM64Restore
import Proofs.Discv5MsgFinishARM64Public

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.Copy.ARM64 (read_written writeBytes_outside)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 14000
set_option maxHeartbeats 2700000

def payloadBytes (s : State) : List (BitVec 8) :=
  payload (requestIdValue s) (requestType s) (sequence s) (distances s)

theorem payload_bound {s : State} (entry : Entry s) : (payloadBytes s).length ≤ 37 := by
  rw [payloadBytes, payload_length]
  unfold payloadLength
  split
  · have := uint_bound (sequence s)
    omega
  · rename_i notPing
    have count := entry.distanceFits notPing
    have size := distance_payload_bound (distances s)
    rw [distance_list_len] at size
    omega

def finishChild (base : Address) (s : State) : State := enter s (sitePC base 49) (finishTarget base)

structure FinishReady (s t : State) : Prop where
  cursor : Cursor s 48 t
  scratchReg : t.readReg64 .x0 = scratch s
  tag : t.readReg64 .x1 = messageType (requestType s)
  lengthReg : t.readReg64 .x2 = source s + BitVec.ofNat 64 (payloadBytes s).length
  memory : t.mem = payloadMemory s

theorem prepare_finish {s t : State} (entry : Entry s) (before : FinishArgs s t) :
    ∃ u, Replay s.pc (returnPC s) t [plain s.pc 47] u ∧ FinishReady s u := by
  obtain ⟨move, next⟩ := before.cursor.moveAt (j := 48) entry 0 28 (by decide) (by decide) rfl rfl
  exact ⟨_, move, ⟨next, (write_same _ 0 _ _ (by decide)).trans before.scratchReg,
    (write_other _ 0 1 _ _ (by decide)).trans before.tag,
    (write_other _ 0 2 _ _ (by decide)).trans before.last, before.contents⟩⟩

theorem finish_child_payload {s t : State} (entry : Entry s) (ready : FinishReady s t) :
    let child := finishChild s.pc t
    MsgFinish.ARM64.source child = source s ∧
      MsgFinish.ARM64.destination child = destination s ∧
      MsgFinish.ARM64.length child = BitVec.ofNat 64 (payloadBytes s).length ∧
      MsgFinish.ARM64.readPayload child = payloadBytes s := by
  let child := finishChild s.pc t
  have src : MsgFinish.ARM64.source child = source s := by
    change t.readReg64 .x0 + BitVec.ofNat 64 MsgFinish.payloadOffset = _
    rw [ready.scratchReg]
    rfl
  have dst : MsgFinish.ARM64.destination child = destination s := by
    change t.readReg64 .x0 + BitVec.ofNat 64 MsgFinish.messageOffset = _
    rw [ready.scratchReg]
    rfl
  have len : MsgFinish.ARM64.length child = BitVec.ofNat 64 (payloadBytes s).length := by
    unfold MsgFinish.ARM64.length
    change t.readReg64 .x2 - MsgFinish.ARM64.source child = _
    rw [ready.lengthReg, src, BitVec.add_comm, BitVec.add_sub_cancel]
  have small := payload_bound entry
  refine ⟨src, dst, len, ?_⟩
  unfold MsgFinish.ARM64.readPayload
  rw [src, len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change Discv5.Copy.ARM64.readBytes t.mem (source s) (payloadBytes s).length = _
  rw [ready.memory]
  exact read_written (spilled s) (source s) (payloadBytes s) (by omega)

theorem finish_child_stack {s t : State} (ready : FinishReady s t) :
    MsgFinish.ARM64.stack (finishChild s.pc t) = nested s := by
  change Region.mk (t.sp - 96#64) 96 = _
  rw [ready.cursor.sp]
  unfold stack nested
  change Region.mk (s.sp - 96#64 - 96#64) 96 = _
  have offset : -96#64 + -96#64 = -192#64 := by decide
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, offset]

theorem child_header_nat {s : State} (entry : Entry s) :
    (MsgFinish.ARM64.headerTarget (finishTarget s.pc)).toNat = s.pc.toNat - 0x28f0 := by
  have lower := entry.calleesBelow
  unfold MsgFinish.ARM64.headerTarget
  have fit : 0x2370#64 ≤ finishTarget s.pc := by
    change 0x2370 ≤ (finishTarget s.pc).toNat
    rw [finish_code_nat entry]
    omega
  rw [BitVec.toNat_sub_of_le fit, finish_code_nat entry, show (0x2370#64).toNat = 0x2370 from rfl]
  omega

theorem child_copy_nat {s : State} (entry : Entry s) :
    (MsgFinish.ARM64.copyTarget (finishTarget s.pc)).toNat = s.pc.toNat - 0x2a00 := by
  have lower := entry.calleesBelow
  unfold MsgFinish.ARM64.copyTarget
  have fit : 0x2480#64 ≤ finishTarget s.pc := by
    change 0x2480 ≤ (finishTarget s.pc).toNat
    rw [finish_code_nat entry]
    omega
  rw [BitVec.toNat_sub_of_le fit, finish_code_nat entry, show (0x2480#64).toNat = 0x2480 from rfl]
  omega

theorem child_code (s t : State) :
    MsgFinish.ARM64.code (finishChild s.pc t) = [finishCode s, headerCode s, copyCode s] := rfl

theorem child_header_valid {s : State} (entry : Entry s) : (headerCode s).Valid := by
  change (MsgFinish.ARM64.headerTarget (finishTarget s.pc)).toNat + 76 ≤ 2^64
  rw [child_header_nat entry]
  have := s.pc.isLt
  have := entry.calleesBelow
  omega

theorem child_copy_valid {s : State} (entry : Entry s) : (copyCode s).Valid := by
  change (MsgFinish.ARM64.copyTarget (finishTarget s.pc)).toNat + 48 ≤ 2^64
  rw [child_copy_nat entry]
  have := s.pc.isLt
  have := entry.calleesBelow
  omega

private theorem span_sub {p : Address} {a b : Nat} (le : a ≤ b) {x : Address}
    (inside : (Region.mk p a).Contains x) : (Region.mk p b).Contains x := by
  exact ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (Nat.add_le_add_left le _)⟩

theorem finish_child_fit {s t : State} (entry : Entry s) (ready : FinishReady s t) :
    MsgFinish.fits (MsgFinish.ARM64.length (finishChild s.pc t)).toNat := by
  have lengthEq := (finish_child_payload entry ready).2.2.1
  have amount := payload_bound entry
  rw [lengthEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · omega
  · have header := Discv5.RLPHeader.lengthBytes_bound (BitVec.ofNat 64 (payloadBytes s).length)
    have eq := Discv5.RLPHeader.ethlibReference_eq (BitVec.ofNat 64 (payloadBytes s).length) 192#64 (.inr rfl)
    change 1 + (Discv5.RLPHeader.ethlibReference (BitVec.ofNat 64 (payloadBytes s).length) 192#64).length +
      (payloadBytes s).length ≤ 1280
    rw [eq]
    unfold Discv5.RLPHeader.reference Discv5.RLPHeader.payload
    split <;> simp only [List.length_cons, List.length_nil, StoreBE.encode_length] <;> omega

theorem child_input_sub {s t : State} (entry : Entry s) (ready : FinishReady s t) {p : Address}
    (inside : (MsgFinish.ARM64.input (finishChild s.pc t)).Contains p) : (temporary s).Contains p := by
  have ⟨sourceEq, _, lengthEq, _⟩ := finish_child_payload entry ready
  unfold MsgFinish.ARM64.input at inside
  rw [sourceEq, lengthEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := payload_bound entry; omega)] at inside
  exact span_sub (payload_bound entry) inside

theorem child_output_sub {s t : State} (entry : Entry s) (ready : FinishReady s t) {p : Address}
    (inside : (MsgFinish.ARM64.output (finishChild s.pc t)).Contains p) : (output s).Contains p := by
  let child := finishChild s.pc t
  have dst := (finish_child_payload entry ready).2.1
  have fit := (finish_child_fit entry ready).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at fit
  change (Region.mk (MsgFinish.ARM64.destination child)
    (24 + 1 + (MsgFinish.header (MsgFinish.ARM64.length child)).length + (MsgFinish.ARM64.length child).toNat)).Contains p at inside
  rw [dst] at inside
  change 1 + (MsgFinish.header (MsgFinish.ARM64.length child)).length +
    (MsgFinish.ARM64.length child).toNat ≤ 1280 at fit
  exact span_sub (show 24 + 1 + (MsgFinish.header (MsgFinish.ARM64.length child)).length +
    (MsgFinish.ARM64.length child).toNat ≤ 1304 by omega) inside

theorem finish_entry {s t : State} (entry : Entry s) (ready : FinishReady s t) :
    MsgFinish.ARM64.Entry (finishChild s.pc t) := by
  let child := finishChild s.pc t
  have ⟨src, dst, ln, _⟩ := finish_child_payload entry ready
  have sp : child.sp = (stack s).base := ready.cursor.sp
  have lr : MsgFinish.ARM64.returnPC child = sitePC s.pc 49 := rfl
  have loans := child_code s t
  have childStack := finish_child_stack ready
  have amount := payload_bound entry
  have inputLength : (MsgFinish.ARM64.length child).toNat = (payloadBytes s).length := by
    rw [ln, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have outputLength : (MsgFinish.ARM64.output child).size ≤ 1304 := by
    have fit := (finish_child_fit entry ready).2
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at fit
    change 24 + 1 + (MsgFinish.header (MsgFinish.ARM64.length child)).length + (MsgFinish.ARM64.length child).toNat ≤ 1304
    change 1 + (MsgFinish.header (MsgFinish.ARM64.length child)).length +
      (MsgFinish.ARM64.length child).toNat ≤ 1280 at fit
    omega
  have low := entry.calleesBelow
  have align := (entry.callerImage 49).1
  refine {
    running := ready.cursor.live
    callerImage := ?_, headerImage := ?_, copyImage := ?_
    callerValid := finish_code_valid entry
    calleesBelow := ?_
    stackLower := ?_
    stackAligned := sp.symm ▸ stack_aligned entry
    stackRead := ?_
    stackWrite := ?_
    inputBound := ?_
    lengthFits := finish_child_fit entry ready
    inputRead := ?_
    outputWrite := ?_
    separateStack := ?_
    outputCode := ?_
    returnOutside := ?_
    returnAligned := lr.symm ▸ align
    returnExecutable := (ready.cursor.mem.execute _ _).trans (caller_exec entry 49) }
  · intro i
    obtain ⟨aligned, executable, word⟩ := entry.finishImage i
    refine ⟨aligned, (ready.cursor.mem.execute _ _).trans executable, ?_⟩
    exact (read32_loan entry ready.cursor.mem (finishCode s) (by simp [code]) (finish_code_valid entry)
      (4 * i.val) (by change 4 * i.val + 4 ≤ 152; have := i.isLt; omega)).trans word
  · intro i
    obtain ⟨aligned, executable, word⟩ := entry.headerImage i
    refine ⟨aligned, (ready.cursor.mem.execute _ _).trans executable, ?_⟩
    exact (read32_loan entry ready.cursor.mem (headerCode s) (by simp [code]) (child_header_valid entry)
      (4 * i.val) (by change 4 * i.val + 4 ≤ 76; have := i.isLt; omega)).trans word
  · intro i
    obtain ⟨aligned, executable, word⟩ := entry.copyImage i
    refine ⟨aligned, (ready.cursor.mem.execute _ _).trans executable, ?_⟩
    exact (read32_loan entry ready.cursor.mem (copyCode s) (by simp [code]) (child_copy_valid entry)
      (4 * i.val) (by change 4 * i.val + 4 ≤ 48; have := i.isLt; omega)).trans word
  · change 0x2480 ≤ (finishTarget s.pc).toNat
    rw [finish_code_nat entry]
    omega
  · rw [sp, stack_pointer_nat entry]
    have := entry.stackLower
    omega
  · intro i hi
    rw [childStack]
    exact ready.cursor.mem.read _ _ (entry.nestedRead i hi)
  · rw [childStack]
    change t.mem.canWrite (nested s).base 96 = true
    exact (ready.cursor.mem.write _ _).trans entry.nestedWrite
  · change (t.readReg64 .x0).toNat + MsgFinish.payloadOffset + (MsgFinish.ARM64.length child).toNat < 2^64
    rw [ready.scratchReg, inputLength]
    have := entry.scratchValid
    omega
  · intro i hi
    have h : i < (payloadBytes s).length := by change i < (MsgFinish.ARM64.length child).toNat at hi; rwa [inputLength] at hi
    change child.mem.canRead (MsgFinish.ARM64.source child + BitVec.ofNat 64 i) 1 = true
    rw [src]
    exact ready.cursor.mem.read _ _ (read_subrange _ _ 37 i 1 entry.temporaryRead (by omega))
  · change child.mem.canWrite (MsgFinish.ARM64.destination child) (MsgFinish.ARM64.output child).size = true
    rw [dst]
    change t.mem.canWrite (destination s) (MsgFinish.ARM64.output child).size = true
    rw [ready.cursor.mem.write]
    have actual : s.mem.canWrite (destination s + BitVec.ofNat 64 0) (MsgFinish.ARM64.output child).size = true := by
      have q := entry.outputWrite
      unfold Memory.canWrite at q ⊢
      change s.mem.allPerm _ (destination s) 1304 = true at q
      have split : 1304 = (MsgFinish.ARM64.output child).size + (1304 - (MsgFinish.ARM64.output child).size) := by omega
      rw [split, Discv5.Zero.ARM64.allPerm_split (p := (MsgFinish.ARM64.output child).size)] at q
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (Bool.and_eq_true_iff.mp q).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using actual
  · rw [loans, childStack]
    intro r listed p has atStack
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl
    · exact entry.separateNested _ (by simp [code]) _ has atStack
    · exact entry.separateNested _ (by simp [code]) _ has atStack
    · exact entry.separateNested _ (by simp [code]) _ has atStack
    · exact entry.separateNested _ (by simp [code]) _ (child_input_sub entry ready has) atStack
    · exact entry.separateNested _ (by simp [code]) _ (child_output_sub entry ready has) atStack
  · rw [loans]
    intro r listed p here there
    have list : r ∈ code s := by simp only [code, List.mem_cons, List.not_mem_nil, or_false] at listed ⊢; rcases listed with rfl | rfl | rfl <;> simp
    exact entry.outputSeparate r (List.mem_append_left _ list) p here (child_output_sub entry ready there)
  · rw [loans, lr]
    intro r listed there
    have point := site_nat entry 49
    have addr := there.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · change (sitePC s.pc 49).toNat < (finishTarget s.pc).toNat + 152 at addr
      rw [point, finish_code_nat entry] at addr
      omega
    · change (sitePC s.pc 49).toNat < (MsgFinish.ARM64.headerTarget (finishTarget s.pc)).toNat + 76 at addr
      rw [point, child_header_nat entry] at addr
      omega
    · change (sitePC s.pc 49).toNat < (MsgFinish.ARM64.copyTarget (finishTarget s.pc)).toNat + 48 at addr
      rw [point, child_copy_nat entry] at addr
      omega

theorem finish_branch {s t : State} (entry : Entry s) (ready : FinishReady s t) :
    Replay s.pc (returnPC s) t [plain s.pc 48] (finishChild s.pc t) :=
  direct_call entry ready.cursor (-1600#64) (finishTarget s.pc) rfl rfl (finish_call_target s.pc)

private theorem observe_pc (s : State) (opcode : Instr) : (observe s opcode).pc = s.pc := by
  cases opcode <;> try rfl
  case ldp width signed _ _ _ => cases width <;> cases signed <;> rfl
  case stp width _ _ _ => cases width <;> rfl

theorem inline_finish {s u a b : State} {events : List Access} (entry : Entry s)
    (run : MsgFinish.ARM64.Replay (finishTarget s.pc) (sitePC s.pc 49) a events b)
    (grants : ∀ ev ∈ events, MsgFinish.ARM64.Granted (finishChild s.pc u) ev) :
    Replay s.pc (returnPC s) a events b := by
  induction run with
  | done => exact .done _
  | @next start final opcode trace live _ fetched _ ih =>
    have atPc := (grants _ List.mem_cons_self).2.1 0 (by decide)
    have inside : MsgFinish.ARM64.inCode (finishChild s.pc u) start.pc := by
      rw [observe_pc] at atPc
      change MsgFinish.ARM64.inCode (finishChild s.pc u) (start.pc + BitVec.ofNat 64 0) at atPc
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using atPc
    obtain ⟨r, listed, hit⟩ := inside
    have loans := child_code s u
    rw [loans] at listed
    have localCode : r ∈ code s := by
      simp only [code, List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
      rcases listed with rfl | rfl | rfl <;> simp
    exact .next live (fun eq => entry.returnOutside r localCode (eq ▸ hit)) fetched
      (ih (fun ev h => grants ev (List.mem_cons_of_mem _ h)))

theorem payload_saved {s t : State} (entry : Entry s) (ready : FinishReady s t) {addr : Address}
    (inside : (stack s).Contains addr) : t.mem.cells addr = (spilled s).cells addr := by
  rw [ready.memory]
  unfold payloadMemory
  apply writeBytes_outside
  rintro ⟨i, hi, rfl⟩
  have fit := payload_bound entry
  change i < (payloadBytes s).length at hi
  exact entry.separateStack (temporary s) (by simp) _ (offset_in (temporary_valid entry) (show i < 37 by omega)) inside

theorem finish_trace {s u : State} (entry : Entry s) (ready : FinishReady s u) :
    MsgFinish.ARM64.fullTrace (finishChild s.pc u) = MsgFinish.ARM64.fullTrace (finalizationState s) := by
  have len := (finish_child_payload entry ready).2.2.1
  rw [payloadBytes, payload_length] at len
  apply MsgFinish.ARM64.public_trace
  refine ⟨rfl, ready.cursor.sp, ready.scratchReg, len.trans ?_, rfl⟩
  symm
  change source s + BitVec.ofNat 64 (payloadLength s) - source s = _
  rw [BitVec.add_comm, BitVec.add_sub_cancel]


theorem finish_grants {s u : State} {trace : List Access} (entry : Entry s) (ready : FinishReady s u)
    (grants : ∀ ev ∈ trace, MsgFinish.ARM64.Granted (finishChild s.pc u) ev) :
    TraceGranted s (plain s.pc 48 :: trace) := by
  apply grants_cons (grant_plain entry 48)
  intro ev member
  have grant := grants ev member
  have childStack := finish_child_stack ready
  refine ⟨(ready.cursor.mem.execute _ _).symm.trans grant.1, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨reg, included, point⟩ := grant.2.1 i hi
    rw [child_code s u] at included
    refine ⟨reg, ?_, point⟩
    simp only [code, List.mem_cons, List.not_mem_nil, or_false] at included ⊢
    rcases included with h | h | h <;> simp [h]
  · intro a n read i hi
    obtain ⟨inside, _⟩ := grant.2.2.1 a n read i hi
    rcases inside with input | stack
    · have temp := child_input_sub entry ready input
      obtain ⟨off, fit, location⟩ := MsgFinish.ARM64.within_of_contains temp
      exact ⟨.inr (.inr temp), location ▸ read_subrange _ _ 37 _ _ entry.temporaryRead (by
        change off < 37 at fit
        omega)⟩
    · rw [childStack] at stack
      obtain ⟨off, fit, location⟩ := MsgFinish.ARM64.within_of_contains stack
      exact ⟨.inr (.inl (.inr stack)), location ▸ entry.nestedRead off fit⟩
  · intro a n write i hi
    obtain ⟨inside, permission⟩ := grant.2.2.2 a n write i hi
    refine ⟨?_, (ready.cursor.mem.write _ _).symm.trans permission⟩
    rcases inside with output | stack
    · exact .inr (.inr (.inr (child_output_sub entry ready output)))
    · rw [childStack] at stack
      exact .inr (.inl stack)


theorem call_finish {s u : State} (callee : CheckedFinish) (head : MsgFinish.ARM64.CheckedHeader)
    (copy : MsgFinish.ARM64.CheckedCopy) (entry : Entry s) (ready : FinishReady s u) :
    ∃ t trace, MsgFinish.ARM64.Entry (finishChild s.pc u) ∧
      MsgFinish.ARM64.Completed (finishChild s.pc u) t trace ∧
      Replay s.pc (returnPC s) u (plain s.pc 48 :: trace) t ∧ AfterCursor s t.mem 49 t ∧
      Discv5.Copy.ARM64.readBytes t.mem (destination s) (MsgFinish.ARM64.output (finishChild s.pc u)).size =
        MsgFinish.reference (messageType (requestType s)) (payloadBytes s) ∧ trace.length ≤ 6500 ∧
      trace = MsgFinish.ARM64.fullTrace (finalizationState s) ∧ TraceGranted s (plain s.pc 48 :: trace) := by
  let child := finishChild s.pc u
  have accepted := finish_entry entry ready
  obtain ⟨t, trace, completed, bound, _⟩ := callee.termination child accepted
  obtain ⟨run, exactTrace⟩ := MsgFinish.ARM64.execution_of_completed head copy accepted completed
  have grants := (callee.memorySafety child t trace accepted completed).1
  have native := (finish_branch entry ready).append (inline_finish entry completed.1 grants)
  have abi := callee.abi child t trace accepted completed
  have cert := callee.reference child t trace accepted completed
  have ⟨_, dst, _, bytes⟩ := finish_child_payload entry ready
  have tag : MsgFinish.ARM64.kind child = messageType (requestType s) := ready.tag
  have rendered : MsgFinish.ARM64.encoded child =
      MsgFinish.reference (messageType (requestType s)) (payloadBytes s) := by
    unfold MsgFinish.ARM64.encoded
    rw [tag, bytes]
  have observed : Discv5.Copy.ARM64.readBytes t.mem (destination s) (MsgFinish.ARM64.output child).size =
      MsgFinish.reference (messageType (requestType s)) (payloadBytes s) := by
    change Discv5.Copy.ARM64.readBytes t.mem (MsgFinish.ARM64.destination child) (MsgFinish.ARM64.output child).size =
      MsgFinish.ARM64.encoded child at cert
    rwa [dst, rendered] at cert
  have modelFrame : MsgFinish.ARM64.MemFrame child t.mem := run.memoryFrame
  have childStack := finish_child_stack ready
  have frame : MemFrame s t.mem := by
    refine ⟨fun p n => (modelFrame.write p n).trans (ready.cursor.mem.write p n),
      fun p n h => modelFrame.read p n (ready.cursor.mem.read p n h),
      fun p n => (modelFrame.execute p n).trans (ready.cursor.mem.execute p n), ?_,
      (callee.memorySafety child t trace accepted completed).2.2.trans ready.cursor.mem.perm⟩
    intro p outside
    have noNested : ¬ (MsgFinish.ARM64.stack child).Contains p := by
      rw [childStack]
      exact fun h => outside (.inr (.inl h))
    have noOutput : ¬ (MsgFinish.ARM64.output child).Contains p :=
      fun h => outside (.inr (.inr (.inr (child_output_sub entry ready h))))
    exact (modelFrame.outside p noNested noOutput).trans (ready.cursor.mem.outside p outside)
  have saved (p : Address) (inside : (stack s).Contains p) : t.mem.cells p = (spilled s).cells p := by
    have noNested : ¬ (MsgFinish.ARM64.stack child).Contains p := by
      rw [childStack]
      exact fun h => entry.separateStack (nested s) (by simp) p h inside
    have noOutput : ¬ (MsgFinish.ARM64.output child).Contains p :=
      fun h => entry.separateStack (output s) (by simp) p (child_output_sub entry ready h) inside
    exact (modelFrame.outside p noNested noOutput).trans (payload_saved entry ready inside)
  have preserved : CoreFrame child t :=
    ⟨run.restored.preserved.ambient, run.restored.preserved.registers⟩
  have original : CoreFrame s t :=
    (ready.cursor.frame.trans (core_write u 30 _ _ (by decide))).trans preserved
  exact ⟨t, trace, accepted, completed, native, ⟨completed.2.1, completed.2.2, rfl, frame, saved,
    abi.1.trans ready.cursor.sp, original⟩, observed, bound, exactTrace.trans (finish_trace entry ready), finish_grants entry ready grants⟩

end Discv5.RequestMessage.ARM64
