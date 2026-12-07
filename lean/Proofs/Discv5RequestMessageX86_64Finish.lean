import Proofs.Discv5RequestMessageX86_64FindNode
import Proofs.Discv5MsgFinishX86_64Public

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spills spillAddress offset_in)
open MsgFinish.X86_64 (child_stack child_memory child_link child_rsp_back offset_outside)

set_option maxRecDepth 14000
set_option maxHeartbeats 3300000
set_option linter.unusedSimpArgs false

def finishChild (base : Address) (s : Cpu) : Cpu :=
  enterChild s (finishTarget base) (sitePC base 45)

theorem payload_bound {auth : Authority} {s : Cpu} (entry : Entry auth s) : (payloadBytes s).length ≤ 37 := by
  unfold payloadBytes payload
  split
  · simp only [List.length_append, List.length_cons, List.length_map, Vector.length_toList]
    have scalar : (RLPUInt.ethlibReference (sequence s)).length ≤ 9 := uint_bound _
    omega
  · rename_i other
    have cap := entry.distanceFits other
    have bounded := distance_payload_bound (distances s)
    rw [distance_list_len] at bounded
    simp only [List.length_append, List.length_cons, List.length_map, Vector.length_toList]
    omega

private theorem payload_fits (size : Nat) (bounded : size ≤ 37) : MsgFinish.fits size := by
  constructor
  · omega
  · have generic := RLPHeader.lengthBytes_bound (BitVec.ofNat 64 size)
    have eq := RLPHeader.ethlibReference_eq (BitVec.ofNat 64 size) 192#64 (.inr rfl)
    change 1 + (RLPHeader.ethlibReference (BitVec.ofNat 64 size) 192#64).length + size ≤ 1280
    rw [eq]
    unfold RLPHeader.reference RLPHeader.payload
    split <;> simp only [List.length_cons, List.length_nil, StoreBE.encode_length] <;> omega

theorem child_stack_region {s u : Cpu} (ready : FinishReady s u) :
    MsgFinish.X86_64.stack (finishChild s.rip u) = nested s := by
  have sp : (finishChild s.rip u).regs.rsp = spillAddress s 8 := child_stack ready.sp
  unfold MsgFinish.X86_64.stack nested
  rw [sp]
  unfold spillAddress
  change (Region.mk (s.regs.rsp - 64#64 - 64#64) 64) = _
  have pair : -64#64 + -64#64 = -128#64 := by decide
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, pair]

theorem child_return_slot {s u : Cpu} (ready : FinishReady s u) :
    MsgFinish.X86_64.returnSlot (finishChild s.rip u) = ⟨spillAddress s 8, 8⟩ := by
  have sp : (finishChild s.rip u).regs.rsp = spillAddress s 8 := child_stack ready.sp
  unfold MsgFinish.X86_64.returnSlot
  rw [sp]

theorem child_layout {s u : Cpu} (ready : FinishReady s u) :
    MsgFinish.X86_64.source (finishChild s.rip u) = source s ∧
    MsgFinish.X86_64.destination (finishChild s.rip u) = destination s ∧
    MsgFinish.X86_64.length (finishChild s.rip u) = BitVec.ofNat 64 (payloadBytes s).length := by
  have src : MsgFinish.X86_64.source (finishChild s.rip u) = source s := by
    change u.regs.rdi + BitVec.ofNat 64 MsgFinish.payloadOffset = _
    rw [ready.scratchReg]
    rfl
  have dst : MsgFinish.X86_64.destination (finishChild s.rip u) = destination s := by
    change u.regs.rdi + BitVec.ofNat 64 MsgFinish.messageOffset = _
    rw [ready.scratchReg]
    rfl
  refine ⟨src, dst, ?_⟩
  change u.regs.rdx - MsgFinish.X86_64.source (finishChild s.rip u) = _
  rw [ready.last, src, BitVec.add_comm, BitVec.add_sub_cancel]

theorem child_input_loan {auth : Authority} {s u : Cpu} (entry : Entry auth s) (ready : FinishReady s u) :
    MsgFinish.X86_64.input (finishChild s.rip u) = ⟨source s, (payloadBytes s).length⟩ := by
  have ⟨src, _, len⟩ := child_layout ready
  unfold MsgFinish.X86_64.input
  have limit := payload_bound entry
  rw [src, len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem child_payload {auth : Authority} {s u : Cpu} (entry : Entry auth s) (ready : FinishReady s u) :
    MsgFinish.X86_64.payload (finishChild s.rip u) = payloadBytes s := by
  let child := finishChild s.rip u
  have limit := payload_bound entry
  have ⟨src, _, len⟩ := child_layout ready
  have mem : child.mem = u.mem.writeSize .q (spillAddress s 8) (sitePC s.rip 45) := child_memory ready.sp
  have bytes : SameTemp s child.mem (StoreBE.X86_64.writeBytes (spills s 6) (source s) (payloadBytes s)) := by
    rw [mem]
    exact (temp_call_eq entry u.mem (sitePC s.rip 45)).trans ready.payload
  unfold MsgFinish.X86_64.payload
  rw [src, len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have result := bytes.read_prefix entry 0 (payloadBytes s).length (by omega)
  simp only [BitVec.add_zero] at result
  rw [result, writeBytes_eq]
  exact MsgFinish.X86_64.read_encoded (spills s 6) (source s) (payloadBytes s) (by omega)

theorem finish_header_base (base : Address) :
    MsgFinish.X86_64.headerTarget (finishTarget base) = base - 10192#64 := by
  unfold MsgFinish.X86_64.headerTarget finishTarget
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem finish_copy_base (base : Address) :
    MsgFinish.X86_64.copyTarget (finishTarget base) = base - 10400#64 := by
  unfold MsgFinish.X86_64.copyTarget finishTarget
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem finish_header_nat {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    (MsgFinish.X86_64.headerTarget (finishTarget s.rip)).toNat = s.rip.toNat - 10192 := by
  rw [finish_header_base]
  exact bitDelta entry 10192 (by decide)

theorem finish_copy_nat {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    (MsgFinish.X86_64.copyTarget (finishTarget s.rip)).toNat = s.rip.toNat - 10400 := by
  rw [finish_copy_base]
  exact bitDelta entry 10400 (by decide)

theorem finish_header_valid {auth : Authority} {s : Cpu} (entry : Entry auth s) : (headerCode s).Valid := by
  change (MsgFinish.X86_64.headerTarget (finishTarget s.rip)).toNat + 70 ≤ 2^64
  rw [finish_header_nat entry]
  have := s.rip.isLt
  omega

theorem finish_copy_valid {auth : Authority} {s : Cpu} (entry : Entry auth s) : (copyCode s).Valid := by
  change (MsgFinish.X86_64.copyTarget (finishTarget s.rip)).toNat + 9 ≤ 2^64
  rw [finish_copy_nat entry]
  have := s.rip.isLt
  omega

theorem Frame.header {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s) (frame : Frame s m) :
    RLPHeader.X86_64.ImageLoaded (MsgFinish.X86_64.headerTarget (finishTarget s.rip)) m := by
  unfold RLPHeader.X86_64.ImageLoaded
  refine Eq.trans ?_ entry.headerImage
  unfold RLPHeader.X86_64.memoryImage
  apply List.map_congr_left
  intro i listed
  exact congrArg UInt8.ofBitVec (image_point entry frame (r := headerCode s) (by simp [code])
    (finish_header_valid entry) (List.mem_range.mp listed))

theorem Frame.copy {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s) (frame : Frame s m) :
    Copy.X86_64.ImageLoaded (MsgFinish.X86_64.copyTarget (finishTarget s.rip)) m := by
  unfold Copy.X86_64.ImageLoaded
  refine Eq.trans ?_ entry.copyImage
  unfold Copy.X86_64.memoryImage
  apply List.map_congr_left
  intro i listed
  exact congrArg UInt8.ofBitVec (image_point entry frame (r := copyCode s) (by simp [code])
    (finish_copy_valid entry) (List.mem_range.mp listed))

theorem child_code {s : Cpu} (u : Cpu) :
    MsgFinish.X86_64.code (finishChild s.rip u) = [finishCode s, headerCode s, copyCode s] := rfl

theorem child_code_sub {s u : Cpu} {loan : Region}
    (listed : loan ∈ MsgFinish.X86_64.code (finishChild s.rip u)) : loan ∈ code s := by
  rw [child_code u] at listed
  simp only [code, List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
  rcases listed with h | h | h <;> simp [h]

theorem child_output_sub {auth : Authority} {s u : Cpu} (entry : Entry auth s) (ready : FinishReady s u)
    {p : Address} (inside : (MsgFinish.X86_64.output (finishChild s.rip u)).Contains p) :
    (output s).Contains p := by
  let child := finishChild s.rip u
  have ⟨_, dst, len⟩ := child_layout ready
  have bounded := payload_bound entry
  have lenNat : (MsgFinish.X86_64.length child).toNat = (payloadBytes s).length := by
    rw [len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have cap := (payload_fits _ bounded).2
  change 1 + (MsgFinish.header (BitVec.ofNat 64 (payloadBytes s).length)).length + (payloadBytes s).length ≤ 1280 at cap
  change (MsgFinish.X86_64.destination child).toNat ≤ p.toNat ∧
    p.toNat < (MsgFinish.X86_64.destination child).toNat + (24 + 1 +
      (MsgFinish.header (MsgFinish.X86_64.length child)).length + (MsgFinish.X86_64.length child).toNat) at inside
  rw [dst, lenNat, len] at inside
  change (destination s).toNat ≤ p.toNat ∧ p.toNat < (destination s).toNat + 1304
  omega

theorem child_input_sub {auth : Authority} {s u : Cpu} (entry : Entry auth s) (ready : FinishReady s u)
    {p : Address} (inside : (MsgFinish.X86_64.input (finishChild s.rip u)).Contains p) :
    (temporary s).Contains p := by
  rw [child_input_loan entry ready] at inside
  have range := payload_bound entry
  have left : (source s).toNat ≤ p.toNat := inside.1
  have right : p.toNat < (source s).toNat + (payloadBytes s).length := inside.2
  exact ⟨left, show p.toNat < (source s).toNat + 37 by omega⟩

theorem finish_entry {auth : Authority} {s u : Cpu} (entry : Entry auth s) (ready : FinishReady s u) :
    MsgFinish.X86_64.Entry auth (finishChild s.rip u) := by
  let child := finishChild s.rip u
  have childSP : child.regs.rsp = spillAddress s 8 := child_stack ready.sp
  have childLink : MsgFinish.X86_64.continuation child = sitePC s.rip 45 := child_link ready.sp
  have nestedEq := child_stack_region ready
  have returnEq := child_return_slot ready
  have inputEq := child_input_loan entry ready
  have bound := payload_bound entry
  have inputLen : (MsgFinish.X86_64.length child).toNat = (payloadBytes s).length := by
    rw [(child_layout ready).2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have inputFrame := child_frame (target := finishTarget s.rip) (resume := sitePC s.rip 45) entry ready.cursor.frame ready.sp
  have enough := entry.calleesBelow
  refine {
    running := ready.cursor.live
    callerImage := inputFrame.outside.finish entry
    headerImage := inputFrame.outside.header entry
    copyImage := inputFrame.outside.copy entry
    callerCodeValid := finish_valid entry
    calleeBelow := ?_
    stackLower := ?_
    stackAligned := childSP.symm ▸ child_stack_aligned entry
    directionClear := ?_
    returnSlotValid := returnEq.symm ▸ child_stack_valid entry
    inputBound := ?_
    lengthFits := inputLen.symm ▸ payload_fits _ bound
    codeExecutable := fun r found p inside => entry.codeExecutable r (child_code_sub found) p inside
    inputReadable := fun p found => entry.temporaryReadable p (child_input_sub entry ready found)
    stackReadable := ?_
    stackWritable := ?_
    returnReadable := ?_
    outputWritable := fun p found => entry.writable (output s) (by simp [writeRegions]) p (child_output_sub entry ready found)
    stackSeparate := ?_
    outputSeparate := ?_
    returnCanonical := childLink.symm ▸ site_canonical entry 45
    callerCanonical := ?_
    headerCanonical := ?_
    copyCanonical := ?_
    returnStackCanonical := ?_
    nestedStackCanonical := ?_
    returnExecutable := childLink.symm ▸ entry.codeExecutable (callerCode s) (by simp [code]) _ (site_inside entry 45)
    returnSeparate := ?_ }
  · change 9136 ≤ (finishTarget s.rip).toNat
    rw [finish_nat entry]
    omega
  · change 64 ≤ child.regs.rsp.toNat
    rw [childSP, slot_nat entry (by decide : 8 ≤ 8)]
    have := entry.stackLower
    omega
  · exact (congrArg (fun c : Cpu => c.flags.df) ready.cursor.stable).trans entry.directionClear
  · change u.regs.rdi.toNat + MsgFinish.payloadOffset + (MsgFinish.X86_64.length child).toNat < 2^64
    rw [ready.scratchReg, inputLen]
    have outer := entry.scratchValid
    omega
  · rw [nestedEq]
    exact fun p found => entry.stackReadable p (.inr found)
  · rw [nestedEq]
    exact entry.writable (nested s) (by simp [writeRegions])
  · rw [returnEq]
    exact fun p found => entry.stackReadable p (.inl (MsgFinish.X86_64.nested_inside found))
  · intro r located p here there
    rw [nestedEq] at there
    rcases List.mem_append.mp located with text | nonText
    · exact entry.stableLoans r (List.mem_append_left _ (child_code_sub text)) (nested s)
        (by simp [writeRegions]) p here there
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at nonText
      rcases nonText with rfl | rfl | rfl
      · exact entry.temporarySeparate (nested s) (by simp) p there (child_input_sub entry ready here)
      · exact entry.outputSeparate (nested s) (by simp) p there (child_output_sub entry ready here)
      · rw [returnEq] at here
        exact entry.stackSeparate p (MsgFinish.X86_64.nested_inside here) there
  · intro r located p rHere out
    rcases List.mem_append.mp located with text | noText
    · exact entry.stableLoans r (List.mem_append_left _ (child_code_sub text)) (output s)
        (by simp [writeRegions]) p rHere (child_output_sub entry ready out)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at noText
      subst r
      rw [returnEq] at rHere
      exact entry.outputSeparate (stack s) (by simp) p (MsgFinish.X86_64.nested_inside rHere)
        (child_output_sub entry ready out)
  · intro i hi
    exact base_canonical entry (r := finishCode s) (by simp [code]) (finish_valid entry) i hi
  · intro i hi
    exact base_canonical entry (r := headerCode s) (by simp [code]) (finish_header_valid entry) i hi
  · intro i hi
    exact base_canonical entry (r := copyCode s) (by simp [code]) (finish_copy_valid entry) i hi
  · change canonical (child.regs.rsp + 8#64) = true
    rw [childSP, child_rsp_back]
    exact entry.stackCanonical 56 (by decide)
  · change canonical (child.regs.rsp - 56#64) = true
    rw [childSP]
    unfold spillAddress
    change canonical (s.regs.rsp - 64#64 - 56#64) = true
    have exactSP : s.regs.rsp - 64#64 - 56#64 = s.regs.rsp - BitVec.ofNat 64 120 := by
      have sum : -64#64 + -56#64 = -(BitVec.ofNat 64 120) := by decide
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, sum]
    rw [exactSP]
    exact entry.stackCanonical 120 (by decide)
  · rw [childLink, child_code u]
    intro r placed hit
    have lower : s.rip.toNat ≤ (sitePC s.rip 45).toNat := (site_inside entry 45).1
    have upper := hit.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at placed
    rcases placed with rfl | rfl | rfl
    · change (sitePC s.rip 45).toNat < (finishTarget s.rip).toNat + 135 at upper
      rw [finish_nat entry] at upper
      omega
    · change (sitePC s.rip 45).toNat < (MsgFinish.X86_64.headerTarget (finishTarget s.rip)).toNat + 70 at upper
      rw [finish_header_nat entry] at upper
      omega
    · change (sitePC s.rip 45).toNat < (MsgFinish.X86_64.copyTarget (finishTarget s.rip)).toNat + 9 at upper
      rw [finish_copy_nat entry] at upper
      omega


theorem finish_dispatch {auth : Authority} {s u : Cpu} (entry : Entry auth s)
    (inChild : MsgFinish.X86_64.inCode (finishChild s.rip u) p) :
    ¬(p - s.rip).toNat < Image.x86_64.length ∧
    ¬(p - storeTarget s.rip).toNat < StoreBE.X86_64.imageBytes.length ∧
    ¬(p - uintTarget s.rip).toNat < RLPUInt.X86_64.byteImage.length := by
  obtain ⟨r, loc, inside⟩ := inChild
  rw [child_code u] at loc
  have enough := entry.calleesBelow
  have outside : p.toNat < s.rip.toNat ∧
      ¬(storeCode s).Contains p ∧ ¬(uintCode s).Contains p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at loc
    have lo := inside.1
    have hi := inside.2
    rcases loc with rfl | rfl | rfl
    · change (finishTarget s.rip).toNat ≤ p.toNat at lo
      change p.toNat < (finishTarget s.rip).toNat + 135 at hi
      rw [finish_nat entry] at lo hi
      refine ⟨by omega, ?_, ?_⟩
      · intro hit
        have upper : p.toNat < (storeTarget s.rip).toNat + 31 := hit.2
        rw [store_nat entry] at upper
        omega
      · intro hit
        have upper : p.toNat < (uintTarget s.rip).toNat + 86 := hit.2
        rw [uint_nat entry] at upper
        omega
    · change (MsgFinish.X86_64.headerTarget (finishTarget s.rip)).toNat ≤ p.toNat at lo
      change p.toNat < (MsgFinish.X86_64.headerTarget (finishTarget s.rip)).toNat + 70 at hi
      rw [finish_header_nat entry] at lo hi
      refine ⟨by omega, ?_, ?_⟩
      · intro hit
        have upper : p.toNat < (storeTarget s.rip).toNat + 31 := hit.2
        rw [store_nat entry] at upper
        omega
      · intro hit
        have lower : (uintTarget s.rip).toNat ≤ p.toNat := hit.1
        rw [uint_nat entry] at lower
        omega
    · change (MsgFinish.X86_64.copyTarget (finishTarget s.rip)).toNat ≤ p.toNat at lo
      change p.toNat < (MsgFinish.X86_64.copyTarget (finishTarget s.rip)).toNat + 9 at hi
      rw [finish_copy_nat entry] at lo hi
      refine ⟨by omega, ?_, ?_⟩
      · intro hit
        have lower : (storeTarget s.rip).toNat ≤ p.toNat := hit.1
        rw [store_nat entry] at lower
        omega
      · intro hit
        have lower : (uintTarget s.rip).toNat ≤ p.toNat := hit.1
        rw [uint_nat entry] at lower
        omega
  have main : ¬(callerCode s).Contains p := fun hit => (Nat.not_le_of_lt outside.1) hit.1
  exact ⟨offset_outside entry.callerCodeValid main, offset_outside (store_valid entry) outside.2.1,
    offset_outside (uint_valid entry) outside.2.2⟩

private theorem finish_observe_pc (s : Cpu) (i : Instr) : (MsgFinish.X86_64.observe s i).pc = s.rip := by
  rcases i with ⟨code, len⟩
  cases code <;> try rfl
  case push width _ => cases width <;> rfl
  case pop width _ => cases width <;> rfl
  case call target => cases target <;> rfl
  case mov width dest src =>
    cases dest <;> try rfl
    case reg register high =>
      cases high <;> cases src <;> rfl
  case repstrop prefixFlag kind width =>
    cases prefixFlag <;> cases kind <;> cases width <;> try rfl
    by_cases empty : s.regs.rcx = 0#64
    · simp [MsgFinish.X86_64.observe, empty]
    · simp [MsgFinish.X86_64.observe, empty]

theorem inline_finish {auth : Authority} {s u a b : Cpu} {trace : List Access} (entry : Entry auth s)
    (run : MsgFinish.X86_64.Replay (finishTarget s.rip) (sitePC s.rip 45) a trace b)
    (grants : ∀ ev ∈ trace, MsgFinish.X86_64.Granted auth (finishChild s.rip u) ev) :
    Replay s.rip (continuation s) a trace b := by
  induction run with
  | done => exact .done _
  | @next start final opcode tail live _ fetched _ ih =>
    have inside : MsgFinish.X86_64.inCode (finishChild s.rip u) start.rip := by
      have permit := grants _ List.mem_cons_self
      have hit := (permit.2.1 0 permit.1).1
      rwa [finish_observe_pc, BitVec.add_zero] at hit
    have ⟨reg, loc, point⟩ := inside
    have ⟨caller, store, uint⟩ := finish_dispatch entry inside
    have native : fetch s.rip start = some opcode := by
      unfold fetch
      rwa [if_neg caller, if_neg store, if_neg uint]
    have observeEq : observeAt s.rip start opcode = MsgFinish.X86_64.observe start opcode := if_neg caller
    rw [← observeEq]
    exact .next live (fun eq => entry.returnOutside reg (child_code_sub loc) (eq ▸ point)) native
      (ih (fun e seen => grants e (List.mem_cons_of_mem _ seen)))

def payloadLength (s : Cpu) : Nat :=
  if requestType s = 1#8 then 9 + (uintBytes (sequence s)).length
  else 10 + (distanceBody (distances s)).length

theorem payload_length (s : Cpu) : (payloadBytes s).length = payloadLength s := by
  unfold payloadBytes payload payloadLength
  have idLength : ((EthLib.Base.ByteOrder.toBE 8 (requestIdValue s).toNat).toList.map UInt8.toBitVec).length = 8 := by simp
  by_cases h : requestType s = 1#8
  · rw [if_pos (show requestType s = (1 : BitVec 8) from h), if_pos h]
    simp only [List.length_append, List.length_cons, idLength, uintBytes]
  · rw [if_neg (show requestType s ≠ (1 : BitVec 8) from h), if_neg h]
    simp only [List.length_append, List.length_cons, idLength]
    omega

def finishTraceState (s : Cpu) : Cpu :=
  { rip := finishTarget s.rip
    regs := {
      rsp := spillAddress s 8
      rdi := scratch s
      rdx := source s + BitVec.ofNat 64 (payloadLength s) } }

def headerTraceState (s : Cpu) : Cpu :=
  let child := finishTraceState s
  { rip := MsgFinish.X86_64.headerTarget child.rip
    regs := {
      rsp := spillAddress child 8
      rdi := MsgFinish.X86_64.headerAddress child
      rsi := MsgFinish.X86_64.length child
      rdx := 192#64 } }

def finishCanonical (s : Cpu) : List Access :=
  MsgFinish.X86_64.fullTrace (finishTraceState s) (RLPHeader.X86_64.callTrace (headerTraceState s))

theorem finish_trace {auth : Authority} {s u t : Cpu} {trace : List Access}
    (head : MsgFinish.X86_64.CheckedHeader) (copy : MsgFinish.X86_64.CheckedCopy)
    (entry : Entry auth s) (ready : FinishReady s u) (done : MsgFinish.X86_64.Completed (finishChild s.rip u) t trace) :
    trace = finishCanonical s := by
  let child := finishChild s.rip u
  have verified := MsgFinish.X86_64.execution_of_completed head copy (finish_entry entry ready) done
  obtain ⟨a, b, events, readyHead, headEntry, headDone, exactTrace⟩ := verified.headerRun
  let header := MsgFinish.X86_64.headerInput child a
  have canonical := header_canonical head headEntry headDone
  have stack : child.regs.rsp = (finishTraceState s).regs.rsp := child_stack ready.sp
  have scratchEq : MsgFinish.X86_64.scratch child = MsgFinish.X86_64.scratch (finishTraceState s) := ready.scratchReg
  have len : MsgFinish.X86_64.length child = MsgFinish.X86_64.length (finishTraceState s) := by
    rw [(child_layout ready).2.2, payload_length]
    symm
    change source s + BitVec.ofNat 64 (payloadLength s) - source s = _
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have dest : MsgFinish.X86_64.destination child = MsgFinish.X86_64.destination (finishTraceState s) :=
    congrArg (· + BitVec.ofNat 64 MsgFinish.messageOffset) scratchEq
  have src : MsgFinish.X86_64.source child = MsgFinish.X86_64.source (finishTraceState s) :=
    congrArg (· + BitVec.ofNat 64 MsgFinish.payloadOffset) scratchEq
  have pc : child.rip = (finishTraceState s).rip := rfl
  have headerSP : header.regs.rsp = (headerTraceState s).regs.rsp := by
    have sp : header.regs.rsp = spillAddress child 8 := child_stack readyHead.sp
    rw [sp]
    unfold headerTraceState spillAddress
    rw [stack]
  have headerPtr : header.regs.rdi = (headerTraceState s).regs.rdi := by
    change a.regs.rdi = MsgFinish.X86_64.headerAddress (finishTraceState s)
    rw [readyHead.dst, MsgFinish.X86_64.headerAddress, MsgFinish.X86_64.headerAddress, dest]
  have headerLen : header.regs.rsi = (headerTraceState s).regs.rsi :=
    readyHead.len.trans len
  have headerType : header.regs.rdx = (headerTraceState s).regs.rdx := readyHead.tag
  have headerPC : header.rip = (headerTraceState s).rip := rfl
  have headerTrace : RLPHeader.X86_64.callTrace header = RLPHeader.X86_64.callTrace (headerTraceState s) := by
    unfold RLPHeader.X86_64.callTrace
    rw [headerPC, headerSP, headerPtr, headerLen, headerType]
  have eventsEq : events = RLPHeader.X86_64.callTrace (headerTraceState s) := canonical.trans headerTrace
  rw [exactTrace, eventsEq]
  change MsgFinish.X86_64.fullTrace child (RLPHeader.X86_64.callTrace (headerTraceState s)) = finishCanonical s
  simp only [finishCanonical, MsgFinish.X86_64.fullTrace, MsgFinish.X86_64.prepareTrace,
    MsgFinish.X86_64.prologueTrace, MsgFinish.X86_64.prologueEvent, MsgFinish.X86_64.callEvent,
    MsgFinish.X86_64.copyTrace, MsgFinish.X86_64.payloadStart, MsgFinish.X86_64.countTrace,
    MsgFinish.X86_64.restoreTrace, MsgFinish.X86_64.headerAddress, MsgFinish.X86_64.typeAddress,
    spillAddress, pc, stack, scratchEq, len, dest, src]

theorem finish_grants {auth : Authority} {s u : Cpu} {trace : List Access} (entry : Entry auth s)
    (ready : FinishReady s u) (loans : ∀ ev ∈ trace, MsgFinish.X86_64.Granted auth (finishChild s.rip u) ev) :
    TraceGranted auth s (callEvent s 44 :: trace) := by
  apply grants_cons (grant_call entry 44 rfl)
  intro e seen
  have grant := loans e seen
  refine ⟨grant.1, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨⟨r, inChild, point⟩, permit⟩ := grant.2.1 i hi
    exact ⟨⟨r, child_code_sub inChild, point⟩, permit⟩
  · intro a n read i hi
    obtain ⟨input | stack | linkSlot, permit⟩ := grant.2.2.1 a n read i hi
    · exact ⟨.inr (.inr (.inr (child_input_sub entry ready input))), permit⟩
    · rw [child_stack_region ready] at stack
      exact ⟨.inr (.inr (.inl stack)), permit⟩
    · rw [child_return_slot ready] at linkSlot
      exact ⟨.inr (.inl (MsgFinish.X86_64.nested_inside linkSlot)), permit⟩
  · intro a n wrote i hi
    obtain ⟨out | stk, permit⟩ := grant.2.2.2 a n wrote i hi
    · exact ⟨⟨output s, by simp [writeRegions], child_output_sub entry ready out⟩, permit⟩
    · rw [child_stack_region ready] at stk
      exact ⟨⟨nested s, by simp [writeRegions], stk⟩, permit⟩

theorem call_finish {auth : Authority} {s u : Cpu} (callee : CheckedFinish)
    (head : MsgFinish.X86_64.CheckedHeader) (copy : MsgFinish.X86_64.CheckedCopy) (entry : Entry auth s)
    (ready : FinishReady s u) :
    ∃ (t : Cpu) (trace : List Access), Replay s.rip (continuation s) u (callEvent s 44 :: trace) t ∧
      Cursor s 45 t ∧ t.regs.rsp = spillAddress s 7 ∧
      Copy.X86_64.readBytes t.mem (destination s) (MsgFinish.X86_64.output (finishChild s.rip u)).size =
        MsgFinish.reference (messageType (requestType s)) (payloadBytes s) ∧ trace.length ≤ 1400 ∧
      trace = finishCanonical s ∧ TraceGranted auth s (callEvent s 44 :: trace) := by
  let child := finishChild s.rip u
  have accepted := finish_entry entry ready
  obtain ⟨t, trace, done, bound, _⟩ := callee.termination auth child accepted
  have safe := callee.memorySafety auth child t trace accepted done
  have abi := callee.abi auth child t trace accepted done
  have cert := callee.reference auth child t trace accepted done
  have direct := direct_call (j := 45) entry ready.cursor ready.sp (finishTarget s.rip) (-1426#64)
    rfl (finish_call_target s.rip) (site_add _ 44 45 5#64 rfl) (by
      have covered := base_canonical entry (r := finishCode s) (by simp [code]) (finish_valid entry) 0
        (show 0 < 135 by decide)
      simpa only [BitVec.add_zero] using covered)
  have link : MsgFinish.X86_64.continuation child = sitePC s.rip 45 := child_link ready.sp
  have retired := done.1
  rw [link] at retired
  have tail := inline_finish entry retired safe.1
  have childSP : child.regs.rsp = spillAddress s 8 := child_stack ready.sp
  have retSP : t.regs.rsp = spillAddress s 7 := by
    have stack : t.regs.rsp = child.regs.rsp + 8#64 := abi.1
    rw [stack, childSP, child_rsp_back]
  have childEntryFrame := child_frame (target := finishTarget s.rip) (resume := sitePC s.rip 45) entry ready.cursor.frame ready.sp
  have nestedEq := child_stack_region ready
  have frame : StackFrame s t.mem := by
    refine ⟨fun p outside => ?_, ?_⟩
    · have notOut : ¬(MsgFinish.X86_64.output child).Contains p := fun h =>
        outside ⟨output s, by simp [writeRegions], child_output_sub entry ready h⟩
      have notStack : ¬(MsgFinish.X86_64.stack child).Contains p := fun h =>
        outside ⟨nested s, by simp [writeRegions], nestedEq ▸ h⟩
      exact (safe.2 p notOut notStack).trans (childEntryFrame.outside p outside)
    · intro i hi
      rw [← childEntryFrame.saved i hi]
      apply Discv5.Bucket.X86_64.read_word_unchanged
      intro k hk
      have here := slot_inside entry (show 0 < i + 1 by omega) (show i + 1 ≤ 8 by omega) hk
      apply safe.2
      · exact fun h => entry.outputSeparate (stack s) (by simp) _ here (child_output_sub entry ready h)
      · exact fun h => entry.stackSeparate _ here (nestedEq ▸ h)
  have unchanged : ambient t = ambient u := abi.2.1
  refine ⟨t, trace, direct.append tail, ⟨done.2.1.trans link, done.2.2, frame, unchanged.trans ready.cursor.stable⟩,
    retSP, ?_, bound, finish_trace head copy entry ready done, finish_grants entry ready safe.1⟩
  have kind : MsgFinish.X86_64.kind child = messageType (requestType s) := ready.tag
  change Copy.X86_64.readBytes t.mem (MsgFinish.X86_64.destination child) (MsgFinish.X86_64.output child).size =
     MsgFinish.X86_64.encoded child at cert
  unfold MsgFinish.X86_64.encoded at cert
  rwa [(child_layout ready).2.1, kind, child_payload entry ready] at cert


end Discv5.RequestMessage.X86_64
