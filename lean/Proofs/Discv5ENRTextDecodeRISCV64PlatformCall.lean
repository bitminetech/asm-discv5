import Proofs.Discv5ENRTextDecodeRISCV64EnvelopeTrace
import Proofs.Discv5ENRTextDecodeRISCV64StackTrace
import Proofs.Discv5ENRTextDecodeRISCV64Observations
import Proofs.Discv5ENRTextDecodeRISCV64PhaseRegisters
import Proofs.Discv5ENRTextDecodeRISCV64ReadyPlatform
import Proofs.Discv5ENRTextDecodeRISCV64ReturnPlatform

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stack stackPointer savedGpr)
open Discv5.ENRTextDecode.EthLibBridge (replayReference strict_reference_agrees zeroUnused)

structure PlatformEntry (p : Placement) (s : Machine) (base input output link : Address) : Prop where
  platform : OutputPlatform p s base input output
  pc : s.regs.get? .PC = some base
  sp : s.regs.get? .x2 = some (stackPointer s)
  inputReg : s.regs.get? .x10 = some input
  outputReg : s.regs.get? .x11 = some output
  linkReg : s.regs.get? .x1 = some link
  linkAligned : Sail.BitVec.access link 0 = 0#1
  caller : ¬ (textRegion base).Contains link
  saved : ∀ i < 13, (savedGpr s i).isSome
  stackMapping : StackMapping p s
  stackDisjoint : ∀ a, StackByte p s a → ¬ OutputByte p s output a

private theorem inside_output {p : Placement} {s : Machine} {base input output : Address}
    (platform : OutputPlatform p s base input output) {result : Result}
    (fit : ∀ bytes, result = .decoded bytes → 24 + bytes.length ≤ (capacityWord p s output).toNat)
    (a : Address) (changed : ResultByte p output a result) : OutputByte p s output a := by
  cases result with
  | invalidText | smallBuffer => exact False.elim changed
  | decoded bytes =>
    have room := fit bytes rfl
    have header : 24 ≤ (capacityWord p s output).toNat := by omega
    rcases changed with ⟨i,hi,loc⟩ | ⟨i,hi,loc⟩ | ⟨i,hi,loc⟩
    · exact ⟨8 + i,by omega,by omega,loc.trans (platform.descriptorContiguous 8 (.inl rfl) header i hi).symm⟩
    · exact ⟨16 + i,by omega,by omega,loc.trans (platform.descriptorContiguous 16 (.inr rfl) header i hi).symm⟩
    · refine ⟨24 + i,by omega,by omega,loc.trans ?_⟩
      rw [BitVec.add_assoc,BitVec.ofNat_add]

private theorem finish_platform {p : Placement} {s t : Machine} {base input output link : Address}
    (entry : PlatformEntry p s base input output link) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+326#64)) (sp : t.regs.get? .x2 = some (stack s).base)
    {result : Result} (fit : ∀ bytes, result = .decoded bytes → 24 + bytes.length ≤ (capacityWord p s output).toNat)
    (status : t.regs.get? .x10 = some result.status)
    (mem : t.mem = callerMemory p (spilled p s base 13).mem output result) :
    let final := returned s t base link
    RunsFor base 15 t final ∧ final.regs.get? .PC = some link ∧
      final.regs.get? .x2 = some (stackPointer s) ∧ final.regs.get? .x10 = some result.status ∧
      final.mem = callerMemory p (spilled p s base 13).mem output result ∧
      SavedPreserved s final ∧ RamFrame p s final output ∧
      ObservedSteps base t (epilogueTrace (PublicInputs.ofCall p s base input output link)) final := by
  have intact := disjoint_output_preserves_spill (base:=base) mem
    (fun a stackWrite outputWrite => entry.stackDisjoint a stackWrite (inside_output entry.platform fit a outputWrite))
  have granted := return_from_platform entry.platform.toLinuxPlatform frame entry.stackMapping intact
    pc sp entry.linkReg entry.linkAligned entry.saved
  have ret := call_epilogue granted
  exact ⟨ret.1,ret.2.1,ret.2.2.1,ret.2.2.2.1.trans status,ret.2.2.2.2.trans mem,
    fun i isSaved => returned_saved i isSaved (entry.saved i isSaved),returned_frame frame,
    epilogue_observed (pub:=PublicInputs.ofCall p s base input output link) granted rfl⟩

private theorem capacity_number (p : Placement) (s : Machine) (input : Address)
    (lengthBound : (countWord p s input).toNat < 2^62)
    {digits : List (BitVec 6)} (body : (originalBody p s input).mapM alphabet = some digits) :
    (decodedCount (originalBodyLength p s input)).toNat = (groups digits).length := by
  have count : (originalBodyLength p s input).toNat = (originalBody p s input).length := by
    rw [originalBodyLength,BitVec.toNat_ofNat,body_length_numeric,Nat.mod_eq_of_lt (by omega)]
  rw [decoded_count_value _ (by rw [count,body_length_numeric]; omega),count,groups_length,map_alphabet_length body]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem platform_replay {p : Placement} {s : Machine} {base input output link : Address}
    (entry : PlatformEntry p s base input output link) :
    let bytes := textBytes p s input
    let result := ethLibReference bytes (capacityWord p s output).toNat
    ∃ steps ≤ 44 * bytes.length + 100, ∃ final, RunsFor base steps s final ∧
      final.regs.get? .PC = some link ∧ final.regs.get? .x2 = some (stackPointer s) ∧
      final.regs.get? .x10 = some result.status ∧
      final.mem = callerMemory p (spilled p s base 13).mem output result ∧
      SavedPreserved s final ∧ RamFrame p s final output ∧
      ObservedSteps base s (publicTrace (PublicInputs.ofCall p s base input output link)) final := by
  intro bytes result
  classical
  let linux := entry.platform.toLinuxPlatform
  let spill := spilled p s base 13
  let capacity := capacityWord p s output
  let pub := PublicInputs.ofCall p s base input output link
  have startGrant := prologue_from_platform linux entry.pc entry.sp entry.saved
  have start := prologue startGrant
  have spillFrame : RamFrame p s spill output := spill_frame p s base output 13 (by decide)
  have spillSP : spill.regs.get? .x2 = some (stack s).base :=
    Discv5.Bucket.RISCV64.push_sp ⟨p.physical,p.executable,p.readable,p.writable,p.ordinary⟩ s base 13
  have textSame : textBytes p spill input = bytes := by
    have count := (linux.inputWords spillFrame).1
    have offset := (linux.inputWords spillFrame).2
    unfold bytes textBytes
    rw [count,offset]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_ofFn]
    by_cases h : i < (countWord p s input).toNat
    · rw [dif_pos h,dif_pos h]
      have ready := input_byte_span linux.extents i h 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at ready
      have same := linux.virtualInput spillFrame ready
      exact congrArg some same
    · rw [dif_neg h,dif_neg h]
  have snapshot : TextSnapshot p spill base input output bytes := textSame ▸ input_snapshot p spill base input output
  have frontGrant := front_from_platform linux entry.inputReg entry.outputReg
  obtain ⟨n,nBound,front,frontRun,frontMem,frontStatus,candidate,frontPC,events,frontObserved,traceCase⟩ := input_front frontGrant
  have frontFrame := front_candidate_frame spillFrame candidate
  have ⟨frontSp,frontOut⟩ := front_candidate_abi candidate
  have frontPrivate : GPR.x2.get front = some (stack s).base := frontSp.trans spillSP
  have dataEq : inputAddress p spill base input output = pub.data := by
    unfold inputAddress pub PublicInputs.ofCall
    rw [entered_offset (p:=p) (s:=spill) (base:=base) (input:=input) (output:=output),
      (linux.inputWords spillFrame).2]
  have traceEq := envelope_trace_agrees (pub:=pub) snapshot dataEq traceCase
  rw [traceEq] at frontObserved
  have tracePrefix := (prologue_observed (pub:=pub) startGrant rfl).append frontObserved
  have entered := start.trans frontRun
  by_cases invalid : ¬ inputValid p spill base input output
  · rw [if_neg invalid] at frontPC
    have expected : result = .invalidText := by unfold result; rw [strict_reference_agrees]; unfold replayReference; rw [payload_invalid snapshot invalid]
    obtain ⟨ret,retPC,retSp,retStatus,retMem,saved,finalFrame,retObserved⟩ :=
      finish_platform entry frontFrame frontPC frontPrivate (result:=.invalidText)
        (by intro _ e; cases e) frontStatus frontMem
    have bodyTrace := public_body_reject_envelope pub (fun good => invalid
      ((envelope_valid_agrees (pub:=pub) snapshot).mp good))
    have walked := tracePrefix.append retObserved
    rw [expected]
    exact ⟨14+n+15,by omega,_,entered.trans ret,retPC,retSp,retStatus,retMem,saved,finalFrame,by
      change ObservedSteps base s (publicTrace pub) _
      simpa only [publicTrace,bodyTrace,List.append_nil] using walked⟩
  have valid : inputValid p spill base input output := Classical.not_not.mp invalid
  have publicValid := (envelope_valid_agrees (pub:=pub) snapshot).mpr valid
  rw [if_pos valid] at frontPC
  have eq : front = firstScan p s base input output := frontPC
  let text := originalBodyPtr p s input
  let length := originalBodyLength p s input
  let body := originalBody p s input
  have bodyEq : body = bytes.drop 4 := rfl
  have ready : AtValidation front base 0 length text := eq.symm ▸ scan_initial_state linux valid.1
  have scan := validation_scan_from_platform linux frontFrame ready rfl
    (show 0 + body.length = (countWord p s input).toNat - 4 by rw [Nat.zero_add,body_length_numeric])
    (body_snapshot p s input)
  let stable (t : Machine) := RamFrame p s t output ∧ GPR.x2.get t = some (stack s).base ∧
    GPR.x18.get t = some output ∧ GPR.x19.get t = some length ∧ GPR.x9.get t = some text
  have guard (t : Machine) (idx : Address) (h : stable t) : stable (validationGuard t base idx length) :=
    ⟨validation_guard_frame h.1,
      (validation_guard_keeps _ _ _ _ _).trans h.2.1,(validation_guard_keeps _ _ _ _ _).trans h.2.2.1,
      (validation_guard_keeps _ _ _ _ _).trans h.2.2.2.1,(validation_guard_keeps _ _ _ _ _).trans h.2.2.2.2⟩
  have iterate (t : Machine) (idx : Address) (h : stable t) : stable (afterValidationByte p t base idx length text) := by
    have kept (r : GPR) (a : r ≠ .x6) (b : r ≠ .x7) (c : r ≠ .x17) (d : r ≠ .x28) (e : r ≠ .x29) :=
      validation_iteration_keeps p t base idx length text r a b c d e
    exact ⟨validation_iteration_frame h.1,
      (kept .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.2.1,
      (kept .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.2.2.1,
      (kept .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.2.2.2.1,
      (kept .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.2.2.2.2⟩
  obtain ⟨v,vBound,checked,scanRun,scanMem,scanStatus,scanPC,scanFrame,scanObserved⟩ :=
    validation_scan_preserves (Inv:=stable) scan ⟨frontFrame,frontPrivate,frontOut,ready.lengthReg,ready.textReg⟩ guard iterate
  have untilCount := entered.trans scanRun
  have bodyText : text = pub.data+4#64 := rfl
  change ObservedSteps base front (validationLoopTrace base (text+0#64) body) checked at scanObserved
  rw [BitVec.add_zero,bodyText,bodyEq] at scanObserved
  have traceCount := tracePrefix.append scanObserved
  have down : body.length ≤ bytes.length := by rw [bodyEq,List.length_drop]; omega
  have refBody : payload bytes = body.mapM alphabet := payload_valid snapshot valid
  cases mapped : body.mapM alphabet with
  | none =>
    rw [mapped] at scanPC
    obtain ⟨ret,retPC,retSp,retStatus,retMem,saved,finalFrame,retObserved⟩ :=
      finish_platform entry scanFrame.1 scanPC scanFrame.2.1 (result:=.invalidText)
        (by intro _ eq'; cases eq') (scanStatus.trans frontStatus) (scanMem.trans frontMem)
    have bodyTrace := public_body_reject_alphabet pub publicValid mapped
    have walked := traceCount.append retObserved
    have expected : result = .invalidText := by unfold result; rw [strict_reference_agrees]; unfold replayReference; rw [refBody,mapped]
    rw [expected]
    exact ⟨14+n+v+15,by omega,_,untilCount.trans ret,retPC,retSp,retStatus,retMem,saved,finalFrame,by
      change ObservedSteps base s (publicTrace pub) _
      simpa only [publicTrace,bodyTrace,List.append_assoc] using walked⟩
  | some digits =>
    rw [mapped] at scanPC
    have padStart : PadAt p s checked base output 57 := ⟨scanFrame.1,scanPC⟩
    obtain ⟨padded, pad, padPC⟩ := pad_platform linux padStart scanFrame.2.2.2.1 scanFrame.2.2.2.2
    have publicLen : BitVec.ofNat 64 (pub.bytes.drop 4).length = length := by
      change BitVec.ofNat 64 body.length = length
      rw [body_length_numeric]
      rfl
    have padTraceEq : publicPadTrace pub = padTrace base length (padTailAddress text body.length) (padByte body) := by
      unfold publicPadTrace
      dsimp only
      rw [publicLen]
      rfl
    have tracePad := pad.observed
    rw [← padTraceEq] at tracePad
    have padSteps := pad_trace_length base length (padTailAddress text body.length) (padByte body)
    rw [← padTraceEq] at padSteps
    have untilPad := untilCount.trans tracePad.monitored
    have walkedPad := traceCount.append tracePad
    have fixedLen := (pad.fixed .x19 (by decide)).trans scanFrame.2.2.2.1
    have fixedPtr := (pad.fixed .x9 (by decide)).trans scanFrame.2.2.2.2
    have fixedOut := (pad.fixed .x18 (by decide)).trans scanFrame.2.2.1
    have fixedSp := (pad.fixed .x2 (by decide)).trans scanFrame.2.1
    have allows : publicPadAllows pub = padAllows length (padByte body) := by
      unfold publicPadAllows
      dsimp only
      rw [publicLen]
      rfl
    have canonical : publicPadAllows pub = true ↔ zeroUnused digits := by
      rw [allows]
      exact pad_canonical_of_list mapped (originalBodyLength_nat (input_count_bound linux.extents))
    rw [← allows] at padPC
    by_cases rejected : publicPadAllows pub = false
    · have accepted : ¬ publicPadAllows pub = true := Bool.eq_false_iff.mp rejected
      have atReturn : padded.regs.get? .PC = some (base+326#64) := by simpa only [if_neg accepted] using padPC.pc
      have status := (pad.fixed .x10 (by decide)).trans (scanStatus.trans frontStatus)
      obtain ⟨ret,retPC,retSp,retStatus,retMem,saved,finalFrame,retObserved⟩ :=
        finish_platform entry padPC.frame atReturn fixedSp (result:=.invalidText)
          (by intro _ eq'; cases eq') status (pad.memory.trans (scanMem.trans frontMem))
      have bodyTrace := public_body_reject_pad pub publicValid mapped rejected
      have expected : result = .invalidText := by
        unfold result
        rw [strict_reference_agrees]
        unfold replayReference
        rw [refBody,mapped]
        dsimp only
        rw [if_neg (fun h => accepted (canonical.mpr h))]
      rw [expected]
      exact ⟨14+n+v+(publicPadTrace pub).length+15,by omega,_,untilPad.trans ret,retPC,retSp,retStatus,retMem,saved,finalFrame,by
        change ObservedSteps base s (publicTrace pub) _
        simpa only [publicTrace,bodyTrace,List.append_assoc] using walkedPad.append retObserved⟩
    have accepted : publicPadAllows pub = true := by
      cases h : publicPadAllows pub
      · exact (rejected h).elim
      · rfl
    have padPC' : padded.regs.get? .PC = some (base+432#64) := by simpa only [if_pos accepted] using padPC.pc
    have countGrant := capacity_count_from_platform linux padPC.frame padPC' fixedLen
    have count := capacity_count countGrant
    let counted := afterCapacityStatus padded base length
    have countFrame : RamFrame p s counted output := capacity_count_frame padPC.frame
    have countOut : GPR.x18.get counted = some output :=
      (capacity_count_keeps padded base length .x18 (by decide) (by decide)).trans fixedOut
    have countSp : GPR.x2.get counted = some (stack s).base :=
      (capacity_count_keeps padded base length .x2 (by decide) (by decide)).trans fixedSp
    have countPtr : GPR.x9.get counted = some text :=
      (capacity_count_keeps padded base length .x9 (by decide) (by decide)).trans fixedPtr
    have countLen : GPR.x19.get counted = some length :=
      (capacity_count_keeps padded base length .x19 (by decide) (by decide)).trans fixedLen
    have countPC : counted.regs.get? .PC = some (base+186#64) := read_put _ _ _
    have countMemory : counted.mem = checked.mem := by
      have m0 := linear_memory padded .x5 3 (base+434#64)
      have m1 := linear_memory (afterCapacityLiteral padded base) .x5 (length*3#64) (base+438#64)
      have m2 := linear_memory (afterCapacityBounce padded base length) .x5 (decodedCount length) (base+184#64)
      have m3 := linear_memory (afterCapacityCount padded base length) .x10 1 (base+186#64)
      exact m3.trans (m2.trans (m1.trans (m0.trans pad.memory)))
    have needed : GPR.x5.get counted = some (decodedCount length) :=
      (linear_get_other (afterCapacityCount padded base length) .x10 .x5 1 (base+186#64) (by decide)).trans
        (linear_get_same (afterCapacityBounce padded base length) .x5 (decodedCount length) (base+184#64) (by decide))
    have status : GPR.x10.get counted = some 1 :=
      linear_get_same (afterCapacityCount padded base length) .x10 1 (base+186#64) (by decide)
    have actualSize := capacity_number p s input (input_count_bound linux.extents) mapped
    have capGrant := capacity_from_platform linux countFrame countPC countOut
    obtain ⟨⟨k,kBound,capRun⟩,capMemory,capPC⟩ := capacity_test capGrant needed
    let prepared := capacityFinal counted base capacity (decodedCount length)
    have capFrame : RamFrame p s prepared output := capacity_frame countFrame
    have preparedSp : GPR.x2.get prepared = some (stack s).base :=
      (capacity_keeps counted base capacity (decodedCount length) .x2 (by decide) (by decide)).trans countSp
    have preparedMem : prepared.mem = spill.mem := capMemory.trans (countMemory.trans (scanMem.trans frontMem))
    have untilCap := ((untilPad.trans count).trans capRun)
    have countObserved := capacity_count_observed countGrant
    have capObserved := capacity_test_observed capGrant needed
    have traceCapacity := (walkedPad.append countObserved).append capObserved
    by_cases short : capacity.toNat < 24 + (groups digits).length
    · rw [actualSize,if_pos short] at capPC
      have st := (capacity_keeps_status counted base capacity (decodedCount length)).trans status
      obtain ⟨ret,retPC,retSp,retStatus,retMem,saved,finalFrame,retObserved⟩ :=
        finish_platform entry capFrame capPC preparedSp (result:=.smallBuffer)
          (by intro _ e; cases e) st preparedMem
      have bodyTrace := public_body_reject_capacity pub publicValid mapped accepted short
      have walked := traceCapacity.append retObserved
      have expected : result = .smallBuffer := by
        unfold result
        rw [strict_reference_agrees]
        unfold replayReference
        rw [refBody,mapped]
        dsimp only
        rw [if_pos (canonical.mp accepted)]
        rw [if_neg (show ¬ 24 + (groups digits).length ≤ capacity.toNat by omega)]
      rw [expected]
      exact ⟨14+n+v+(publicPadTrace pub).length+5+k+15,by omega,_,untilCap.trans ret,retPC,retSp,retStatus,retMem,saved,finalFrame,by
        change ObservedSteps base s (publicTrace pub) _
        simpa only [publicTrace,bodyTrace,List.append_assoc] using walked⟩
    · rw [actualSize,if_neg short] at capPC
      have preparedOut : GPR.x18.get prepared = some output :=
        (capacity_keeps counted base capacity (decodedCount length) .x18 (by decide) (by decide)).trans countOut
      have preparedPtr : GPR.x9.get prepared = some text :=
        (capacity_keeps counted base capacity (decodedCount length) .x9 (by decide) (by decide)).trans countPtr
      have preparedLen : GPR.x19.get prepared = some length :=
        (capacity_keeps counted base capacity (decodedCount length) .x19 (by decide) (by decide)).trans countLen
      have launchGrant := decode_start_from_platform linux capFrame capPC preparedOut
      have launch := decode_start launchGrant
      let decoding := decodeStarted prepared base output
      have decodingFrame : RamFrame p s decoding output := decoder_initial_frame capFrame
      have decodingSp : GPR.x2.get decoding = some (stack s).base :=
        (decoder_initial_keeps prepared base output .x2 (by decide) (by decide) (by decide) (by decide)).trans preparedSp
      have decodingOut : GPR.x18.get decoding = some output :=
        (decoder_initial_keeps prepared base output .x18 (by decide) (by decide) (by decide) (by decide)).trans preparedOut
      have decodingMem : decoding.mem = spill.mem := by
        have m0 := linear_memory prepared .x10 5 (base+204#64)
        have m1 := linear_memory (defaultDecodeStatus prepared base) .x20 (output+24#64) (base+208#64)
        have m2 := linear_memory (initialOutput prepared base output) .x21 0 (base+210#64)
        have m3 := linear_memory (initialAccumulator prepared base output) .x22 0 (base+212#64)
        exact m3.trans (m2.trans (m1.trans (m0.trans preparedMem)))
      have startState := decoder_initial_state (base:=base) (output:=output) preparedLen preparedPtr
      have state : AtDecode decoding base (BitVec.ofNat 64 body.length) (text+BitVec.ofNat 64 0)
          0 (output+24#64 + BitVec.ofNat 64 0) 0 := by
        rw [body_length_numeric,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,BitVec.add_zero]
        exact startState
      have room : 24 + (groups digits).length ≤ capacity.toNat := by omega
      obtain ⟨stream,streamFrame⟩ := stream_from_platform entry.platform decodingFrame state rfl
        (by rw [Nat.zero_add,body_length_numeric]) (body_snapshot p s input) (by decide) mapped
        (by rw [Nat.add_zero,stream_groups]; exact room)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,BitVec.add_zero] at stream streamFrame
      obtain ⟨d,dBound,decoded,decodedRun,decodedPC,decodedMem,decodedPtr,finalState,decodeObserved⟩ := decode_group_memory stream
      have decodedSp : GPR.x2.get decoded = some (stack s).base := by
        rw [finalState]
        exact (decoder_final_keeps p decoding base (BitVec.ofNat 64 body.length) text 0 (output+24#64) 0 digits .x2
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans decodingSp
      have decodedOut : GPR.x18.get decoded = some output := by
        rw [finalState]
        exact (decoder_final_keeps p decoding base (BitVec.ofNat 64 body.length) text 0 (output+24#64) 0 digits .x18
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans decodingOut
      let endPointer := output+24#64 + BitVec.ofNat 64 (groups digits).length
      obtain ⟨publishGrant,publishedFrame⟩ := publish_from_platform entry.platform (finalState.symm ▸ streamFrame)
        decodedPC decodedOut decodedPtr (Nat.le_trans (Nat.le_add_right 24 (groups digits).length) room)
      have commit := metadata_publish publishGrant
      have delta : endPointer-(output+24#64) = BitVec.ofNat 64 (groups digits).length := by
        unfold endPointer
        rw [BitVec.add_comm (output+24#64),BitVec.add_sub_cancel]
      have publishedMemory := publication_memory p decoded base output endPointer
      rw [delta,decodedMem,decodingMem] at publishedMemory
      have publishedSp := (publication_keeps p decoded base output endPointer .x2 (by decide) (by decide)).trans decodedSp
      obtain ⟨ret,retPC,retSp,retStatus,retMem,saved,finalFrame,retObserved⟩ :=
        finish_platform entry publishedFrame (read_put _ _ _) publishedSp (result:=.decoded (groups digits))
          (by intro b e; cases e; exact room) (publication_status _ _ _ _ _) publishedMemory
      have launchObserved := decode_start_observed launchGrant
      change ObservedSteps base decoding (decodeStreamTrace base text (output+24#64) 0 digits) decoded at decodeObserved
      rw [bodyText] at decodeObserved
      have publicationObserved := metadata_publish_observed publishGrant
      have walked := (((traceCapacity.append launchObserved).append decodeObserved).append publicationObserved).append retObserved
      have bodyTrace := public_body_success pub publicValid mapped accepted room
      have expected : result = .decoded (groups digits) := by
        unfold result
        rw [strict_reference_agrees]
        unfold replayReference
        rw [refBody,mapped]
        dsimp only
        rw [if_pos (canonical.mp accepted)]
        rw [if_pos room]
      rw [expected]
      have digitsLength := map_alphabet_length mapped
      exact ⟨14+n+v+(publicPadTrace pub).length+5+k+4+d+6+15,by omega,_,(((untilCap.trans launch).trans decodedRun).trans commit).trans ret,
        retPC,retSp,retStatus,retMem,saved,finalFrame,by
          change ObservedSteps base s (publicTrace pub) _
          simpa only [publicTrace,bodyTrace,publicationTrace,List.append_assoc] using walked⟩

theorem platform_complete {p : Placement} {s : Machine} {base input output link : Address}
    (entry : PlatformEntry p s base input output link) :
    let bytes := textBytes p s input
    let result := ethLibReference bytes (capacityWord p s output).toNat
    ∃ events final, events.length ≤ 44 * bytes.length + 100 ∧ Completed base link s final events ∧
      final.regs.get? .x2 = some (stackPointer s) ∧ final.regs.get? .x10 = some result.status ∧
      final.mem = callerMemory p (spilled p s base 13).mem output result ∧ SavedPreserved s final ∧
      RamFrame p s final output := by
  obtain ⟨steps,bound,final,run,pc,sp,status,mem,saved,ram,observed⟩ := platform_replay entry
  have ⟨length,_⟩ := observed.monitored.single_exit run pc pc entry.caller
  exact ⟨_,final,by rw [length]; exact bound,⟨observed,pc,entry.caller⟩,sp,status,mem,saved,ram⟩

theorem platform_return_facts {p : Placement} {s t : Machine} {base input output link : Address}
    {events : List PublicAccess} (entry : PlatformEntry p s base input output link)
    (complete : Completed base link s t events) :
    let result := ethLibReference (textBytes p s input) (capacityWord p s output).toNat
    t.regs.get? .x2 = some (stackPointer s) ∧ t.regs.get? .x10 = some result.status ∧
      t.mem = callerMemory p (spilled p s base 13).mem output result ∧ SavedPreserved s t ∧
      RamFrame p s t output ∧ events.length ≤ 44 * (textBytes p s input).length + 100 := by
  obtain ⟨trace,final,bound,returned,sp,status,mem,saved,ram⟩ := platform_complete entry
  obtain ⟨state,log⟩ := complete.unique returned
  subst final trace
  exact ⟨sp,status,mem,saved,ram,bound⟩

theorem platform_public_trace {p : Placement} {s t : Machine} {base input output link : Address}
    {events : List PublicAccess} (entry : PlatformEntry p s base input output link)
    (complete : Completed base link s t events) :
    events = publicTrace (PublicInputs.ofCall p s base input output link) := by
  obtain ⟨_,_,final,_,pc,_,_,_,_,_,observed⟩ := platform_replay entry
  exact (complete.unique ⟨observed,pc,entry.caller⟩).2

def leafInstruction : instruction → Bool
  | .ITYPE (_,_,_,.ADDI) | .ITYPE (_,_,_,.ANDI) |
    .BTYPE (_,_,_,.BEQ) | .BTYPE (_,_,_,.BNE) | .BTYPE (_,_,_,.BLTU) | .BTYPE (_,_,_,.BGEU) |
    .SHIFTIOP (_,_,_,.SLLI) | .SHIFTIOP (_,_,_,.SRLI) |
    .RTYPE (_,_,_,.ADD) | .RTYPE (_,_,_,.SUB) | .RTYPE (_,_,_,.OR) | .RTYPE (_,_,_,.SRL) |
    .MUL (_,_,_,⟨.Low,.Signed,.Signed⟩) |
    .LOAD _ | .STORE _ |
    .JAL (_,.Regidx 0#5) | .JALR (0#12,.Regidx 1#5,.Regidx 0#5) => true
  | _ => false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem image_leaf : ∀ i : Fin 144, leafInstruction (siteAt i).scalar = true := by
  decide +kernel

end Discv5.ENRTextDecode.RISCV64
