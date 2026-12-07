import Proofs.Discv5ENRTextDecodeRISCV64PlatformCall

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stackPointer)

structure AccessGranted (p : Placement) (s : Machine) (base input output : Address) (ev : PublicAccess) : Prop where
  fetch : ∀ access ∈ fetchGranules ev, Span (textRegion base) access.1 access.2
  read : ∀ address width, ev.read = some (address,width) →
    Span (inputRegion p s input) address width ∨ Span (outputRegion p s output) address width ∨
      Span (scratchRegion s) address width
  write : ∀ address width, ev.write = some (address,width) →
    Span (outputRegion p s output) address width ∨ Span (scratchRegion s) address width

def TraceGranted (p : Placement) (s : Machine) (base input output : Address) (events : List PublicAccess) : Prop :=
  ∀ ev ∈ events, AccessGranted p s base input output ev

namespace TraceGranted

theorem nil {p : Placement} {s : Machine} {base input output : Address} :
    TraceGranted p s base input output [] := by intro _ h; cases h

theorem one {p : Placement} {s : Machine} {base input output : Address} {event : PublicAccess}
    (grant : AccessGranted p s base input output event) :
    TraceGranted p s base input output [event] := by
  intro ev h
  rw [List.mem_singleton] at h
  exact h.symm ▸ grant

theorem append {p : Placement} {s : Machine} {base input output : Address} {a b : List PublicAccess}
    (left : TraceGranted p s base input output a) (right : TraceGranted p s base input output b) :
    TraceGranted p s base input output (a ++ b) :=
  fun ev h => (List.mem_append.mp h).elim (left ev) (right ev)

theorem optional {p : Placement} {s : Machine} {base input output : Address} {a : List PublicAccess}
    (skip : Bool) (steps : skip ≠ true → TraceGranted p s base input output a) :
    TraceGranted p s base input output (if skip then [] else a) := by
  by_cases same : skip = true
  · rw [if_pos same]
    exact .nil
  rw [if_neg same]
  exact steps same

end TraceGranted

private theorem ordinary_fetch {base : Address} {offset width : Nat}
    (valid : (textRegion base).Valid) (fit : offset ≤ 436)
    (ev : PublicAccess) (atPC : ev.pc = base + BitVec.ofNat 64 offset) (size : ev.width = width) :
    ∀ access ∈ fetchGranules ev, Span (textRegion base) access.1 access.2 := by
  intro access member
  unfold fetchGranules at member
  rw [atPC,size] at member
  split at member
  · rw [List.mem_singleton] at member
    subst access
    exact address_span valid (by omega)
  · split at member
    · rw [List.mem_singleton] at member
      subst access
      exact address_span valid (by omega)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with h | h
      · subst access
        exact address_span valid (by omega)
      · subst access
        change Span (textRegion base) (base + BitVec.ofNat 64 offset + 2#64) 2
        rw [BitVec.add_assoc,show 2#64 = BitVec.ofNat 64 2 from rfl,← BitVec.ofNat_add]
        exact address_span valid (by omega)

private theorem return_fetch {base : Address} (valid : (textRegion base).Valid) (aligned : base.toNat % 4 = 0) :
    ∀ access ∈ fetchGranules (pcEvent base 354), Span (textRegion base) access.1 access.2 := by
  have width : instructionWidth 354 = 2 := by decide +kernel
  have notWord : (base + 354#64).toNat % 4 ≠ 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
    change (base.toNat + 354) % 4 ≠ 0
    rw [Nat.add_mod,aligned]
    decide
  intro access member
  unfold fetchGranules at member
  change access ∈ (if (base+354#64).toNat % 4 = 0 then [(base+354#64,4)]
    else if instructionWidth 354 = 2 then [(base+354#64,2)] else [(base+354#64,2),(base+354#64+2#64,2)]) at member
  rw [if_neg notWord,if_pos width,List.mem_singleton] at member
  subst access
  exact address_span (off:=354) (n:=2) valid (by decide)

private theorem plain_grant {p : Placement} {s : Machine} {base input output : Address}
    (valid : (textRegion base).Valid) (offset : Nat) (fit : offset ≤ 436) :
    AccessGranted p s base input output (pcEvent base offset) :=
  ⟨ordinary_fetch valid fit _ rfl rfl,(fun _ _ h => by cases h),(fun _ _ h => by cases h)⟩

private theorem plain_trace {p : Placement} {s : Machine} {base input output : Address}
    (valid : (textRegion base).Valid) (offsets : List Nat) (fit : ∀ i ∈ offsets, i ≤ 436) :
    TraceGranted p s base input output (pcEvents base offsets) := by
  intro ev member
  obtain ⟨i,within,value⟩ := List.mem_map.mp member
  subst ev
  exact plain_grant valid i (fit i within)

private theorem read_grant {p : Placement} {s : Machine} {base input output address : Address}
    (valid : (textRegion base).Valid) (offset width : Nat) (fit : offset ≤ 436)
    (scope : Span (inputRegion p s input) address width ∨ Span (outputRegion p s output) address width ∨
      Span (scratchRegion s) address width) :
    AccessGranted p s base input output (dataReadEvent base offset address width) := by
  refine ⟨ordinary_fetch valid fit _ rfl rfl,?_,(fun _ _ h => by cases h)⟩
  intro a n exactRead
  cases exactRead
  exact scope

private theorem write_grant {p : Placement} {s : Machine} {base input output address : Address}
    (valid : (textRegion base).Valid) (offset width : Nat) (fit : offset ≤ 436)
    (scope : Span (outputRegion p s output) address width ∨ Span (scratchRegion s) address width) :
    AccessGranted p s base input output (dataWriteEvent base offset address width) := by
  refine ⟨ordinary_fetch valid fit _ rfl rfl,(fun _ _ h => by cases h),?_⟩
  intro a n exactWrite
  cases exactWrite
  exact scope

theorem stack_traces_granted {p : Placement} {s : Machine} {base input output link : Address}
    (entry : PlatformEntry p s base input output link) :
    let pub := PublicInputs.ofCall p s base input output link
    TraceGranted p s base input output (spillsTrace pub) ∧ TraceGranted p s base input output (epilogueTrace pub) := by
  intro pub
  let hw := entry.platform.toLinuxPlatform
  have writes : TraceGranted p s base input output ((List.range 13).map
      (fun i => dataWriteEvent base (2 + 2 * i) (pub.sp-112#64 + BitVec.ofNat 64 (8 * i)) 8)) := by
    intro e mem
    obtain ⟨i,inRange,same⟩ := List.mem_map.mp mem
    subst e
    have fit := List.mem_range.mp inRange
    exact write_grant hw.extents.code _ 8 (by omega) (.inr (scratch_slot_span hw.extents i fit))
  have restores : TraceGranted p s base input output ((List.range 13).map
      (fun i => dataReadEvent base (326 + 2 * i) (pub.sp-112#64 + BitVec.ofNat 64 (8 * i)) 8)) := by
    intro e mem
    obtain ⟨i,inRange,same⟩ := List.mem_map.mp mem
    subst e
    have fit := List.mem_range.mp inRange
    exact read_grant hw.extents.code _ 8 (by omega) (.inr (.inr (scratch_slot_span hw.extents i fit)))
  have boundary : AccessGranted p s base input output (pcEvent base 354) :=
    ⟨return_fetch hw.extents.code hw.entryAlignment,(fun _ _ h => by cases h),(fun _ _ h => by cases h)⟩
  exact ⟨(TraceGranted.one (plain_grant hw.extents.code 0 (by decide))).append writes,
    restores.append ((TraceGranted.one (plain_grant hw.extents.code 352 (by decide))).append (TraceGranted.one boundary))⟩

private theorem prefix_trace_granted {p : Placement} {s : Machine} {base input output : Address}
    (ext : EntryExtents p s base input output) (n : Nat) (fit : n ≤ 4)
    (long : 4 ≤ (countWord p s input).toNat) :
    TraceGranted p s base input output (checkedPrefixTrace base (textOffset p s input + input) n) := by
  intro e member
  unfold checkedPrefixTrace at member
  obtain ⟨i,chosen,inside⟩ := List.mem_flatMap.mp member
  have idx : i < n := List.mem_range.mp chosen
  simp only [prefixOctetTrace,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with hit | hit | hit <;> subst e
  · exact read_grant ext.code _ 1 (by omega) (.inl (input_byte_span ext i (by omega)))
  · exact plain_grant ext.code _ (by omega)
  · exact plain_grant ext.code _ (by omega)

theorem envelope_trace_granted {p : Placement} {s : Machine} {base input output link : Address}
    (entry : PlatformEntry p s base input output link) :
    let pub := PublicInputs.ofCall p s base input output link
    TraceGranted p s base input output (envelopeTrace pub) := by
  intro pub
  let ext := entry.platform.toLinuxPlatform.extents
  have inputFits := ext.textFits
  have min := ext.offsetLower
  have countRead : Span (inputRegion p s input) (input+16#64) 8 :=
    slice_span ext.inputExtent 16 8 (by omega)
  have offsetRead : Span (inputRegion p s input) (input+8#64) 8 :=
    slice_span ext.inputExtent 8 8 (by omega)
  have ingress : TraceGranted p s base input output (inputHeaderTrace pub) :=
    (plain_trace ext.code [28,30,32] (by intro i hi; simp at hi; omega)).append
      ((TraceGranted.one (read_grant ext.code 34 8 (by decide) (.inl countRead))).append
        (plain_trace ext.code [38,40] (by intro i hi; simp at hi; omega)))
  have pointer : TraceGranted p s base input output (descriptorTrace base input) :=
    (TraceGranted.one (read_grant ext.code 44 8 (by decide) (.inl offsetRead))).append
      (TraceGranted.one (plain_grant ext.code 48 (by decide)))
  unfold envelopeTrace
  apply ingress.append
  by_cases short : pub.bytes.length < 4
  · rw [if_pos short]
    exact .nil
  rw [if_neg short]
  have full : 4 ≤ (countWord p s input).toNat := by
    have size : pub.bytes.length = (countWord p s input).toNat := by simp only [pub,PublicInputs.ofCall,textBytes,List.length_ofFn]
    omega
  have count : prefixChecks pub.bytes ≤ 4 := by
    unfold prefixChecks
    split
    · decide
    split
    · decide
    split <;> decide
  have octets := prefix_trace_granted ext (prefixChecks pub.bytes) count full
  rw [List.append_assoc]
  apply pointer.append
  apply octets.append
  split
  · have body : TraceGranted p s base input output (bodyCheckTrace base) :=
      plain_trace ext.code [98,100,102,106,108] (by intro i hi; simp at hi; omega)
    apply body.append
    split
    · exact .nil
    · exact .one (plain_grant ext.code 112 (by decide))
  · exact .nil

private theorem validation_class_granted {p : Placement} {s : Machine} {base input output : Address}
    (valid : (textRegion base).Valid) (byte : BitVec 8) :
    TraceGranted p s base input output (validationClassTrace base byte) := by
  unfold validationClassTrace
  repeat' (first | apply TraceGranted.append | exact .nil | exact .one (plain_grant valid _ (by decide)) |
    apply plain_trace valid; intro i hi; simp at hi; omega | split)

private theorem validation_loop_granted {p : Placement} {s : Machine} {base input output : Address}
    (ext : EntryExtents p s base input output) (first : Nat) (bytes : List (BitVec 8))
    (fit : 4 + first + bytes.length ≤ (countWord p s input).toNat) :
    TraceGranted p s base input output
      (validationLoopTrace base (textOffset p s input + input + 4#64 + BitVec.ofNat 64 first) bytes) := by
  induction bytes generalizing first with
  | nil => exact .one (plain_grant ext.code 114 (by decide))
  | cons b rest ih =>
    let ptr := textOffset p s input + input + 4#64 + BitVec.ofNat 64 first
    have address : ptr = textOffset p s input + input + BitVec.ofNat 64 (4+first) := by
      unfold ptr
      rw [BitVec.add_assoc,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
    have bounded : 4 + first < (countWord p s input).toNat := by simp only [List.length_cons] at fit; omega
    have data : Span (inputRegion p s input) ptr 1 := by rw [address]; exact input_byte_span ext _ bounded
    have head : TraceGranted p s base input output
        (pcEvents base [114,118] ++ [dataReadEvent base 122 ptr 1,pcEvent base 126]) :=
      (plain_trace ext.code [114,118] (by intro i hi; simp at hi; omega)).append
        ((TraceGranted.one (read_grant ext.code 122 1 (by decide) (.inl data))).append
          (TraceGranted.one (plain_grant ext.code 126 (by decide))))
    unfold validationLoopTrace
    apply head.append
    apply (validation_class_granted ext.code b).append
    split
    · have next : ptr + 1#64 = textOffset p s input + input + 4#64 + BitVec.ofNat 64 (first+1) := by
        unfold ptr
        rw [BitVec.add_assoc,BitVec.ofNat_add]
      rw [next]
      exact ih (first+1) (by simp only [List.length_cons] at fit; omega)
    · exact .nil

private theorem padding_class_granted {p : Placement} {s : Machine} {base input output : Address}
    (code : (textRegion base).Valid) (byte : BitVec 8) :
    TraceGranted p s base input output (padClassTrace base byte) := by
  unfold padClassTrace
  refine (plain_trace code [372,376,378] (by intro i hi; simp at hi; omega)).append ?_
  by_cases upper : padUpper byte = true
  · rw [if_pos upper]
    exact .nil
  rw [if_neg upper]
  refine (plain_trace code [382,386,390] (by intro i hi; simp at hi; omega)).append ?_
  by_cases lower : padLower byte = true
  · rw [if_pos lower]
    exact .nil
  rw [if_neg lower]
  exact plain_trace code [394,398,402] (by intro i hi; simp at hi; omega)

private theorem padding_mask_granted {p : Placement} {s : Machine} {base input output : Address}
    (code : (textRegion base).Valid) (length rank : Address) :
    TraceGranted p s base input output (padMaskTrace base length rank) := by
  unfold padMaskTrace
  refine (plain_trace code [406,410] (by intro i hi; simp at hi; omega)).append ?_
  by_cases odd : padOdd length = true
  · rw [if_pos odd]
    exact plain_trace code [424,428] (by intro i hi; simp at hi; omega)
  rw [if_neg odd]
  by_cases fits : padFits rank length = true
  · rw [if_pos fits]
    exact plain_trace code [414,418,422] (by intro i hi; simp at hi; omega)
  rw [if_neg fits]
  exact plain_trace code [414,418] (by intro i hi; simp at hi; omega)

private theorem padding_byte_granted {p : Placement} {s : Machine} {base input output address : Address}
    (code : (textRegion base).Valid) (span : Span (inputRegion p s input) address 1) :
    TraceGranted p s base input output [pcEvent base 364, dataReadEvent base 368 address 1] := by
  have addressStep : AccessGranted p s base input output (pcEvent base 364) := plain_grant code 364 (by decide)
  have readStep : AccessGranted p s base input output (dataReadEvent base 368 address 1) :=
    read_grant code 368 1 (by decide) (.inl span)
  intro event used
  rcases (by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using used :
      event = pcEvent base 364 ∨ event = dataReadEvent base 368 address 1) with head | tail
  · exact head.symm ▸ addressStep
  · exact tail.symm ▸ readStep

private theorem padding_head_granted {p : Placement} {s : Machine} {base input output : Address}
    (code : (textRegion base).Valid) : TraceGranted p s base input output (padHeadTrace base) := by
  rw [padHeadTrace.eq_1]
  exact plain_trace code [174,356,360] (by intro i hi; simp at hi; omega)

private theorem padding_tail_granted {p : Placement} {s : Machine} {base input output : Address}
    (code : (textRegion base).Valid) (length address : Address) (byte : BitVec 8)
    (lease : padSkipped length ≠ true → Span (inputRegion p s input) address 1) :
    TraceGranted p s base input output
      (if padSkipped length then [] else
        [pcEvent base 364, dataReadEvent base 368 address 1] ++ padClassTrace base byte ++
          if padReject byte then [] else padMaskTrace base length (padRank byte)) := by
  apply TraceGranted.optional
  intro skip
  have first : TraceGranted p s base input output
      ([pcEvent base 364, dataReadEvent base 368 address 1] ++ padClassTrace base byte) :=
    (padding_byte_granted code (lease skip)).append (padding_class_granted code byte)
  have last : TraceGranted p s base input output
      (if padReject byte then [] else padMaskTrace base length (padRank byte)) :=
    TraceGranted.optional (padReject byte) (fun _ => padding_mask_granted code length (padRank byte))
  exact first.append last

private theorem padding_accesses_granted {p : Placement} {s : Machine} {base input output : Address}
    (ext : EntryExtents p s base input output) (length address : Address) (byte : BitVec 8)
    (lease : padSkipped length ≠ true → Span (inputRegion p s input) address 1) :
    TraceGranted p s base input output (padTrace base length address byte) := by
  rw [padTrace.eq_1]
  exact (padding_head_granted ext.code).append (padding_tail_granted ext.code length address byte lease)

private theorem padding_trace_granted {p : Placement} {s : Machine} {base input output link : Address}
    (entry : PlatformEntry p s base input output link) :
    TraceGranted p s base input output (publicPadTrace (PublicInputs.ofCall p s base input output link)) := by
  let ext := entry.platform.toLinuxPlatform.extents
  let body := originalBody p s input
  let length := originalBodyLength p s input
  let address := padTailAddress (originalBodyPtr p s input) body.length
  let byte := padByte body
  have lengthEq : BitVec.ofNat 64 body.length = length := by rw [body_length_numeric]; rfl
  have traceEq : publicPadTrace (PublicInputs.ofCall p s base input output link) = padTrace base length address byte := by
    change padTrace base (BitVec.ofNat 64 body.length) address byte = _
    rw [lengthEq]
  rw [traceEq]
  refine padding_accesses_granted ext length address byte ?_
  intro skipped
  have exactLength := originalBodyLength_nat (input_count_bound ext)
  have long : ¬ length.toNat % 4 < 2 := fun small => skipped ((padSkipped_iff length).mpr small)
  have positive : 0 < body.length := by change length.toNat = body.length at exactLength; omega
  exact pad_tail_span ext positive

private theorem bounce_fetch {base : Address} (valid : (textRegion base).Valid) (aligned : base.toNat % 4 = 0) :
    ∀ access ∈ fetchGranules (pcEvent base 438), Span (textRegion base) access.1 access.2 := by
  have width : instructionWidth 438 = 2 := by decide +kernel
  have notWord : (base + 438#64).toNat % 4 ≠ 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
    change (base.toNat + 438) % 4 ≠ 0
    rw [Nat.add_mod, aligned]
    decide
  intro access member
  unfold fetchGranules at member
  change access ∈ (if (base+438#64).toNat % 4 = 0 then [(base+438#64,4)]
    else if instructionWidth 438 = 2 then [(base+438#64,2)] else [(base+438#64,2),(base+438#64+2#64,2)]) at member
  rw [if_neg notWord,if_pos width,List.mem_singleton] at member
  subst access
  exact address_span (off:=438) (n:=2) valid (by decide)

private theorem capacity_trace_granted {p : Placement} {s : Machine} {base input output link : Address}
    (entry : PlatformEntry p s base input output link) (needed : Nat) :
    let pub := PublicInputs.ofCall p s base input output link
    TraceGranted p s base input output (capacityTrace pub needed) := by
  intro pub
  let ext := entry.platform.toLinuxPlatform.extents
  unfold capacityTrace
  simp only [List.append_assoc]
  apply TraceGranted.append
  · exact (plain_trace ext.code [432,434] (by intro i hi; simp at hi; omega)).append
      ((TraceGranted.one ⟨bounce_fetch ext.code entry.platform.entryAlignment,
        (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩).append
        (plain_trace ext.code [180,184] (by intro i hi; simp at hi; omega)))
  apply TraceGranted.append
  · exact .one (read_grant ext.code 186 8 (by decide) (.inr (.inl (output_capacity_span ext))))
  apply TraceGranted.append
  · exact plain_trace ext.code [190,192] (by intro i hi; simp at hi; omega)
  split
  · exact .nil
  · apply TraceGranted.append
    · exact plain_trace ext.code [196,198] (by intro i hi; simp at hi; omega)
    split
    · exact plain_trace ext.code [202,204,208,210] (by intro i hi; simp at hi; omega)
    · exact .nil

private theorem sextet_trace_granted {p : Placement} {s : Machine} {base input output : Address}
    (valid : (textRegion base).Valid) (byte : BitVec 8) :
    TraceGranted p s base input output (sextetTrace base byte) := by
  unfold sextetTrace decodeSymbolTrace
  repeat' (first | apply TraceGranted.append | exact .nil | exact .one (plain_grant valid _ (by decide)) |
    apply plain_trace valid; intro i hi; simp at hi; omega | split)

private theorem decode_stream_granted {p : Placement} {s : Machine} {base input output : Address}
    (ext : EntryExtents p s base input output) (first written held : Nat) (acc : Address)
    (digits : List (BitVec 6)) (available : 4 + first + digits.length ≤ (countWord p s input).toNat)
    (room : 24 + written + (stream acc held digits).length ≤ (capacityWord p s output).toNat) :
    TraceGranted p s base input output
      (decodeStreamTrace base (textOffset p s input + input + 4#64 + BitVec.ofNat 64 first)
        (output+24#64 + BitVec.ofNat 64 written) held digits) := by
  induction digits generalizing first written held acc with
  | nil => exact .one (plain_grant ext.code 212 (by decide))
  | cons digit tail ih =>
    let src := textOffset p s input + input + 4#64 + BitVec.ofNat 64 first
    let dst := output+24#64 + BitVec.ofNat 64 written
    have readAddress : src = textOffset p s input + input + BitVec.ofNat 64 (4+first) := by
      unfold src
      rw [BitVec.add_assoc,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
    have fit : 4 + first < (countWord p s input).toNat := by simp only [List.length_cons] at available; omega
    have read : Span (inputRegion p s input) src 1 := by rw [readAddress]; exact input_byte_span ext _ fit
    have inputTrace : TraceGranted p s base input output (decodeInputTrace base src) :=
      (TraceGranted.one (plain_grant ext.code 212 (by decide))).append
        ((TraceGranted.one (read_grant ext.code 216 1 (by decide) (.inl read))).append
          (plain_trace ext.code [220,222,224] (by intro i hi; simp at hi; omega)))
    have tailIn : 4 + (first+1) + tail.length ≤ (countWord p s input).toNat := by
      simp only [List.length_cons] at available
      omega
    have srcNext : src + 1#64 = textOffset p s input + input + 4#64 + BitVec.ofNat 64 (first+1) := by
      unfold src
      rw [BitVec.add_assoc,BitVec.ofNat_add]
    have dstNext : dst + 1#64 = output+24#64 + BitVec.ofNat 64 (written+1) := by
      unfold dst
      rw [BitVec.add_assoc,BitVec.ofNat_add]
    unfold decodeStreamTrace decodeRoundTrace
    apply TraceGranted.append
    · apply TraceGranted.append
      · apply TraceGranted.append
        · exact inputTrace.append (sextet_trace_granted ext.code (sextetByte digit))
        · exact plain_trace ext.code [278,280,284,286,288] (by intro i hi; simp at hi; omega)
      split
      · exact .nil
      · rename_i emits
        have write : Span (outputRegion p s output) dst 1 := by
          apply output_byte_span ext
          simp only [stream,if_neg emits,List.length_cons] at room
          omega
        exact (plain_trace ext.code [292,294] (by intro i hi; simp at hi; omega)).append
          ((TraceGranted.one (write_grant ext.code 298 1 (by decide) (.inl write))).append
            (plain_trace ext.code [302,304] (by intro i hi; simp at hi; omega)))
    · rw [srcNext]
      by_cases small : held+6 < 8
      · rw [streamOutput,if_pos small]
        exact ih (first+1) written (streamHeld held) (push acc digit) tailIn (by
          simpa only [stream,streamHeld,if_pos small] using room)
      · rw [streamOutput,if_neg small,dstNext]
        apply ih (first+1) (written+1) (streamHeld held) (push acc digit) tailIn
        simp only [stream,if_neg small,List.length_cons] at room
        unfold streamHeld
        rw [if_neg small]
        omega

private theorem publication_trace_granted {p : Placement} {s : Machine} {base input output link : Address}
    (entry : PlatformEntry p s base input output link) (hasRoom : 24 ≤ (capacityWord p s output).toNat) :
    TraceGranted p s base input output (publicationTrace (PublicInputs.ofCall p s base input output link)) := by
  let ext := entry.platform.toLinuxPlatform.extents
  have one : Span (outputRegion p s output) (output+8#64) 8 := by
    have fit : 8 + 8 ≤ (outputRegion p s output).size := by
      change 8 + 8 ≤ max 8 (capacityWord p s output).toNat
      omega
    exact slice_span ext.outputExtent 8 8 fit
  have two : Span (outputRegion p s output) (output+16#64) 8 := by
    have fit : 16 + 8 ≤ (outputRegion p s output).size := by
      change 16 + 8 ≤ max 8 (capacityWord p s output).toNat
      omega
    exact slice_span ext.outputExtent 16 8 fit
  have head := (TraceGranted.one (plain_grant (p:=p) (s:=s) (input:=input) (output:=output) ext.code 306 (by decide))).append
    (TraceGranted.one (write_grant ext.code 308 8 (by decide) (.inl one)))
  have tail := (TraceGranted.one (write_grant (p:=p) (s:=s) (input:=input) ext.code 320 8 (by decide) (.inl two))).append
    (TraceGranted.one (plain_grant ext.code 324 (by decide)))
  exact head.append ((plain_trace ext.code [312,316] (by intro i hi; simp at hi; omega)).append tail)

theorem canonical_trace_granted {p : Placement} {s : Machine} {base input output link : Address}
    (entry : PlatformEntry p s base input output link) :
    let pub := PublicInputs.ofCall p s base input output link
    TraceGranted p s base input output (publicTrace pub) := by
  intro pub
  have ⟨prologue,epilogue⟩ := stack_traces_granted entry
  have envelope := envelope_trace_granted entry
  let ext := entry.platform.toLinuxPlatform.extents
  unfold publicTrace
  apply TraceGranted.append _ epilogue
  apply TraceGranted.append (prologue.append envelope)
  unfold publicBodyTrace
  by_cases absent : ¬ (4 ≤ pub.bytes.length ∧ publicPrefix pub.bytes ∧ (pub.bytes.length-4)%4 ≠ 1)
  · rw [if_neg absent]
    exact .nil
  have valid := Classical.not_not.mp absent
  rw [if_pos valid]
  have size : pub.bytes.length = (countWord p s input).toNat := by simp only [pub,PublicInputs.ofCall,textBytes,List.length_ofFn]
  have bodyFit : 4 + (pub.bytes.drop 4).length ≤ (countWord p s input).toNat := by
    have full := valid.1
    rw [List.length_drop,size]
    omega
  have validation := validation_loop_granted ext 0 (pub.bytes.drop 4) (by omega)
  change TraceGranted p s base input output
    (validationLoopTrace base (pub.data+4#64+0#64) (pub.bytes.drop 4)) at validation
  rw [BitVec.add_zero] at validation
  apply validation.append
  split
  · exact .nil
  · rename_i digits parsed
    apply (padding_trace_granted entry).append
    by_cases rejected : ¬ publicPadAllows pub = true
    · rw [if_neg rejected]
      exact .nil
    rw [if_pos (Classical.not_not.mp rejected)]
    apply (capacity_trace_granted entry (groups digits).length).append
    by_cases full : ¬ 24 + (groups digits).length ≤ pub.capacity
    · rw [if_neg full]
      exact .nil
    have room := Classical.not_not.mp full
    rw [if_pos room]
    have capacity : pub.capacity = (capacityWord p s output).toNat := rfl
    rw [capacity] at room
    have fits : 4 + digits.length ≤ (countWord p s input).toNat := by rw [map_alphabet_length parsed]; exact bodyFit
    have decoded := decode_stream_granted ext 0 0 0 0 digits (by omega)
      (by rw [stream_groups,Nat.add_zero]; exact room)
    change TraceGranted p s base input output (decodeStreamTrace base (pub.data+4#64+0#64) (output+24#64+0#64) 0 digits) at decoded
    rw [BitVec.add_zero,BitVec.add_zero] at decoded
    exact decoded.append (publication_trace_granted entry (Nat.le_trans (Nat.le_add_right 24 _) room))

end Discv5.ENRTextDecode.RISCV64
