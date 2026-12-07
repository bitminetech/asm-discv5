import Proofs.Discv5ENRTextDecodeRISCV64RoundPlatform
import Proofs.Discv5ENRTextDecodeRISCV64ValidateLoopPlatform

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement virtualMemory)

theorem stream_from_platform {p : Placement} {s t : Machine} {base input output acc text : Address}
    {consumed emittedCount held : Nat} {bytes : List (BitVec 8)} {digits : List (BitVec 6)}
    (platform : OutputPlatform p s base input output) (frame : RamFrame p s t output)
    (state : AtDecode t base (BitVec.ofNat 64 bytes.length) (text + BitVec.ofNat 64 consumed)
      acc (output+24#64 + BitVec.ofNat 64 emittedCount) held)
    (textStart : text = textOffset p s input + input + 4#64)
    (fit : consumed + bytes.length = (countWord p s input).toNat - 4)
    (snapshot : SliceBytes p s text consumed bytes) (small : held < 8)
    (alphabetOk : bytes.mapM alphabet = some digits)
    (room : 24 + emittedCount + (stream acc held digits).length ≤ (capacityWord p s output).toNat) :
    DecodeStreamGrant p base t (BitVec.ofNat 64 bytes.length) (text + BitVec.ofNat 64 consumed)
      acc (output+24#64 + BitVec.ofNat 64 emittedCount) held digits ∧
    RamFrame p s (streamFinal p base t (BitVec.ofNat 64 bytes.length) (text + BitVec.ofNat 64 consumed)
      acc (output+24#64 + BitVec.ofNat 64 emittedCount) held digits) output := by
  have nBound := input_count_bound platform.toLinuxPlatform.extents
  induction bytes generalizing t consumed emittedCount held digits acc with
  | nil =>
    have empty : digits = [] := Option.some.inj alphabetOk.symm
    subst digits
    exact ⟨.done (decode_guard_from_platform platform.toLinuxPlatform frame state.pc state.count) state.destReg,
      decode_guard_frame frame⟩
  | cons byte tail ih =>
    have bodySize : tail.length + 1 < 2^64 := by simp only [List.length_cons] at fit; omega
    have remaining : BitVec.ofNat 64 (byte :: tail).length ≠ 0#64 := by
      intro z
      have n := congrArg BitVec.toNat z
      simp only [List.length_cons,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bodySize] at n
      change tail.length + 1 = 0 at n
      omega
    let inputPtr := text + BitVec.ofNat 64 consumed
    have read : Span (inputRegion p s input) inputPtr 1 := by
      have exactAddr : inputPtr = textOffset p s input + input + BitVec.ofNat 64 (4+consumed) := by
        unfold inputPtr
        rw [textStart,BitVec.add_assoc,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
      rw [exactAddr]
      apply input_byte_span platform.toLinuxPlatform.extents
      simp only [List.length_cons] at fit
      omega
    have observed : decodeByte p t inputPtr = byte := by
      have first := read 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at first
      have data := snapshot 0 (by simp)
      simp only [Nat.add_zero,List.getElem_cons_zero] at data
      exact (platform.toLinuxPlatform.virtualInput frame first).trans data
    obtain ⟨digit,sextets,first,tailValid,exactDigits⟩ :
        ∃ digit sextets, alphabet byte = some digit ∧ tail.mapM alphabet = some sextets ∧
          digits = digit :: sextets := by
      cases first : alphabet byte with
      | none => simp [List.mapM_cons,first] at alphabetOk
      | some digit =>
        cases tailValid : tail.mapM alphabet with
        | none => simp [List.mapM_cons,first,tailValid] at alphabetOk
        | some rest =>
          have same : some (digit :: rest) = some digits := by
            simpa [List.mapM_cons,first,tailValid] using alphabetOk
          exact ⟨digit,rest,rfl,rfl,(Option.some.inj same).symm⟩
    subst digits
    have symbol : alphabet (decodeByte p t inputPtr) = some digit := by rwa [observed]
    have space (more : 8 ≤ held+6) : 24 + emittedCount < (capacityWord p s output).toNat := by
      simp only [stream,if_neg (show ¬ held+6 < 8 by omega),List.length_cons] at room
      omega
    obtain ⟨round,nextFrame⟩ := round_from_platform platform frame state read small symbol space
    have nextState := round_next state round remaining small
    have inputNext : inputPtr + 1#64 = text + BitVec.ofNat 64 (consumed+1) := by
      unfold inputPtr
      rw [BitVec.add_assoc,BitVec.ofNat_add]
    have remNext : BitVec.ofNat 64 (byte :: tail).length - 1#64 = BitVec.ofNat 64 tail.length := by
      rw [List.length_cons,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have suffix : SliceBytes p s text (consumed+1) tail := by
      intro j hj
      have fromStart := snapshot (j+1) (by simp only [List.length_cons]; omega)
      rw [show consumed+1+j = consumed+(j+1) by omega]
      exact fromStart
    have shorter : consumed+1 + tail.length = (countWord p s input).toNat - 4 := by
      simp only [List.length_cons] at fit
      omega
    let next := roundResult p t base (BitVec.ofNat 64 (byte :: tail).length) inputPtr acc
      (output+24#64 + BitVec.ofNat 64 emittedCount) held digit
    have continuation : DecodeStreamGrant p base next
        (BitVec.ofNat 64 (byte :: tail).length - 1#64) (inputPtr+1#64) (push acc digit)
        (streamOutput (output+24#64 + BitVec.ofNat 64 emittedCount) held) (streamHeld held) sextets ∧
        RamFrame p s (streamFinal p base next
          (BitVec.ofNat 64 (byte :: tail).length - 1#64) (inputPtr+1#64) (push acc digit)
          (streamOutput (output+24#64 + BitVec.ofNat 64 emittedCount) held) (streamHeld held) sextets) output := by
      rw [inputNext,remNext]
      rw [inputNext,remNext] at nextState
      by_cases skip : held+6 < 8
      · rw [streamOutput,if_pos skip]
        rw [streamOutput,if_pos skip] at nextState
        exact ih nextFrame nextState shorter suffix
          (by unfold streamHeld; rw [if_pos skip]; exact skip) tailValid
          (by simpa only [stream,skip,if_true,streamHeld] using room)
      · have address : output+24#64 + BitVec.ofNat 64 emittedCount + 1#64 =
            output+24#64 + BitVec.ofNat 64 (emittedCount+1) := by
          rw [BitVec.add_assoc,BitVec.ofNat_add]
        rw [streamOutput,if_neg skip,address]
        rw [streamOutput,if_neg skip,address] at nextState
        exact ih nextFrame nextState shorter suffix
          (by unfold streamHeld; rw [if_neg skip]; omega) tailValid (by
            simp only [stream,skip,if_false,List.length_cons] at room
            unfold streamHeld
            rw [if_neg skip]
            omega)
    exact ⟨.next remaining small round continuation.1,continuation.2⟩

end Discv5.ENRTextDecode.RISCV64
