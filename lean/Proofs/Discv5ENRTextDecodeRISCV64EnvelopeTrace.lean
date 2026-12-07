import Proofs.Discv5ENRTextDecodeRISCV64PublicTrace

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

local instance (bytes : List (BitVec 8)) : Decidable (publicPrefix bytes) := Classical.propDecidable _

theorem public_prefix_agrees {p : Placement} {s : Machine} {base input output : Address}
    {bytes : List (BitVec 8)} (h : TextSnapshot p s base input output bytes) (enough : 4 ≤ bytes.length) :
    publicPrefix bytes ↔ prefixValid p s base input output := by
  constructor
  · intro good i fit
    exact Option.some.inj ((h.prefixOctets enough i fit).symm.trans (good i fit))
  · intro good i fit
    rw [h.prefixOctets enough i fit,good i fit]

theorem prefix_checks_valid {bytes : List (BitVec 8)} (pref : publicPrefix bytes) :
    prefixChecks bytes = 4 := by
  simp [prefixChecks,pref 0 (by decide),pref 1 (by decide),pref 2 (by decide)]

theorem prefix_checks_reject {bytes : List (BitVec 8)} (i : Fin 4)
    (already : ∀ j < i.val, bytes[j]? = some (expectedPrefix j))
    (mismatch : bytes[i.val]? ≠ some (expectedPrefix i.val)) :
    prefixChecks bytes = i.val+1 := by
  obtain ⟨i,hi⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  · exact if_pos mismatch
  · unfold prefixChecks
    rw [if_neg (fun e => e (already 0 (show 0 < 1 by decide))),if_pos mismatch]
  · unfold prefixChecks
    rw [if_neg (fun e => e (already 0 (show 0 < 2 by decide))),
      if_neg (fun e => e (already 1 (show 1 < 2 by decide))),if_pos mismatch]
  · unfold prefixChecks
    rw [if_neg (fun e => e (already 0 (show 0 < 3 by decide))),
      if_neg (fun e => e (already 1 (show 1 < 3 by decide))),
      if_neg (fun e => e (already 2 (show 2 < 3 by decide)))]

def publicEnvelopeValid (pub : PublicInputs) : Prop :=
  4 ≤ pub.bytes.length ∧ publicPrefix pub.bytes ∧ (pub.bytes.length-4) % 4 ≠ 1

theorem envelope_valid_agrees {p : Placement} {s : Machine} {base input output : Address}
    {pub : PublicInputs} (h : TextSnapshot p s base input output pub.bytes) :
    publicEnvelopeValid pub ↔ inputValid p s base input output := by
  unfold publicEnvelopeValid inputValid
  rw [← h.count]
  exact and_congr_right (fun enough => and_congr_left (fun _ => public_prefix_agrees h enough))

theorem envelope_trace_agrees {p : Placement} {s : Machine} {pub : PublicInputs} {events : List PublicAccess}
    (h : TextSnapshot p s pub.base pub.input pub.output pub.bytes)
    (data : inputAddress p s pub.base pub.input pub.output = pub.data)
    (trace : FrontTraceCase p s pub.base pub.input pub.output events) :
    events = envelopeTrace pub := by
  unfold envelopeTrace inputHeaderTrace
  cases trace with
  | count short =>
    have length : pub.bytes.length < 4 := h.count.symm ▸ short
    rw [if_pos length,List.append_nil]
  | prefixRejected i enough earlier wrong =>
    have length : 4 ≤ pub.bytes.length := h.count.symm ▸ enough
    have old : ∀ j < i.val, pub.bytes[j]? = some (expectedPrefix j) := by
      intro j fit
      rw [h.prefixOctets length j (Nat.lt_trans fit i.isLt),earlier j fit]
    have bad : pub.bytes[i.val]? ≠ some (expectedPrefix i.val) := by
      rw [h.prefixOctets length i.val i.isLt]
      exact fun yes => wrong (Option.some.inj yes)
    have failed : ¬ publicPrefix pub.bytes := fun yes => bad (yes i.val i.isLt)
    rw [if_neg (show ¬ pub.bytes.length < 4 by omega),prefix_checks_reject i old bad,if_neg failed,List.append_nil,data,List.append_assoc]
  | body enough good shape =>
    have length : 4 ≤ pub.bytes.length := h.count.symm ▸ enough
    have pref :=  (public_prefix_agrees h length).mpr good
    have residue : (pub.bytes.length - 4) % 4 = 1 := h.count.symm ▸ shape
    rw [if_neg (show ¬ pub.bytes.length < 4 by omega),prefix_checks_valid pref,if_pos pref,if_pos residue,List.append_nil,data]
    simp only [List.append_assoc]
  | scan valid =>
    have length : 4 ≤ pub.bytes.length := h.count.symm ▸ valid.1
    have pref :=  (public_prefix_agrees h length).mpr valid.2.1
    have residue : (pub.bytes.length - 4) % 4 ≠ 1 := h.count.symm ▸ valid.2.2
    rw [if_neg (show ¬ pub.bytes.length < 4 by omega),prefix_checks_valid pref,if_pos pref,if_neg residue,data]
    simp only [List.append_assoc]

theorem capacity_public_trace (pub : PublicInputs) (needed : Nat) :
    capacityTrace pub needed =
      pcEvents pub.base [432,434,438,180,184] ++ capacityTestTrace pub.base pub.output pub.capacity ++
        if 24 + needed ≤ pub.capacity then pcEvents pub.base [202,204,208,210] else [] := by
  unfold capacityTrace capacityTestTrace
  by_cases short : pub.capacity < 24
  · have noRoom : ¬ 24 + needed ≤ pub.capacity := by omega
    simp only [short,if_true,noRoom,if_false,List.append_nil,List.append_assoc]
  · simp only [short,if_false,List.append_assoc]

theorem public_body_reject_envelope (pub : PublicInputs) (invalid : ¬ publicEnvelopeValid pub) :
    publicBodyTrace pub = [] := by
  unfold publicEnvelopeValid at invalid
  unfold publicBodyTrace
  rw [if_neg invalid]

theorem public_body_reject_alphabet (pub : PublicInputs) (valid : publicEnvelopeValid pub)
    (invalid : (pub.bytes.drop 4).mapM alphabet = none) :
    publicBodyTrace pub = validationLoopTrace pub.base (pub.data+4#64) (pub.bytes.drop 4) := by
  unfold publicEnvelopeValid at valid
  unfold publicBodyTrace
  rw [if_pos valid,invalid]
  exact List.append_nil _

theorem public_body_reject_pad (pub : PublicInputs) (valid : publicEnvelopeValid pub)
    {digits : List (BitVec 6)} (parsed : (pub.bytes.drop 4).mapM alphabet = some digits)
    (rejected : publicPadAllows pub = false) :
    publicBodyTrace pub = validationLoopTrace pub.base (pub.data+4#64) (pub.bytes.drop 4) ++ publicPadTrace pub := by
  unfold publicEnvelopeValid at valid
  unfold publicBodyTrace
  rw [if_pos valid, parsed]
  simp only [rejected, Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem public_body_reject_capacity (pub : PublicInputs) (valid : publicEnvelopeValid pub)
    {digits : List (BitVec 6)} (parsed : (pub.bytes.drop 4).mapM alphabet = some digits)
    (accepted : publicPadAllows pub = true)
    (short : pub.capacity < 24 + (groups digits).length) :
    publicBodyTrace pub = validationLoopTrace pub.base (pub.data+4#64) (pub.bytes.drop 4) ++
      publicPadTrace pub ++ pcEvents pub.base [432,434,438,180,184] ++ capacityTestTrace pub.base pub.output pub.capacity := by
  unfold publicEnvelopeValid at valid
  unfold publicBodyTrace
  rw [if_pos valid,parsed]
  dsimp only
  rw [if_pos accepted]
  have notFit : ¬ 24 + (groups digits).length ≤ pub.capacity := by omega
  rw [if_neg notFit,capacity_public_trace,if_neg notFit]
  simp only [List.append_nil,List.append_assoc]

theorem public_body_success (pub : PublicInputs) (valid : publicEnvelopeValid pub)
    {digits : List (BitVec 6)} (parsed : (pub.bytes.drop 4).mapM alphabet = some digits)
    (accepted : publicPadAllows pub = true)
    (room : 24 + (groups digits).length ≤ pub.capacity) :
    publicBodyTrace pub = validationLoopTrace pub.base (pub.data+4#64) (pub.bytes.drop 4) ++
      publicPadTrace pub ++ pcEvents pub.base [432,434,438,180,184] ++ capacityTestTrace pub.base pub.output pub.capacity ++
      pcEvents pub.base [202,204,208,210] ++
      decodeStreamTrace pub.base (pub.data+4#64) (pub.output+24#64) 0 digits ++ publicationTrace pub := by
  unfold publicEnvelopeValid at valid
  unfold publicBodyTrace
  rw [if_pos valid,parsed]
  dsimp only
  rw [if_pos accepted]
  rw [if_pos room,capacity_public_trace,if_pos room]
  simp only [List.append_assoc]

end Discv5.ENRTextDecode.RISCV64
