import ImportedProofs.Discv5ChallengeNew.X86_64.Counter
import Proofs.Discv5StoreBEEthLib

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline
open Discv5.Reseed.X86_64 (read_word_congr)

def slotRead (s t : Cpu) (i : Nat) : BitVec 8 :=
  t.mem.read (challenge s + BitVec.ofNat 64 i)

theorem copy_nth (m : Mem) (base : Val) (n i : Nat) (bound : i < n) :
    (Copy.X86_64.readBytes m base n)[i]! = m.read (base + BitVec.ofNat 64 i) := by
  induction n generalizing i base with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Copy.X86_64.readBytes]
    | succ i =>
      rw [Copy.X86_64.readBytes, List.getElem!_cons_succ, ih _ _ (by omega)]
      rw [show i + 1 = 1 + i by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl

theorem copied_byte {s u t : Cpu} {sha d a} {site : CopySite} {events}
    (entry : Entry s sha d a) (call : CopyCall site s u) (run : Copy.X86_64.Completed u t events)
    {i : Nat} (inside : i < (site.source s).bytes) :
    t.mem.read ((site.destination s).base + BitVec.ofNat 64 i) =
      s.mem.read ((site.source s).base + BitVec.ofNat 64 i) := by
  have data := (copy_result entry call run).2.1
  have byte := congrArg (fun l : List (BitVec 8) => l[i]!) data
  simp only [Copy.reference, copy_nth _ _ _ _ inside] at byte
  exact byte.trans (call.frame.readData entry (site.source_member s) inside)

theorem Execution.time_readback {s t : Cpu} {sha d a} (entry : Entry s sha d a) (run : Execution s sha d a t) :
    t.mem.readSize .q (sentAddress s) = (input s).clock + 1#64 := by
  have later := (run.ordered_preservation entry).2.2.1
  have frame := (enter_write entry (draw_arguments_with_work run.endpointPlacement.live run.endpointWork).1.stack
    (randomBase s.rip)).append (draw_write entry run.ivCall run.ivRun)
  refine (read_word_congr _ _ _ (fun i h => ?_)).trans
    ((frame.word (sentAddress s) (fun i h => ?_)).trans run.sent)
  · have same := later (64 + i) (by omega)
    simpa [sentAddress, BitVec.ofNat_add, ← BitVec.add_assoc] using same
  · have within : 64 + i < 135 := by omega
    have away := callOutsideSlot entry within
    have stack := randomOutsideSlot entry within
    have counter := noCountAtSlot entry within
    have output := slotOutside entry (i := 64 + i) (off := 72) (width := 16)
      within (by decide) (.inl (by omega))
    simp [InRegions, sentAddress, BitVec.ofNat_add, ← BitVec.add_assoc] at away stack counter output ⊢
    exact ⟨away, stack, counter, output⟩

private theorem nth_address (n i : Nat) (b : Val) :
    b + BitVec.ofNat 64 n + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (n + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem Execution.sender_byte {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) (i : Fin 32) :
    slotRead s t i = (input s).sender i := by
  have later := (run.ordered_preservation entry).1 _ i.isLt
  have source := copied_byte entry run.senderCall run.senderRun i.isLt
  exact later.trans (by simpa [input, CopySite.destination, CopySite.offset, part, writtenSlot] using source)

theorem Execution.endpoint_byte {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) (i : Fin 32) :
    slotRead s t (32 + i) = (input s).endpoint i := by
  have later := (run.ordered_preservation entry).2.1 (32 + i.val) (by have := i.isLt; omega)
  have source := copied_byte entry run.endpointCall run.endpointRun i.isLt
  exact later.trans (by simpa [input, CopySite.destination, CopySite.offset, part, writtenSlot,
    BitVec.ofNat_add, ← BitVec.add_assoc] using source)

theorem Execution.iv_byte {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) (i : Nat) (bounded : i < 16) :
    slotRead s t (72 + i) = (Random.Reference.outputByte (input s).randomKey (input s).randomCounter i).toBitVec := by
  have later := (run.ordered_preservation entry).2.2.1 (72 + i) (by omega)
  have source := (random_result entry run.ivCall run.ivRun).2.2 i bounded
  rw [(run.counters entry).1] at source
  exact later.trans (by simpa [DrawSite.destination, DrawSite.offset, part, writtenSlot,
    BitVec.ofNat_add, ← BitVec.add_assoc] using source)

theorem Execution.protocol_byte {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) (i : Fin 6) :
    slotRead s t (88 + i) = Image.protocol[i.val]! := by
  have later := (run.ordered_preservation entry).2.2.2.1 (88 + i.val) (by have := i.isLt; omega)
  have source := copied_byte entry run.protocolCall run.protocolRun i.isLt
  exact later.trans ((by simpa [CopySite.destination, CopySite.offset, part, writtenSlot,
    BitVec.ofNat_add, ← BitVec.add_assoc] using source : _ = _).trans (entry.constant i))

theorem Execution.nonce_byte {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) (i : Fin 12) :
    slotRead s t (97 + i) = (input s).nonce[i.val].toBitVec := by
  have later := (run.ordered_preservation entry).2.2.2.2.1 (97 + i.val) (by have := i.isLt; omega)
  have source := copied_byte entry run.nonceCall run.nonceRun i.isLt
  exact later.trans (by simpa [input, CopySite.destination, CopySite.offset, part, writtenSlot,
    BitVec.ofNat_add, ← BitVec.add_assoc] using source)

theorem Execution.idNonce_byte {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) (i : Nat) (bounded : i < 16) :
    slotRead s t (111 + i) =
      (Random.Reference.outputByte (input s).randomKey ((input s).randomCounter + 1#64) i).toBitVec := by
  have later := (run.ordered_preservation entry).2.2.2.2.2.1 (111 + i) (by omega)
  have source := (random_result entry run.idNonceCall run.idNonceRun).2.2 i bounded
  rw [(run.counters entry).2.1] at source
  exact later.trans (by simpa [DrawSite.destination, DrawSite.offset, part, writtenSlot,
    BitVec.ofNat_add, ← BitVec.add_assoc] using source)

theorem Execution.sequence_byte {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) (i : Nat) (bounded : i < 8) :
    slotRead s t (127 + i) = (StoreBE.encode (knownSequence (input s)) 8)[i]! := by
  obtain ⟨_, placement, _⟩ := lookup_replay entry run.findPlacement (find_result entry run.findCall run.findRun).2
  obtain ⟨_, lookupBP⟩ := lookup_stack_and_bp entry run.findPlacement
  have sequence := (sequence_arguments placement.live (lookupBP.trans run.foundBP)).2.2
  have data := (store_result entry run.storeCall run.storeRun).2
  change StoreBE.X86_64.outputBytes run.stored.mem ⟨(sequenceBytes s).base, 8⟩ =
    StoreBE.ethlibEncode (executeLinear writeSequence (lookupSequence run.found)).regs.rsi 8 at data
  change (executeLinear writeSequence (lookupSequence run.found)).regs.rsi =
    (lookupSequence run.found).regs.rax at sequence
  rw [sequence, run.sequenceValue, StoreBE.ethlibEncode_eq_encode] at data
  have point := congrArg (fun l : List (BitVec 8) => l[i]!) data
  rw [slotRead, run.finalMemory]
  simpa [StoreBE.X86_64.outputBytes, getElem!_pos, bounded, sequenceBytes, part,
    writtenSlot, BitVec.ofNat_add, ← BitVec.add_assoc] using point

end Discv5.ChallengeNew.X86_64
