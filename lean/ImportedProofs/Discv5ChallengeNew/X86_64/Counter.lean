import ImportedProofs.Discv5ChallengeNew.X86_64.ExecutionMemory

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem save_word_outside {s : Cpu} {sha d a} (entry : Entry s sha d a)
    (m : Mem) (n : Nat) (value : Val) (first : 1 ≤ n) (last : n ≤ 6) :
    KeepsExcept [stackBytes s] m (m.writeSize .q (s.regs.rsp - BitVec.ofNat 64 (8 * n)) value) := by
  have valid := (save_region entry first last).1
  refine (word_write_frame _ _ 8 _ .q rfl valid).mono ?_
  rintro p ⟨r, listed, into⟩
  obtain rfl := List.mem_singleton.mp listed
  have floor := entry.frameAvailable
  have le : (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64)]
    omega
  have floor' : (728#64 : Val).toNat ≤ s.regs.rsp.toNat := by simpa using floor
  refine ⟨stackBytes s, by simp, ?_⟩
  change (s.regs.rsp - 728#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 728#64).toNat + 728
  change (s.regs.rsp - BitVec.ofNat 64 (8 * n)).toNat ≤ p.toNat ∧
    p.toNat < (s.regs.rsp - BitVec.ofNat 64 (8 * n)).toNat + 8 at into
  rw [BitVec.toNat_sub_of_le floor']
  rw [BitVec.toNat_sub_of_le le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64)] at into
  change s.regs.rsp.toNat - 728 ≤ p.toNat ∧ p.toNat < s.regs.rsp.toNat - 728 + 728
  omega

theorem prologue_writes {s : Cpu} {sha d a} (entry : Entry s sha d a) :
    KeepsExcept [stackBytes s] s.mem (executeLinear prologue s).mem := by
  rw [(prologue_state s entry.live).2.2.2.2.1]
  intro p outside
  unfold pushSaves
  let m1 := s.mem.writeSize .q (s.regs.rsp - 8#64) s.regs.rbx
  let m2 := m1.writeSize .q (s.regs.rsp - 16#64) s.regs.rbp
  let m3 := m2.writeSize .q (s.regs.rsp - 24#64) s.regs.r12
  let m4 := m3.writeSize .q (s.regs.rsp - 32#64) s.regs.r13
  let m5 := m4.writeSize .q (s.regs.rsp - 40#64) s.regs.r14
  exact ((save_word_outside entry m5 6 s.regs.r15 (by decide) (by decide) p outside).trans
    (save_word_outside entry m4 5 s.regs.r14 (by decide) (by decide) p outside)).trans
    (((save_word_outside entry m3 4 s.regs.r13 (by decide) (by decide) p outside).trans
      (save_word_outside entry m2 3 s.regs.r12 (by decide) (by decide) p outside)).trans
      ((save_word_outside entry m1 2 s.regs.rbp (by decide) (by decide) p outside).trans
        (save_word_outside entry s.mem 1 s.regs.rbx (by decide) (by decide) p outside)))

private theorem count_byte {s : Cpu} {sha d a} (entry : Entry s sha d a) {i : Nat} (inside : i < 8) :
    (counterBytes s).Contains (counterAddress s + BitVec.ofNat 64 i) :=
  caller_region_contains_offset _ entry.counterValid i inside

private theorem count_away_stack {s : Cpu} {sha d a} (entry : Entry s sha d a) {i : Nat} (inside : i < 8) :
    ¬(stackBytes s).Contains (counterAddress s + BitVec.ofNat 64 i) :=
  fun h => entry.stackCounter _ ⟨h, count_byte entry inside⟩

private theorem count_away_call {s : Cpu} {sha d a} (entry : Entry s sha d a) {i : Nat} (inside : i < 8) :
    ¬(callSlot s).Contains (counterAddress s + BitVec.ofNat 64 i) :=
  fun h => count_away_stack entry inside (call_slot_within entry h)

private theorem count_away_slot {s : Cpu} {sha d a} (entry : Entry s sha d a)
    {i off width : Nat} (inside : i < 8) (pos : 0 < width) (fit : off + width ≤ 135) :
    ¬(part (writtenSlot s) off width).Contains (counterAddress s + BitVec.ofNat 64 i) := by
  intro onSlot
  have whole := part_contained (written_slot_valid entry) (by change off < 135; omega) fit onSlot
  have pad : (slotLoan s).Contains (counterAddress s + BitVec.ofNat 64 i) := by
    change (challenge s).toNat ≤ _ ∧ _ < (challenge s).toNat + 135 at whole
    change (challenge s).toNat ≤ _ ∧ _ < (challenge s).toNat + 136
    omega
  exact entry.slotCounter _ ⟨pad, count_byte entry inside⟩

theorem Execution.counters {s t : Cpu} {sha d a} (entry : Entry s sha d a) (run : Execution s sha d a t) :
    (enterChild (executeLinear prepareDraw run.endpoint) (randomBase s.rip)).mem.readSize .q
      (counterAddress s) = (input s).randomCounter ∧
    (enterChild (executeLinear secondDraw run.nonce) (randomBase s.rip)).mem.readSize .q
      (counterAddress s) = (input s).randomCounter + 1#64 ∧
    t.mem.readSize .q (counterAddress s) = (input s).randomCounter + 2#64 := by
  obtain ⟨endpoint, _, protocol, nonce, _, find, store⟩ := run.memory_path entry
  let count := counterAddress s
  have start := prologue_writes entry
  have sender := (enter_write entry (first_work entry).stack (copyBase s.rip)).append
    (copy_write entry run.senderCall run.senderRun)
  have firstCall := (clock_write entry run.endpointPlacement run.endpointWork).append
    (enter_write entry (draw_arguments_with_work run.endpointPlacement.live run.endpointWork).1.stack
      (randomBase s.rip))
  have hStart := start.word count (fun i bound => by simpa [InRegions] using count_away_stack entry bound)
  have hSender := sender.word count (fun i bound => by
    simpa [InRegions] using And.intro (count_away_call entry bound)
      (count_away_slot (off := 0) (width := 32) entry bound (by decide) (by decide)))
  have hEndpoint := endpoint.word count (fun i bound => by
    simpa [InRegions] using And.intro (count_away_call entry bound)
      (count_away_slot (off := 32) (width := 32) entry bound (by decide) (by decide)))
  have hFirst := firstCall.word count (fun i bound => by
    simpa [InRegions] using And.intro (count_away_slot (off := 64) (width := 8) entry bound (by decide) (by decide))
      (count_away_call entry bound))
  have ivInput := ((hFirst.trans hEndpoint).trans hSender).trans hStart
  have ivOutput := (random_result entry run.ivCall run.ivRun).2.1
  have hProtocol := protocol.word count (fun i bound => by
    simpa [InRegions] using And.intro (count_away_call entry bound)
      (count_away_slot (off := 88) (width := 6) entry bound (by decide) (by decide)))
  have hNonce := nonce.word count (fun i bound => by
    simpa [InRegions, headerWrites] using
      ⟨count_away_slot (off := 94) (width := 1) entry bound (by decide) (by decide),
       count_away_slot (off := 95) (width := 1) entry bound (by decide) (by decide),
       count_away_slot (off := 96) (width := 1) entry bound (by decide) (by decide),
       count_away_call entry bound,
       count_away_slot (off := 97) (width := 12) entry bound (by decide) (by decide)⟩)
  have secondCall := (auth_write entry run.noncePlacement.live run.nonceEnd).append
    (enter_write entry (idNonce_arguments run.noncePlacement.live run.nonceWork run.nonceEnd).1.stack
      (randomBase s.rip))
  have hSecond := secondCall.word count (fun i bound => by
    simpa [InRegions, authWrites] using
      ⟨count_away_slot (off := 109) (width := 1) entry bound (by decide) (by decide),
       count_away_slot (off := 110) (width := 1) entry bound (by decide) (by decide),
       count_away_call entry bound⟩)
  have idInput := ((hSecond.trans hNonce).trans hProtocol).trans ivOutput
  rw [ivInput] at idInput
  have idOutput := (random_result entry run.idNonceCall run.idNonceRun).2.1
  rw [idInput, BitVec.add_assoc] at idOutput
  have hFind := find.word count (fun i bound => by
    have clear : ¬(X86_64.findStack s).Contains (counterAddress s + BitVec.ofNat 64 i) :=
      fun h => count_away_stack entry bound (find_stack_within entry h)
    simpa [InRegions] using And.intro (count_away_call entry bound) clear)
  have hStore := store.word count (fun i bound => by
    simpa [InRegions] using And.intro (count_away_call entry bound)
      (count_away_slot (off := 127) (width := 8) entry bound (by decide) (by decide)))
  rw [run.finalMemory]
  exact ⟨ivInput, idInput, (hStore.trans hFind).trans idOutput⟩

end Discv5.ChallengeNew.X86_64
