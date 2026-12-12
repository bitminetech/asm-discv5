import ImportedProofs.Discv5ChallengeNew.X86_64.Writes

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem endpoint_memory (v : Cpu) (live : v.ms = none) :
    (executeLinear secondCopy v).mem = v.mem :=
  plain_memory endpointBlock v live

private theorem protocol_memory (v : Cpu) (live : v.ms = none) :
    (executeLinear protocolCopy v).mem = v.mem :=
  plain_memory protocolBlock v live

private theorem find_memory (v : Cpu) (live : v.ms = none) :
    (executeLinear findNode v).mem = v.mem :=
  plain_memory findBlock v live

private theorem store_memory (v : Cpu) (live : v.ms = none) :
    (executeLinear writeSequence v).mem = v.mem :=
  plain_memory sequenceBlock v live

private theorem lookup_memory {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 183) :
    (lookupSequence v).mem = v.mem := by
  have member : wrapperCode s ∈ codeRegions s sha := by simp [codeRegions, wrapperCode]
  have land := caller_region_contains_offset _ (entry.codeValid _ member)
    192 (by decide : 192 < extent)
  have canonical := entry.canonicalBytes _ (.inl (shared_code member land))
  have target : X86.canonical (v.rip + 9#64) = true := by
    rw [phase.pc, BitVec.add_assoc]
    exact canonical
  exact (lookup_arguments v phase.live target).2.2.1

theorem KeepsExcept.mono {areas total : List Region} {before after : Mem}
    (first : KeepsExcept areas before after) (subset : ∀ p, InRegions areas p → InRegions total p) :
    KeepsExcept total before after := fun p h => first p (fun inside => h (subset p inside))

def scopedSlot (s : Cpu) (off width : Nat) : Region := part (writtenSlot s) off width

theorem slotOutside {s : Cpu} {sha d a} (entry : Entry s sha d a)
    {i off width : Nat} (inside : i < 135) (fit : off + width ≤ 135)
    (away : i < off ∨ off + width ≤ i) :
    ¬(scopedSlot s off width).Contains (challenge s + BitVec.ofNat 64 i) := by
  have pos := entry.slotValid
  have pos' : (challenge s).toNat + 136 ≤ 2 ^ 64 := pos
  have eqI : (challenge s + BitVec.ofNat 64 i).toNat = (challenge s).toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have eqOff : (challenge s + BitVec.ofNat 64 off).toNat = (challenge s).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  intro hit
  change (challenge s + BitVec.ofNat 64 off).toNat ≤ (challenge s + BitVec.ofNat 64 i).toNat ∧
    (challenge s + BitVec.ofNat 64 i).toNat < (challenge s + BitVec.ofNat 64 off).toNat + width at hit
  rw [eqI, eqOff] at hit
  omega

theorem slotAt {s : Cpu} {sha d a} (entry : Entry s sha d a) {i : Nat} (inside : i < 135) :
    (slotLoan s).Contains (challenge s + BitVec.ofNat 64 i) :=
  caller_region_contains_offset _ entry.slotValid i (by change i < 136; omega)

theorem noStackAtSlot {s : Cpu} {sha d a} (entry : Entry s sha d a) {i : Nat} (inside : i < 135) :
    ¬(stackBytes s).Contains (challenge s + BitVec.ofNat 64 i) :=
  fun h => entry.stackSlot _ ⟨h, slotAt entry inside⟩

theorem noCountAtSlot {s : Cpu} {sha d a} (entry : Entry s sha d a) {i : Nat} (inside : i < 135) :
    ¬(counterBytes s).Contains (challenge s + BitVec.ofNat 64 i) :=
  fun h => entry.slotCounter _ ⟨slotAt entry inside, h⟩

theorem Execution.memory_path {s t : Cpu} {sha d a} (entry : Entry s sha d a) (run : Execution s sha d a t) :
    KeepsExcept [callSlot s, CopySite.endpoint.destination s] run.sender.mem run.endpoint.mem ∧
    KeepsExcept [timestampBytes s, callSlot s, randomStack s, counterBytes s, DrawSite.iv.destination s]
      run.endpoint.mem run.iv.mem ∧
    KeepsExcept [callSlot s, CopySite.protocol.destination s] run.iv.mem run.protocol.mem ∧
    KeepsExcept (headerWrites s ++ [callSlot s, CopySite.nonce.destination s]) run.protocol.mem run.nonce.mem ∧
    KeepsExcept (authWrites s ++ [callSlot s, randomStack s, counterBytes s, DrawSite.idNonce.destination s])
      run.nonce.mem run.idNonce.mem ∧
    KeepsExcept [callSlot s, X86_64.findStack s] run.idNonce.mem run.found.mem ∧
    KeepsExcept [callSlot s, sequenceBytes s] run.found.mem run.stored.mem := by
  have endpoint := (enter_write entry (endpoint_arguments run.senderPlacement.live run.senderWork).1.stack
    (copyBase s.rip)).append (copy_write entry run.endpointCall run.endpointRun)
  have iv := (enter_write entry (draw_arguments_with_work run.endpointPlacement.live run.endpointWork).1.stack
    (randomBase s.rip)).append (draw_write entry run.ivCall run.ivRun)
  have protocol := (enter_write entry (protocol_arguments run.ivPlacement.live run.ivWork run.ivPlacement.pc).1.stack
    (copyBase s.rip)).append (copy_write entry run.protocolCall run.protocolRun)
  have nonce := (enter_write entry (nonce_arguments run.protocolPlacement.live run.protocolWork run.protocolEnd).1.stack
    (copyBase s.rip)).append (copy_write entry run.nonceCall run.nonceRun)
  have idNonce := (enter_write entry (idNonce_arguments run.noncePlacement.live run.nonceWork run.nonceEnd).1.stack
    (randomBase s.rip)).append (draw_write entry run.idNonceCall run.idNonceRun)
  have found := (enter_write entry (find_arguments run.idNoncePlacement.live run.idNonceWork).1.stack
    (nodeFindBase s.rip)).append (find_write entry run.findCall run.findRun)
  obtain ⟨sp, bp⟩ := lookup_stack_and_bp entry run.findPlacement
  obtain ⟨_, storeSP, _⟩ := sequence_arguments (by
    obtain ⟨_, place, _⟩ := lookup_replay entry run.findPlacement (find_result entry run.findCall run.findRun).2
    exact place.live) (bp.trans run.foundBP)
  have store := (enter_write entry (storeSP.trans (sp.trans run.findStack))
    (storeBase s.rip)).append (store_write entry run.storeCall run.storeRun)
  have lookupLive : (lookupSequence run.found).ms = none := by
    obtain ⟨_, place, _⟩ := lookup_replay entry run.findPlacement (find_result entry run.findCall run.findRun).2
    exact place.live
  exact ⟨endpoint_memory _ run.senderPlacement.live ▸ endpoint,
    (clock_write entry run.endpointPlacement run.endpointWork).append iv,
    protocol_memory _ run.ivPlacement.live ▸ protocol,
    (header_write entry run.protocolPlacement.live run.protocolEnd).append nonce,
    (auth_write entry run.noncePlacement.live run.nonceEnd).append idNonce,
    find_memory _ run.idNoncePlacement.live ▸ found,
    lookup_memory entry run.findPlacement ▸ store_memory _ lookupLive ▸ store⟩

theorem callOutsideSlot {s : Cpu} {sha d a} (entry : Entry s sha d a) {i : Nat} (inside : i < 135) :
    ¬(callSlot s).Contains (challenge s + BitVec.ofNat 64 i) :=
  fun h => noStackAtSlot entry inside (call_slot_within entry h)

theorem randomOutsideSlot {s : Cpu} {sha d a} (entry : Entry s sha d a) {i : Nat} (inside : i < 135) :
    ¬(randomStack s).Contains (challenge s + BitVec.ofNat 64 i) :=
  fun h => noStackAtSlot entry inside (random_stack_in h)

theorem findOutsideSlot {s : Cpu} {sha d a} (entry : Entry s sha d a) {i : Nat} (inside : i < 135) :
    ¬(findStack s).Contains (challenge s + BitVec.ofNat 64 i) :=
  fun h => noStackAtSlot entry inside (find_stack_within entry h)

def LaterPreserves (s : Cpu) (finish start : Mem) (off : Nat) : Prop :=
  ∀ i < off, finish.read (challenge s + BitVec.ofNat 64 i) = start.read (challenge s + BitVec.ofNat 64 i)

theorem Execution.ordered_preservation {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) :
    LaterPreserves s t.mem run.sender.mem 32 ∧
    LaterPreserves s t.mem run.endpoint.mem 64 ∧
    LaterPreserves s t.mem run.iv.mem 88 ∧
    LaterPreserves s t.mem run.protocol.mem 94 ∧
    LaterPreserves s t.mem run.nonce.mem 109 ∧
    LaterPreserves s t.mem run.idNonce.mem 127 ∧
    LaterPreserves s t.mem run.found.mem 127 := by
  obtain ⟨endpoint, iv, protocol, nonce, idNonce, found, write⟩ := run.memory_path entry
  have outside {i off width : Nat} (inside : i < off) (fit : off + width ≤ 135) :
      ¬(part (writtenSlot s) off width).Contains (challenge s + BitVec.ofNat 64 i) :=
    slotOutside entry (by omega) fit (.inl inside)
  have writeKeeps : LaterPreserves s t.mem run.found.mem 127 := by
    intro i h
    rw [run.finalMemory]
    apply write
    simpa [InRegions] using And.intro (callOutsideSlot entry (by omega : i < 135))
      (outside (width := 8) h (by decide))
  have foundKeeps : LaterPreserves s t.mem run.idNonce.mem 127 := by
    intro i h
    refine (writeKeeps i h).trans (found _ ?_)
    simpa [InRegions] using And.intro (callOutsideSlot entry (by omega : i < 135))
      (findOutsideSlot entry (by omega : i < 135))
  have idKeeps : LaterPreserves s t.mem run.nonce.mem 109 := by
    intro i h
    refine (foundKeeps i (by omega)).trans (idNonce _ ?_)
    simpa [authWrites, InRegions] using
      (show ¬(part (writtenSlot s) 109 1).Contains (challenge s + BitVec.ofNat 64 i) ∧
        ¬(part (writtenSlot s) 110 1).Contains (challenge s + BitVec.ofNat 64 i) ∧ ¬(callSlot s).Contains (challenge s + BitVec.ofNat 64 i) ∧
        ¬(randomStack s).Contains (challenge s + BitVec.ofNat 64 i) ∧ ¬(counterBytes s).Contains (challenge s + BitVec.ofNat 64 i) ∧
        ¬(DrawSite.idNonce.destination s).Contains (challenge s + BitVec.ofNat 64 i) from
      ⟨outside h (by decide), outside (by omega : i < 110) (by decide),
        callOutsideSlot entry (by omega), randomOutsideSlot entry (by omega), noCountAtSlot entry (by omega),
        outside (by omega : i < 111) (by decide)⟩)
  have nonceKeeps : LaterPreserves s t.mem run.protocol.mem 94 := by
    intro i h
    refine (idKeeps i (by omega)).trans (nonce _ ?_)
    simpa [headerWrites, InRegions] using
      (show ¬(part (writtenSlot s) 94 1).Contains (challenge s + BitVec.ofNat 64 i) ∧
        ¬(part (writtenSlot s) 95 1).Contains (challenge s + BitVec.ofNat 64 i) ∧ ¬(part (writtenSlot s) 96 1).Contains (challenge s + BitVec.ofNat 64 i) ∧
        ¬(callSlot s).Contains (challenge s + BitVec.ofNat 64 i) ∧ ¬(CopySite.nonce.destination s).Contains (challenge s + BitVec.ofNat 64 i) from
      ⟨outside h (by decide), outside (by omega : i < 95) (by decide),
        outside (by omega : i < 96) (by decide), callOutsideSlot entry (by omega),
        outside (width := 12) (by omega : i < 97) (by decide)⟩)
  have protocolKeeps : LaterPreserves s t.mem run.iv.mem 88 := by
    intro i h
    refine (nonceKeeps i (by omega)).trans (protocol _ ?_)
    simpa [InRegions] using And.intro (callOutsideSlot entry (by omega : i < 135))
      (outside (width := 6) h (by decide))
  have ivKeeps : LaterPreserves s t.mem run.endpoint.mem 64 := by
    intro i h
    refine (protocolKeeps i (by omega)).trans (iv _ ?_)
    simpa [InRegions] using (show ¬(timestampBytes s).Contains (challenge s + BitVec.ofNat 64 i) ∧ ¬(callSlot s).Contains (challenge s + BitVec.ofNat 64 i) ∧
        ¬(randomStack s).Contains (challenge s + BitVec.ofNat 64 i) ∧ ¬(counterBytes s).Contains (challenge s + BitVec.ofNat 64 i) ∧ ¬(DrawSite.iv.destination s).Contains (challenge s + BitVec.ofNat 64 i) from
      ⟨outside h (by decide), callOutsideSlot entry (by omega), randomOutsideSlot entry (by omega),
        noCountAtSlot entry (by omega), outside (by omega : i < 72) (by decide)⟩)
  have endpointKeeps : LaterPreserves s t.mem run.sender.mem 32 := by
    intro i h
    refine (ivKeeps i (by omega)).trans (endpoint _ ?_)
    simpa [InRegions] using And.intro (callOutsideSlot entry (by omega : i < 135))
      (outside (width := 32) h (by decide))
  exact ⟨endpointKeeps, ivKeeps, protocolKeeps, nonceKeeps, idKeeps, foundKeeps, writeKeeps⟩

end Discv5.ChallengeNew.X86_64
