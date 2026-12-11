import ImportedProofs.Discv5ChallengeNew.ARM64.RandomCall

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)

private abbrev SRegion := Discv5.Baseline.Region

def storeCode (s : State) : Region := ⟨storeBase s.pc, 28⟩
def sequenceLoan (s : State) : Region := regionSlice (slotLoan s) 127 8

structure StoreCall (s v : State) (sequence : Word) : Prop where
  pc : v.pc = storeBase s.pc
  link : v.readReg64 .lr = site s.pc 224
  live : v.status = .Running
  sp : v.sp = s.sp - 96#64
  mem : Frame s v.mem
  pointerArg : v.readReg64 .x0 = (sequenceLoan s).base
  sequenceArg : v.readReg64 .x1 = sequence
  sizeArg : v.readReg64 .x2 = 8#64

theorem StoreCall.output {s v : State} {seq} (call : StoreCall s v seq) :
    StoreBE.ARM64.output v = ⟨(sequenceLoan s).base, 8⟩ := by
  unfold StoreBE.ARM64.output
  rw [call.pointerArg, call.sizeArg]
  rfl

theorem sequence_valid {s : State} {sha calls} (entry : Entry s sha calls) :
    (sequenceLoan s).Valid :=
  regionSlice_valid (slotLoan s) 127 8 entry.slotValid (by change 127 + 8 ≤ 136; decide)

theorem store_loaded {s : State} {m : Memory} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s m) : StoreBE.ARM64.HasImage (storeBase s.pc) m := by
  intro i
  obtain ⟨align, execute, word⟩ := entry.store i
  refine ⟨align, (frame.exec _ _).trans execute, ?_⟩
  apply Eq.trans _ word
  apply read32_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have member : storeCode s ∈ codeRegions s sha := by simp [storeCode, codeRegions]
  apply frame.keepsShared entry
  exact shared_code member (caller_region_contains_offset _ (entry.codeValid _ member)
    (4 * i.val + j.val) (by
      have bound : i.val < 7 := i.isLt
      have := j.isLt
      change 4 * i.val + j.val < 28
      omega))

theorem store_entry {s v : State} {sha calls seq} (entry : Entry s sha calls)
    (call : StoreCall s v seq) : StoreBE.ARM64.Entry (storeBase s.pc) v := by
  have member : storeCode s ∈ codeRegions s sha := by simp [storeCode, codeRegions]
  have codeValid := entry.codeValid _ member
  have ⟨align, exec⟩ := return_grant entry call.mem 224 (by decide) (by decide)
  refine {
    loaded := store_loaded entry call.mem, running := call.live, atEntry := call.pc
    length := by rw [call.output]
    imageFit := codeValid
    outputFit := ?_, writable := ?_, stackAligned := ?_
    linkAligned := call.link ▸ align, linkExecutable := call.link ▸ exec
    returnOutside := ?_
  }
  · rw [call.output]
    exact sequence_valid entry
  · rw [call.output]
    intro i hi
    have wi : (sequenceLoan s).Contains ((sequenceLoan s).base + BitVec.ofNat 64 i) :=
      caller_region_contains_offset _ (sequence_valid entry) i hi
    refine ⟨?_, ?_⟩
    · rw [call.mem.write]
      exact entry.writes _ (written_in_exclusive (slot_in_written entry (by decide : 127+8≤135) wi))
    · intro j hj eq
      apply entry.separated _ (written_in_exclusive (slot_in_written entry (by decide : 127+8≤135) wi))
      rw [eq]
      exact shared_code member (caller_region_contains_offset _ codeValid j hj)
  · rw [call.sp, Discv5.Reseed.ARM64.stack_address s 96 (by have := entry.frameAvailable; omega)]
    have := entry.stackAligned
    omega
  · rw [call.link]
    intro inside
    have own := caller_region_contains_offset (ownCode s)
      (entry.codeValid _ (by simp [ownCode, codeRegions])) 224 (by change 224 < 252; decide)
    have pairwise := entry.codeSeparate
    unfold codeRegions at pairwise
    exact (List.pairwise_cons.mp pairwise).1 (storeCode s)
      (by simp [storeCode]) _ ⟨own, inside⟩

theorem store_advance {s v : State} {sha calls seq} (entry : Entry s sha calls)
    (call : StoreCall s v seq) :
    ∃ t obs, StoreBE.ARM64.Call (storeBase s.pc) v t 43 obs ∧
      t.pc = site s.pc 224 ∧ t.sp = v.sp ∧
      StoreBE.ARM64.keptState t = StoreBE.ARM64.keptState v ∧ Frame s t.mem ∧
      t.mem.readBytes (sequenceLoan s).base 8 = StoreBE.encode seq 8 ∧
      (∀ p, ¬(sequenceLoan s).Contains p → t.mem.cells p = v.mem.cells p) := by
  have ready := store_entry entry call
  let verified := _root_.ARM64.discv5_store_be.equal
  obtain ⟨t, obs, native, _⟩ := (verified.termination _ _ ready).1
  have len : (StoreBE.ARM64.output v).size = 8 := by rw [call.output]
  have result := verified.reference _ _ _ _ _ ready native
  have ⟨keep, sp, pc⟩ := verified.abi _ _ _ _ _ ready native
  have frame := (verified.memorySafety _ _ _ _ _ ready native).2.2
  have perms := (verified.effects _ _ _ _ _ ready native).2.2.2.2.2
  have footprint : ∀ p, ¬(sequenceLoan s).Contains p → t.mem.cells p = v.mem.cells p := by
    simpa only [call.output] using frame
  refine ⟨t, obs, ?_, pc.trans call.link, sp, keep, call.mem.advance ?_ perms, ?_, footprint⟩
  · simpa only [len] using native
  · exact fun p away => footprint p
      (fun h => away (slot_in_written entry (by decide : 127 + 8 ≤ 135) h))
  · rw [call.output, call.sequenceArg, StoreBE.ethlibEncode_eq_encode] at result
    exact result

end Discv5.ChallengeNew.ARM64
