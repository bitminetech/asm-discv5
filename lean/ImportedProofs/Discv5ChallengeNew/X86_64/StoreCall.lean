import ImportedProofs.Discv5ChallengeNew.X86_64.CopyCall
import Equal.Discv5StoreBEX86_64

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

def storeCode (s : Cpu) : Region := ⟨storeBase s.rip, 31⟩
def sequenceBytes (s : Cpu) : Region := part (writtenSlot s) 127 8

structure StoreCall (s u : Cpu) : Prop where
  frame : Frame s u.mem
  pc : u.rip = storeBase s.rip
  sp : u.regs.rsp = (callSlot s).base
  live : u.ms = none
  destination : u.regs.rdi = (sequenceBytes s).base
  length : u.regs.rdx.toNat = 8
  link : u.mem.readSize .q u.regs.rsp = s.rip + 209#64

theorem Frame.storeLoaded {s : Cpu} {m : Mem} {sha d a}
    (entry : Entry s sha d a) (frame : Frame s m) :
    StoreBE.X86_64.ImageLoaded (storeBase s.rip) m := by
  unfold StoreBE.X86_64.ImageLoaded
  apply Eq.trans _ entry.store
  unfold StoreBE.X86_64.memoryImage
  apply List.map_congr_left
  intro i hit
  have member : storeCode s ∈ codeRegions s sha := by simp [storeCode, codeRegions]
  have fit : i < (storeCode s).bytes := List.mem_range.mp hit
  have resident := caller_region_contains_offset _ (entry.codeValid _ member) i fit
  exact congrArg UInt8.ofBitVec (frame.shared entry (shared_code member resident))

theorem sequence_valid {s : Cpu} {sha d a} (entry : Entry s sha d a) :
    (sequenceBytes s).Valid :=
  part_valid (written_slot_valid entry) (by decide : 127 < 135) (by decide : 127 + 8 ≤ 135)

theorem sequence_written {s : Cpu} {sha d a} (entry : Entry s sha d a)
    {p : Val} (inside : (sequenceBytes s).Contains p) : Written s p :=
  slot_part_written entry (by decide : 0 < 8) (by decide : 127 + 8 ≤ 135) inside

theorem sequence_in_slot {s : Cpu} {sha d a} (entry : Entry s sha d a)
    {p : Val} (inside : (sequenceBytes s).Contains p) : (slotLoan s).Contains p :=
  part_contained entry.slotValid (offset := 127) (length := 8) (by decide : 127 < 136) (by decide : 127 + 8 ≤ 136) inside

theorem StoreCall.output_eq {s u : Cpu} (call : StoreCall s u) :
    StoreBE.X86_64.output u = ⟨(sequenceBytes s).base, 8⟩ := by
  simp [StoreBE.X86_64.output, call.destination, call.length]

theorem store_entry {s u : Cpu} {sha d a} (entry : Entry s sha d a) (call : StoreCall s u) :
    StoreBE.X86_64.Entry (storeBase s.rip) u := by
  have resident : storeCode s ∈ codeRegions s sha := by simp [storeCode, codeRegions]
  have codeValid : (storeCode s).Valid := entry.codeValid _ resident
  have outValid := sequence_valid entry
  have returnValid := call_slot_valid entry
  have outputAt {i : Nat} (bound : i < 8) :=
    caller_region_contains_offset (sequenceBytes s) outValid i bound
  have returnAt {i : Nat} (bound : i < 8) :=
    caller_region_contains_offset (callSlot s) returnValid i bound
  have codeAt {i : Nat} (bound : i < 31) :=
    caller_region_contains_offset (storeCode s) codeValid i bound
  have returned := child_call_continuation entry (by decide : 209 < extent)
  refine ⟨call.frame.storeLoaded entry, call.live, call.pc, ?_, codeValid, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [call.output_eq]
  · rw [call.output_eq]
    exact outValid
  · rw [StoreBE.X86_64.returnSlot, call.sp]
    exact returnValid
  · rw [call.sp]
    have floor := entry.frameAvailable
    change (s.regs.rsp - 64#64).toNat % 16 = 8
    rw [BitVec.toNat_sub_of_le (show (64#64).toNat ≤ s.regs.rsp.toNat by change 64 ≤ _; omega)]
    change (s.regs.rsp.toNat - 64) % 16 = 8
    have align := entry.stackAligned
    omega
  · intro i fit j inside bad
    have inCode := codeAt inside
    have fit : i < 8 := by simpa only [call.output_eq] using fit
    have inOutput := outputAt fit
    rw [call.destination] at bad
    rw [← bad] at inOutput
    exact entry.separated _ (written_exclusive (sequence_written entry inOutput))
      (shared_code resident inCode)
  · intro i fit j inside bad
    have fit : i < 8 := by simpa only [call.output_eq] using fit
    have inOutput := outputAt fit
    have inStack := call_slot_within entry (returnAt inside)
    rw [call.sp, call.destination] at bad
    exact entry.stackSlot _ ⟨inStack, sequence_in_slot entry (bad.symm ▸ inOutput)⟩
  · exact entry.canonicalBytes _ (.inl (shared_code resident (codeAt (by decide : 8 < 31))))
  · exact entry.canonicalBytes _ (.inl (shared_code resident (codeAt (by decide : 30 < 31))))
  · rw [call.link]
    exact entry.canonicalBytes _ (.inl returned.1)
  · rw [call.link]
    have wrapper : wrapperCode s ∈ codeRegions s sha := by simp [wrapperCode, codeRegions]
    have separation : (wrapperCode s).Disjoint (storeCode s) :=
      (List.pairwise_cons.mp entry.codeSeparate).1 _ (by simp [storeCode])
    have land := caller_region_contains_offset (wrapperCode s)
      (entry.codeValid _ wrapper) 209 (by decide : 209 < extent)
    exact fun inCallee => separation _ ⟨land, inCallee⟩

theorem store_result {s u t : Cpu} {sha d a} {events}
    (entry : Entry s sha d a) (call : StoreCall s u)
    (actual : StoreBE.X86_64.Call (storeBase s.rip) u t events) :
    Frame s t.mem ∧
    StoreBE.X86_64.outputBytes t.mem ⟨(sequenceBytes s).base, 8⟩ =
      StoreBE.ethlibEncode u.regs.rsi 8 := by
  have valid := store_entry entry call
  have result := (_root_.X86_64.discv5_store_be.equal.reference _ _ _ _ valid actual)
  have memory := (_root_.X86_64.discv5_store_be.equal.memorySafety _ _ _ _ valid actual).2.2.2
  refine ⟨?_, ?_⟩
  · intro p outside
    apply (memory p ?_).trans (call.frame p outside)
    intro within
    rw [call.output_eq] at within
    exact outside (sequence_written entry within)
  · simpa only [call.output_eq] using result

def storeAccess (o : StoreBE.X86_64.Observation) : AccessEvent where
  reads p := (∃ i < o.width, p = o.fetch + BitVec.ofNat 64 i) ∨
    ∃ a n, o.read = some (a, n) ∧ ∃ i < n, p = a + BitVec.ofNat 64 i
  writes p := o.write = some p
  releases _ := False
  changesProtection _ := False

theorem store_access {s u t : Cpu} {sha d a} {events}
    (entry : Entry s sha d a) (call : StoreCall s u)
    (actual : StoreBE.X86_64.Call (storeBase s.rip) u t events)
    (o : StoreBE.X86_64.Observation) (seen : o ∈ events) : CallAccess (scope s sha) (storeAccess o) := by
  have grant := (_root_.X86_64.discv5_store_be.equal.memorySafety _ _ _ _
    (store_entry entry call) actual)
  have resident : storeCode s ∈ codeRegions s sha := by simp [storeCode, codeRegions]
  refine ⟨?_, ?_, fun _ bad => bad.elim, fun _ bad => bad.elim⟩
  · rintro p (⟨i, bound, rfl⟩ | ⟨addr, len, event, i, bound, rfl⟩)
    · exact .inl (shared_code resident ((grant.1 o seen).2 i bound))
    · have present : (addr, len) ∈ events.filterMap StoreBE.X86_64.Observation.read :=
        List.mem_filterMap.mpr ⟨o, seen, event⟩
      rw [grant.2.1, List.mem_singleton, Prod.mk.injEq] at present
      obtain ⟨rfl, rfl⟩ := present
      rw [call.sp]
      have inside := caller_region_contains_offset (callSlot s) (call_slot_valid entry) i bound
      exact .inr ⟨stackBytes s, by simp, call_slot_within entry inside⟩
  · intro p wrote
    have present : p ∈ events.filterMap StoreBE.X86_64.Observation.write :=
      List.mem_filterMap.mpr ⟨o, seen, wrote⟩
    have within := grant.2.2.1 p present
    rw [call.output_eq] at within
    exact written_exclusive (sequence_written entry within)

end Discv5.ChallengeNew.X86_64
