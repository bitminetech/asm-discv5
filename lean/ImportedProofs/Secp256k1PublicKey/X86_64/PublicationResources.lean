import ImportedProofs.Secp256k1PublicKey.X86_64.StackLayout

set_option maxRecDepth 12000

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (counter_frame)
open Crypto.X86_64.FieldReplay (loaded)

structure OutputResources (s : Cpu) (a : Authority) : Prop where
  valid : (outputArea s).Valid
  writable : Writable a (outputArea s)
  stackAway : (fullStack s).Disjoint (outputArea s)
  linkAway : (linkArea s).Disjoint (outputArea s)

theorem tagged_outside {s t : Cpu} {p : Val} (r : (outputArea s).Valid)
    (out : t.regs.get .rbp = s.regs.get .rsi) (outside : ¬ (outputArea s).Contains p) :
    (taggedMemory t).read p = t.mem.read p := by
  have away : p ≠ t.regs.get .rbp := by
    intro atOutput
    apply outside
    rw [atOutput, out]
    have h := caller_region_contains_offset _ r 0 (by decide : 0 < 33)
    simpa [outputArea] using h
  unfold taggedMemory
  change (t.mem.write (t.regs.get .rbp) ((tagValue t).setWidth 8)).read p = _
  exact Mem.read_write_ne _ _ _ _ away

theorem published_outside {s t : Cpu} {p : Val} (r : (outputArea s).Valid)
    (out : t.regs.get .rbp = s.regs.get .rsi) (outside : ¬ (outputArea s).Contains p) :
    (publishedMemory t).read p = t.mem.read p := by
  have keep (mem : Mem) (off : Nat) (fit : off + 8 ≤ 33) (w : Val) :
      (mem.writeSize .q (t.regs.get .rbp + BitVec.ofNat 64 off) w).read p = mem.read p := by
    apply counter_frame
    have extent := regionSlice_valid (outputArea s) off 8 r fit
    have away : ¬ (regionSlice (outputArea s) off 8).Contains p :=
      fun hit => outside (regionSlice_inside _ _ _ r fit p hit)
    simpa only [regionSlice, outputArea, out] using caller_outside_delta _ extent p away
  unfold publishedMemory
  rw [keep _ 25 (by decide), keep _ 17 (by decide), keep _ 9 (by decide), keep _ 1 (by decide)]
  exact tagged_outside r out outside

theorem link_outside_stack {s : Cpu} {a : Authority} (r : StackResources s a)
    {p : Val} (inLink : (linkArea s).Contains p) : ¬ (fullStack s).Contains p := by
  intro inStack
  have under : p.toNat < (s.regs.get .rsp - 1264#64).toNat + 1264 := inStack.2
  have above : (s.regs.get .rsp).toNat ≤ p.toNat := inLink.1
  rw [BitVec.toNat_sub_of_le (by exact r.available)] at under
  change p.toNat < (s.regs.get .rsp).toNat - 1264 + 1264 at under
  have bound := r.available
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem admit_publication {base : Val} {s u t : Cpu} {a : Authority} {d : Nat}
    (entry : EntryResources base s a) (r : StackResources s a) (o : OutputResources s a)
    (p : PreparedInputs s u) (child : ChildResult base u t d)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 344#64)
    (dst : u.regs.get .rbp = s.regs.get .rsi) (image : loaded instructions base t) :
    SuccessReturnAdmission base a s t := by
  have sp := child.stack.trans stack
  have out := child.output.trans dst
  have coord (i : Nat) : t.regs.get .rsp + BitVec.ofNat 64 i =
      (fullStack s).base + BitVec.ofNat 64 (920 + i) := by
    rw [sp, BitVec.ofNat_add]
    unfold fullStack
    bv_omega
  have align := publish_effect t child.live
  have scratch := scratch_slice stack
  have coords := outputs_slice stack
  have scratchValid : (childScratch u).Valid := by
    rw [scratch]
    exact regionSlice_valid _ _ _ r.valid (by change 920 ≤ 1264; decide)
  have coordsValid : (childOutputs u).Valid := by
    rw [coords]
    exact regionSlice_valid _ _ _ r.valid (by change 1208 ≤ 1264; decide)
  refine ⟨image, entry.code, ?_, exit_grants entry (align.stack.trans sp) align.live,
    entry.linkCanonical, ?_, ?_, ?_⟩
  · apply publish_grants child.live
    · intro i _ fit
      rw [coord]
      exact blockRead r.valid r.read (920 + i) (by change _ ≤ 1264; omega)
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := hp
      apply o.writable
      rw [out]
      exact caller_region_contains_offset _ o.valid i (by change i < 33; change i < 1 at hi; omega)
    · intro i fit
      rw [out]
      exact blockWrite o.valid o.writable i fit
  · apply qword_agreement
    intro i hi
    let addr := s.regs.get .rsp + BitVec.ofNat 64 i
    have inLink : (linkArea s).Contains addr := caller_region_contains_offset _ entry.linkValid _ hi
    have away := link_outside_stack r inLink
    refine (published_outside o.valid out (fun hit => o.linkAway addr ⟨inLink, hit⟩)).trans
      ((child.frame scratchValid coordsValid addr ?_ ?_).trans (kept_initial r p away))
    · rw [scratch]
      exact fun hit => away (r.inside (by decide : 0 + 920 ≤ 1264) _ hit)
    · rw [coords]
      exact fun hit => away (r.inside (by decide : 1048 + 160 ≤ 1264) _ hit)
  · intro slot
    apply qword_agreement
    intro i hi
    let addr := savedBase s + BitVec.ofNat 64 (8 * (5 - slot.val)) + BitVec.ofNat 64 i
    have inSave : (savedArea s).Contains addr := by
      unfold addr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ entry.savedValid _
        (by change _ < 48; have := slot.isLt; omega)
    have inSlice : (regionSlice (fullStack s) 1216 48).Contains addr := by
      rwa [← saved_slice]
    refine (published_outside o.valid out (fun hit => o.stackAway addr
      ⟨r.inside (by decide : 1216 + 48 ≤ 1264) _ inSlice, hit⟩)).trans
      ((child.frame scratchValid coordsValid addr ?_ ?_).trans (p.localFrame addr ?_))
    · rw [scratch]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ r.valid (by decide) (by change 1264 ≤ 1264; decide)
        _ ⟨hit, inSlice⟩
    · rw [coords]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ r.valid (by decide) (by change 1264 ≤ 1264; decide)
        _ ⟨hit, inSlice⟩
    · rw [local_slice]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ r.valid (by decide) (by change 1264 ≤ 1264; decide)
        _ ⟨hit, inSlice⟩
  · apply limbs_agreement
    intro i hi
    apply tagged_outside o.valid out
    intro hit
    apply o.stackAway _ ⟨?_, hit⟩
    rw [coord 224, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ r.valid _ (by change _ < 1264; omega)

end Discv5.Imported.Secp256k1PublicKey.X86_64
