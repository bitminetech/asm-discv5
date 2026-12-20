import Proofs.Discv5SetEndpointRISCV64IPv4Port
import Equal.Discv5StoreBERISCV64

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem store_kept {s t : Machine} (h : Discv5.StoreBE.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_,h.tags,h.effects,h.counter,h.choice⟩
  intro r unchanged
  exact h.protectedRegisters r (by cases r <;> first | rfl | contradiction)

theorem store_code_inside {base a : Address}
    (inside : (Discv5.StoreBE.RISCV64.codeRegion (storeBEPC base)).Contains a) : Text base a := by
  exact ⟨storeCode base,by simp [codeRegions],by simpa [storeCode,Discv5.StoreBE.RISCV64.codeRegion,Discv5.StoreBE.RISCV64.imageBytes,Discv5.StoreBE.Image.riscv64] using inside⟩

theorem store_boundary {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u)
    (outInside : ∀ a, (Discv5.StoreBE.RISCV64.output u).Contains a → (stack s).Contains a) :
    Discv5.StoreBE.RISCV64.LinuxBoundary (storePlacement p) u
      (Discv5.StoreBE.RISCV64.codeRegion (storeBEPC base)) (Discv5.StoreBE.RISCV64.output u) := by
  refine ⟨(frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t kept
    have profile := entry.platform.profile t (frame.stable.1.trans (store_kept kept))
    exact ⟨profile.1,profile.2.1⟩
  · intro t kept metadata a n size span
    have stable : Stable p s t := ⟨frame.stable.1.trans (store_kept kept),frame.stable.2.trans metadata⟩
    have h := entry.platform.fetch t stable a n size (fun i hi => store_code_inside (span i hi))
    have same : mappedBytes (view p t) a n = mappedBytes (Discv5.StoreBE.RISCV64.codeView (storePlacement p) t) a n := by
      apply mappedBytes_congr_at
      intro i hi
      rfl
    exact ⟨h.1, by rw [← same]; exact h.2⟩
  · intro t kept metadata a inside
    have stable : Stable p s t := ⟨frame.stable.1.trans (store_kept kept),frame.stable.2.trans metadata⟩
    exact entry.platform.writeByte t stable a ⟨stack s,by simp [writeRegions],outInside a inside⟩
  · intro a inside
    exact (entry.platform.execGrant a (store_code_inside inside)).1
  · intro a inside
    exact (entry.platform.writeGrant a ⟨stack s,by simp [writeRegions],outInside a inside⟩).1
  · intro a inside
    exact (entry.platform.execGrant a (store_code_inside inside)).2
  · intro a inside
    exact (entry.platform.writeGrant a ⟨stack s,by simp [writeRegions],outInside a inside⟩).2
  · intro a b code out
    exact (entry.platform.codeSeparate b a ⟨stack s,by simp [writeRegions],outInside b out⟩ (store_code_inside code)).symm
  · intro a b ao bo eq
    by_cases same : a = b
    · exact same
    · exact False.elim (entry.platform.backingSeparate a b same ⟨stack s,by simp [writeRegions],outInside a ao⟩
        (.inr ⟨stack s,by simp [writeRegions],outInside b bo⟩) eq)

theorem port_width_nat {p : Placement} {s : Machine} :
    (portWidth p s).toNat = if (port p s).toNat < 256 then 1 else 2 := by
  unfold portWidth
  split <;> rfl

theorem store_output_inside {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (pointer : u.regs.get? .x10 = some ((localStack s).base + 112#64))
    (length : u.regs.get? .x12 = some (portWidth p s)) :
    (Discv5.StoreBE.RISCV64.output u).Valid ∧ (Discv5.StoreBE.RISCV64.output u).size ≤ 8 ∧
      ∀ a, (Discv5.StoreBE.RISCV64.output u).Contains a → (stack s).Contains a := by
  have width : (portWidth p s).toNat ≤ 2 := by rw [port_width_nat]; split <;> omega
  have localValid := local_stack_valid entry
  change (localStack s).base.toNat + 128 ≤ 2^64 at localValid
  have tempNat : ((localStack s).base + 112#64).toNat = (localStack s).base.toNat + 112 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (localStack s).base.toNat + 112 < 2^64)]
  have outEq : Discv5.StoreBE.RISCV64.output u = ⟨(localStack s).base + 112#64,(portWidth p s).toNat⟩ := by
    simp [Discv5.StoreBE.RISCV64.output,Discv5.StoreBE.RISCV64.pointer,Discv5.StoreBE.RISCV64.count,pointer,length]
  rw [outEq]
  refine ⟨?_,by simpa using (show (portWidth p s).toNat ≤ 8 by omega),?_⟩
  · change ((localStack s).base + 112#64).toNat + (portWidth p s).toNat ≤ 2^64
    rw [tempNat]; omega
  · intro a inside
    apply local_stack_inside entry
    change ((localStack s).base + 112#64).toNat ≤ a.toNat ∧
      a.toNat < ((localStack s).base + 112#64).toNat + (portWidth p s).toNat at inside
    change (localStack s).base.toNat ≤ a.toNat ∧ a.toNat < (localStack s).base.toNat + 128
    rw [tempNat] at inside
    omega

theorem store_code_geometry {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (Discv5.StoreBE.RISCV64.codeRegion (storeBEPC base)).Valid ∧ (storeBEPC base).toNat % 4 = 0 := by
  have nat : (storeBEPC base).toNat = base.toNat - 4816 := by
    unfold storeBEPC
    exact BitVec.toNat_sub_of_le (show (4816#64).toNat ≤ base.toNat by
      have low := entry.below; simp only [BitVec.toNat_ofNat] at *; omega)
  constructor
  · simpa [storeCode,Discv5.StoreBE.RISCV64.codeRegion,Discv5.StoreBE.RISCV64.imageBytes,
      Discv5.StoreBE.Image.riscv64] using entry.textValid (storeCode base) (by simp [codeRegions])
  · rw [nat]
    have low := entry.below
    have aligned := entry.alignment
    omega

theorem store_return_geometry {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Sail.BitVec.access (resumePC base 150) 0 = 0#1 ∧ p.executable (resumePC base 150) ∧
      ¬(Discv5.StoreBE.RISCV64.codeRegion (storeBEPC base)).Contains (resumePC base 150) := by
  have valid := entry.textValid (callerCode base) (by simp [codeRegions])
  change base.toNat + 204 ≤ 2^64 at valid
  have atNat : (resumePC base 150).toNat = base.toNat + 154 := by
    simp only [resumePC,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : base.toNat + 154 < 2^64)]
  have inside : Text base (resumePC base 150) := by
    refine ⟨callerCode base,by simp [codeRegions],?_⟩
    change base.toNat ≤ (resumePC base 150).toNat ∧ (resumePC base 150).toNat < base.toNat + 204
    rw [atNat]
    omega
  refine ⟨?_,(entry.platform.execGrant _ inside).1,?_⟩
  · apply halfword_aligned_of_toNat
    rw [atNat]; have aligned := entry.alignment; omega
  · intro hit
    change (storeBEPC base).toNat ≤ (resumePC base 150).toNat ∧
      (resumePC base 150).toNat < (storeBEPC base).toNat + 24 at hit
    have nat : (storeBEPC base).toNat = base.toNat - 4816 := by
      unfold storeBEPC
      exact BitVec.toNat_sub_of_le (show (4816#64).toNat ≤ base.toNat by
        have low := entry.below; simp only [BitVec.toNat_ofNat] at *; omega)
    rw [nat,atNat] at hit
    have low := entry.below
    omega

theorem ipv4_store_entry {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u)
    (pc : u.regs.get? .PC = some (storeBEPC base)) (ret : u.regs.get? .x1 = some (resumePC base 150))
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (pointer : u.regs.get? .x10 = some ((localStack s).base + 112#64))
    (value : u.regs.get? .x11 = some (port p s)) (length : u.regs.get? .x12 = some (portWidth p s)) :
    Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) u := by
  have output := store_output_inside entry pointer length
  have code := store_code_geometry entry
  have retGeo := store_return_geometry entry
  have linkEq : Discv5.StoreBE.RISCV64.link u = resumePC base 150 := by simp [Discv5.StoreBE.RISCV64.link,ret]
  refine {
    loaded := ?_
    atEntry := pc
    outputRegister := ?_
    valueRegister := ?_
    lengthRegister := ?_
    linkRegister := ?_
    length := output.2.1
    imageFit := code.1
    outputFit := output.1
    virtualDisjoint := ?_
    codeAligned := code.2
    stack := ?_
    linkAligned := ?_
    linkExecutable := ?_
    returnOutside := ?_
    ram := store_boundary entry frame output.2.2 }
  · intro i
    have fit := i.isLt
    have valid := code.1
    have inside : Text base (storeBEPC base + BitVec.ofNat 64 i.val) := by
      apply store_code_inside
      exact offset_in_region valid (by simpa [Discv5.StoreBE.RISCV64.codeRegion,Discv5.StoreBE.RISCV64.imageBytes,
        Discv5.StoreBE.Image.riscv64] using fit)
    have unchanged := code_unchanged entry frame inside
    have initial := entry.storeLoaded i.val (by simpa using fit)
    change (view p u).byteAt _ = _
    rw [unchanged]
    simpa [getElem!_pos,fit] using initial
  · simp [Discv5.StoreBE.RISCV64.pointer,pointer]
  · simp [Discv5.StoreBE.RISCV64.inputValue,value]
  · simp [Discv5.StoreBE.RISCV64.count,length]
  · simp [Discv5.StoreBE.RISCV64.link,ret]
  · intro a codeHit outputHit
    exact entry.stackApart (storeCode base) (by simp [codeRegions]) a (output.2.2 a outputHit)
      (by simpa [storeCode,Discv5.StoreBE.RISCV64.codeRegion,Discv5.StoreBE.RISCV64.imageBytes,
        Discv5.StoreBE.Image.riscv64] using codeHit)
  · refine ⟨_,sp,?_⟩
    rw [local_stack_nat entry]
    have low := entry.stackBelow
    have aligned := entry.stackAligned
    omega
  · simpa [linkEq] using retGeo.1
  · simpa [linkEq] using retGeo.2.1
  · simpa [linkEq] using retGeo.2.2

theorem ipv4_store_call {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u)
    (pc : u.regs.get? .PC = some (storeBEPC base)) (ret : u.regs.get? .x1 = some (resumePC base 150))
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (pointer : u.regs.get? .x10 = some ((localStack s).base + 112#64))
    (value : u.regs.get? .x11 = some (port p s)) (length : u.regs.get? .x12 = some (portWidth p s)) :
    ∃ t trace, Replay p base (Discv5.LogDistance.RISCV64.link s) u (trace.map Event.storeBE) t ∧
      Discv5.StoreBE.RISCV64.Call (storeBEPC base) u t trace ∧ Frame p s t ∧
      Discv5.StoreBE.RISCV64.Kept u t ∧ t.regs.get? .PC = some (resumePC base 150) ∧
      t.regs.get? .x2 = u.regs.get? .x2 ∧ trace.length = 6 * (Discv5.StoreBE.RISCV64.output u).size + 3 ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p u).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output u).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer u + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue u)
            (Discv5.StoreBE.RISCV64.output u).size)[i.val]'(by simp [i.isLt])) := by
  have ready := ipv4_store_entry entry frame pc ret sp pointer value length
  have out := store_output_inside entry pointer length
  obtain ⟨⟨t,trace,call,count⟩,_⟩ := _root_.RISCV64.discv5_store_be.equal.termination (storePlacement p) (storeBEPC base) u ready
  obtain ⟨kept,stackEq,pcReturn⟩ := _root_.RISCV64.discv5_store_be.equal.abi (storePlacement p) (storeBEPC base) u t trace ready call
  obtain ⟨_,_,outside,metadata⟩ := _root_.RISCV64.discv5_store_be.equal.memorySafety (storePlacement p) (storeBEPC base) u t trace ready call
  have next : Frame p s t := by
    refine ⟨⟨frame.stable.1.trans (store_kept kept),frame.stable.2.trans metadata⟩,?_,
      frame.present.trans (.store ready call)⟩
    intro phys excluded
    have childOutside : ¬Discv5.StoreBE.RISCV64.outputBacking (storePlacement p) u phys.toNat := by
      intro owns
      obtain ⟨i,fit,eq⟩ := owns
      have inside : (Discv5.StoreBE.RISCV64.output u).Contains
          (Discv5.StoreBE.RISCV64.pointer u + BitVec.ofNat 64 i) := by
        exact offset_in_region ready.outputFit fit
      exact excluded ⟨_,⟨stack s,by simp [writeRegions],out.2.2 _ inside⟩,BitVec.eq_of_toNat_eq eq⟩
    exact (outside phys.toNat childOutside).trans (frame.outside phys excluded)
  have linkEq : Discv5.StoreBE.RISCV64.link u = resumePC base 150 := by simp [Discv5.StoreBE.RISCV64.link,ret]
  have returned : t.regs.get? .PC = some (resumePC base 150) := by simpa [linkEq] using pcReturn
  have inside : storeBEPC base ≠ Discv5.LogDistance.RISCV64.link s := by
    intro same
    apply entry.linkOutside
    refine ⟨storeCode base,by simp [codeRegions],?_⟩
    rw [← same]
    change (storeBEPC base).toNat ≤ (storeBEPC base).toNat ∧
      (storeBEPC base).toNat < (storeBEPC base).toNat + Discv5.StoreBE.RISCV64.imageBytes.length
    have len : Discv5.StoreBE.RISCV64.imageBytes.length = 24 := by decide +kernel
    rw [len]; omega
  have tableSame : ∀ a, (table s).Contains a → (view p t).byteAt a = (view p u).byteAt a := by
    intro a tableHit
    have noWrite : ¬Discv5.StoreBE.RISCV64.outputBacking (storePlacement p) u (p.physical a).toNat := by
      intro owns
      obtain ⟨i,fit,eq⟩ := owns
      let target := Discv5.StoreBE.RISCV64.pointer u + BitVec.ofNat 64 i
      have inOutput : (Discv5.StoreBE.RISCV64.output u).Contains target := offset_in_region ready.outputFit fit
      have inStack := out.2.2 target inOutput
      have distinct : target ≠ a := by
        intro same
        subst a
        exact entry.stackApart (table s) (by simp) target inStack tableHit
      have apart := entry.platform.backingSeparate target a distinct
        ⟨stack s,by simp [writeRegions],inStack⟩ (.inr ⟨table s,by simp [writeRegions],tableHit⟩)
      exact apart (BitVec.eq_of_toNat_eq eq.symm)
    exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (outside (p.physical a).toNat noWrite)
  refine ⟨t,trace,?_,call,next,kept,returned,stackEq,count,tableSame,?_⟩
  · simpa using (Replay.storeBE pc inside ret ready call returned (Replay.done t))
  · exact _root_.RISCV64.discv5_store_be.equal.reference (storePlacement p) (storeBEPC base) u t trace ready call

theorem store_saved_present {s t : Machine} (present : SavedPresent s)
    (kept : Discv5.StoreBE.RISCV64.Kept s t) : SavedPresent t := by
  intro i fit
  obtain ⟨value,known⟩ := present i fit
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Discv5.Bucket.RISCV64.savedGpr] at known ⊢ <;>
    first
    | exact ⟨value,(kept.protectedRegisters .x1 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x8 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x9 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x18 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x19 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x20 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x21 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x22 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x23 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x24 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x25 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x26 rfl).trans known⟩
    | exact ⟨value,(kept.protectedRegisters .x27 rfl).trans known⟩

theorem store_spill_preserved {p : Placement} {s u t : Machine} {base : Address}
    {trace : List Discv5.StoreBE.RISCV64.Access} (entry : Entry p s base)
    (pointer : u.regs.get? .x10 = some ((localStack s).base + 112#64))
    (length : u.regs.get? .x12 = some (portWidth p s))
    (ready : Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) u)
    (done : Discv5.StoreBE.RISCV64.Call (storeBEPC base) u t trace)
    (intact : SpillIntact p s u) : SpillIntact p s t := by
  intro i fi j fj
  let addr := spillSlot s i + BitVec.ofNat 64 j
  have valid := local_stack_valid entry
  change (localStack s).base.toNat + 128 ≤ 2^64 at valid
  have addrNat : addr.toNat = (localStack s).base.toNat + (8 * i + j) := by
    change (((localStack s).base + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 j).toNat = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i + j < 2^64 by omega),
      Nat.mod_eq_of_lt (show (localStack s).base.toNat + (8 * i + j) < 2^64 by omega)]
  have own : Writable s addr := ⟨stack s,by simp [writeRegions],local_stack_inside entry (spill_local entry i j fi fj)⟩
  have output := store_output_inside entry pointer length
  have outside : ¬Discv5.StoreBE.RISCV64.outputBacking (storePlacement p) u (p.physical addr).toNat := by
    rintro ⟨k,fk,eq⟩
    let target := Discv5.StoreBE.RISCV64.pointer u + BitVec.ofNat 64 k
    have targetHit : (Discv5.StoreBE.RISCV64.output u).Contains target :=
      Discv5.RISCV64.LinkedFetch.offset_in_region ready.outputFit fk
    have targetWrite : Writable s target := ⟨stack s,by simp [writeRegions],output.2.2 _ targetHit⟩
    have targetLow : (localStack s).base.toNat + 112 ≤ target.toNat := by
      change (Discv5.StoreBE.RISCV64.pointer u).toNat ≤ target.toNat ∧ _ at targetHit
      have ptr : Discv5.StoreBE.RISCV64.pointer u = (localStack s).base + 112#64 := by
        simp [Discv5.StoreBE.RISCV64.pointer,pointer]
      rw [ptr,BitVec.toNat_add,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show (localStack s).base.toNat + 112 < 2^64 by omega)] at targetHit
      exact targetHit.1
    have apart : target ≠ addr := by
      intro same
      rw [same,addrNat] at targetLow
      omega
    apply entry.platform.backingSeparate target addr apart targetWrite (.inr own)
    exact (BitVec.eq_of_toNat_eq eq).symm
  have memory := (_root_.RISCV64.discv5_store_be.equal.memorySafety (storePlacement p)
    (storeBEPC base) u t trace ready done).2.2.1 _ outside
  change (t.mem[(p.physical addr).toNat]?).getD 0 = _
  rw [memory]
  exact intact i fi j fj

theorem ipv4_after_store {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) (nonzero : port p s ≠ 0#64) :
    ∃ u v storeInput t trace, Replay p base (Discv5.LogDistance.RISCV64.link s) s trace t ∧ Cursor p s base 55 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some (firstCode p u) ∧ t.regs.get? .x19 = some (base - 3064#64) ∧
      t.regs.get? .x20 = some 3 ∧ t.regs.get? .x21 = some (portWidth p s) ∧
      Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧ Discv5.EntrySet.RISCV64.Result p u v ∧
      storeInput.regs.get? .x10 = some ((localStack s).base + 112#64) ∧
      storeInput.regs.get? .x11 = some (port p s) ∧ storeInput.regs.get? .x12 = some (portWidth p s) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p v).byteAt a) ∧
      (∀ i : Fin (Discv5.StoreBE.RISCV64.output storeInput).size,
        (view p t).byteAt (Discv5.StoreBE.RISCV64.pointer storeInput + BitVec.ofNat 64 i.val) =
          (Discv5.StoreBE.ethlibEncode (Discv5.StoreBE.RISCV64.inputValue storeInput)
            (Discv5.StoreBE.RISCV64.output storeInput).size)[i.val]'(by simp [i.isLt])) ∧ SpillIntact p s t := by
  obtain ⟨u,v,w,pretrace,path,frame,memory,present,pc,ret,sp,r9,r18,r22,r19,r20,r21,pointer,value,length,firstFrame,firstLoans,firstMemory,firstState,ready,result,spill⟩ :=
    ipv4_enters_store entry family4 nonzero
  obtain ⟨t,child,childPath,call,next,kept,returned,stackEq,count,tableSame,bytes⟩ :=
    ipv4_store_call entry frame pc ret sp pointer value length
  have pc' : t.regs.get? .PC = some (sitePC base 55) := by simpa [resumePC,sitePC,siteAt,sites] using returned
  have stack' : t.regs.get? .x2 = some (localStack s).base := stackEq.trans sp
  refine ⟨u,v,w,t,_,path.append childPath,⟨next,pc',stack'⟩,store_saved_present present kept,?_,?_,?_,?_,?_,?_,firstFrame,firstLoans,firstMemory,firstState,ready,result,pointer,value,length,?_,bytes,?_⟩
  · exact (kept.protectedRegisters .x9 rfl).trans r9
  · exact (kept.protectedRegisters .x18 rfl).trans r18
  · exact (kept.protectedRegisters .x22 rfl).trans r22
  · exact (kept.protectedRegisters .x19 rfl).trans r19
  · exact (kept.protectedRegisters .x20 rfl).trans r20
  · exact (kept.protectedRegisters .x21 rfl).trans r21
  · intro a hit
    rw [tableSame a hit]
    change (w.mem[(p.physical a).toNat]?).getD 0 = (v.mem[(p.physical a).toNat]?).getD 0
    rw [memory]
  · have storeReady := ipv4_store_entry entry frame pc ret sp pointer value length
    exact store_spill_preserved entry pointer length storeReady call (spill_intact_memory spill memory)

end Discv5.SetEndpoint.RISCV64
