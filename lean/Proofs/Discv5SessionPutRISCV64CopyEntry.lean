import Proofs.Discv5SessionPutRISCV64Scan
import Equal.Discv5CopyRISCV64

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

def copySite (ep : Bool) : Index := if ep then 42 else 38
def copyReturn (ep : Bool) : Index := if ep then 43 else 39
def copySource (s : Machine) (ep : Bool) : Address := if ep then endpoint s else needle s
def copyOffset (ep : Bool) : Nat := if ep then 32 else 0
def copyOutput (p : Placement) (s : Machine) (ep : Bool) : Address :=
  SelectedAddress p s + BitVec.ofNat 64 (copyOffset ep)

theorem copy_source_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) (ep : Bool) :
    (Region.mk (copySource s ep) 32).Valid := by
  cases ep
  · exact entry.needleValid
  · exact entry.endpointValid

theorem copy_source_contains {s : Machine} {a : Address} (p : Placement) (ep : Bool)
    (loan : (Region.mk (copySource s ep) 32).Contains a) : ImmutableData p s a := by
  cases ep
  · exact .inr (.inr (.inl loan))
  · exact .inr (.inr (.inr (.inl loan)))

theorem output_field {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {offset width : Nat} (fits : offset + width ≤ 112) :
    Span (outputSlot p s) (SelectedAddress p s + BitVec.ofNat 64 offset) width :=
  span_offset (output_valid entry) fits

theorem output_field_region {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {offset width : Nat} (fits : offset + width ≤ 112) :
    let r : Region := ⟨SelectedAddress p s + BitVec.ofNat 64 offset, width⟩
    r.Valid ∧ ∀ a, r.Contains a → (outputSlot p s).Contains a := by
  intro r
  have bound := output_valid entry
  change (SelectedAddress p s).toNat + 112 ≤ 2^64 at bound
  by_cases empty : width = 0
  · subst width
    refine ⟨?_, ?_⟩
    · change r.base.toNat + 0 ≤ 2^64
      have := r.base.isLt
      omega
    · intro a h
      change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + 0 at h
      omega
  · have address : r.base.toNat = (SelectedAddress p s).toNat + offset := by
      change (SelectedAddress p s + BitVec.ofNat 64 offset).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
        Nat.mod_eq_of_lt (show (SelectedAddress p s).toNat + offset < 2^64 by omega)]
    refine ⟨?_, ?_⟩
    · change r.base.toNat + width ≤ 2^64
      omega
    · intro a h
      change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + width at h
      change (SelectedAddress p s).toNat ≤ a.toNat ∧ a.toNat < (SelectedAddress p s).toNat + 112
      omega

theorem copy_output_region {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) (ep : Bool) :
    (Region.mk (copyOutput p s ep) 32).Valid ∧
      ∀ a, (Region.mk (copyOutput p s ep) 32).Contains a → (outputSlot p s).Contains a :=
  output_field_region entry (offset := copyOffset ep) (width := 32) (by cases ep <;> decide)

def copyBack (base : Address) (ep : Bool) : Address := sitePC base (copyReturn ep)

theorem copy_back_code {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) (ep : Bool) :
    (callerCode base).Contains (copyBack base ep) := by
  cases ep
  · simpa only [copyBack, copyReturn, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      using body_span entry.callerValid (off := 108) (width := 1) (by decide) 0 (by decide)
  · simpa only [copyBack, copyReturn, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      using body_span entry.callerValid (off := 122) (width := 1) (by decide) 0 (by decide)

theorem copy_back_apart {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) (ep : Bool) :
    ¬(copyCode base).Contains (copyBack base ep) := by
  have h := copy_back_code entry ep
  change base.toNat ≤ (copyBack base ep).toNat ∧ (copyBack base ep).toNat < base.toNat + 208 at h
  intro alias
  change (copyTarget base).toNat ≤ (copyBack base ep).toNat ∧
    (copyBack base ep).toNat < (copyTarget base).toNat + 20 at alias
  rw [copy_target_nat entry] at alias
  have := entry.below
  omega

structure CopyReady (p : Placement) (s : Machine) (base : Address) (ep : Bool) (u : Machine) : Prop where
  cursor : Cursor p s base (copySite ep) u
  dst : u.regs.get? .x10 = some (copyOutput p s ep)
  src : u.regs.get? .x11 = some (copySource s ep)
  count : u.regs.get? .x12 = some 32#64
  stack : u.regs.get? .x2 = some (localStack s).base

def copyEntryState (base : Address) (ep : Bool) (u : Machine) : Machine :=
  linkedCall base (copySite ep) u (copyTarget base) (copyBack base ep)

theorem actual_copy_call {p : Placement} {s u : Machine} {base : Address} {ep : Bool}
    (entry : Entry p s base) (ready : CopyReady p s base ep u) :
    PatchSegment p s base u [observed u (sitePC base (copySite ep)) (siteAt (copySite ep))]
      (copyEntryState base ep u) ∧ ObserveFrame p s (copyEntryState base ep u) := by
  have aligned : Sail.BitVec.access (copyTarget base) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    rw [copy_target_nat entry]
    have lo := entry.below
    have align := entry.aligned
    omega
  cases ep
  · exact ready.cursor.callAt entry (-6184) rfl (first_copy_call_target base)
      (fall_site (i := 38) (j := 39) rfl) aligned
  · exact ready.cursor.callAt entry (-6198) rfl (second_copy_call_target base)
      (fall_site (i := 42) (j := 43) rfl) aligned

theorem copy_state_reg {u : Machine} {base : Address} (ep : Bool)
    (r : Register) (h : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x1) :
    (copyEntryState base ep u).regs.get? r = u.regs.get? r := by
  unfold copyEntryState linkedCall prepared
  rw [read_put_other _ _ _ _ h.1, read_put_other _ _ _ _ h.2.2,
    read_put_other _ _ _ _ h.2.1, read_put_other _ _ _ _ h.2.1]

theorem copy_link {u : Machine} {base : Address} (ep : Bool) :
    Discv5.Copy.RISCV64.link (copyEntryState base ep u) = copyBack base ep := by
  change ((copyEntryState base ep u).regs.get? .x1).getD 0 = _
  unfold copyEntryState linkedCall
  rw [read_put_other _ _ _ _ (by decide), read_put]
  rfl

theorem actual_copy_entry {p : Placement} {s u : Machine} {base : Address} {ep : Bool}
    (entry : Entry p s base) (ready : CopyReady p s base ep u) :
    Discv5.Copy.RISCV64.Entry (copyPlacement p) (copyTarget base) (copyEntryState base ep u) := by
  let t := copyEntryState base ep u
  have pc : t.regs.get? .PC = some (copyTarget base) := read_put _ _ _
  have regDst := (copy_state_reg (base := base) (u := u) ep .x10 (by decide)).trans ready.dst
  have regSrc := (copy_state_reg (base := base) (u := u) ep .x11 (by decide)).trans ready.src
  have regCount := (copy_state_reg (base := base) (u := u) ep .x12 (by decide)).trans ready.count
  have regSp := (copy_state_reg (base := base) (u := u) ep .x2 (by decide)).trans ready.stack
  have hp : Discv5.Copy.RISCV64.pointer t = copyOutput p s ep := by
    change (t.regs.get? .x10).getD 0 = _
    rw [regDst]
    rfl
  have hs : Discv5.Copy.RISCV64.sourcePointer t = copySource s ep := by
    change (t.regs.get? .x11).getD 0 = _
    rw [regSrc]
    rfl
  have hc : Discv5.Copy.RISCV64.count t = 32#64 := by
    change (t.regs.get? .x12).getD 0 = _
    rw [regCount]
    rfl
  have hlink : t.regs.get? .x1 = some (copyBack base ep) := by
    unfold t copyEntryState linkedCall
    rw [read_put_other _ _ _ _ (by decide), read_put]
  have hin : Discv5.Copy.RISCV64.input t = ⟨copySource s ep, 32⟩ := by
    unfold Discv5.Copy.RISCV64.input
    rw [hs, hc]
    rfl
  have hout : Discv5.Copy.RISCV64.output t = ⟨copyOutput p s ep, 32⟩ := by
    unfold Discv5.Copy.RISCV64.output
    rw [hp, hc]
    rfl
  obtain ⟨fit, output⟩ := copy_output_region entry ep
  have src {a : Address} (inside : (Discv5.Copy.RISCV64.input t).Contains a) : ImmutableData p s a := by
    rw [hin] at inside
    exact copy_source_contains p ep inside
  have dst {a : Address} (inside : (Discv5.Copy.RISCV64.output t).Contains a) : (outputSlot p s).Contains a := by
    rw [hout] at inside
    exact output a inside
  have frame : ObserveFrame p s t := (actual_copy_call entry ready).2
  have steady {c : Machine} (same : Discv5.Copy.RISCV64.Kept t c) : Discv5.SessionFind.RISCV64.Kept s c := by
    refine frame.1.1.trans ⟨?_, same.tags, same.effects, same.counter, same.choice⟩
    intro r fixed
    apply same.protectedRegisters
    cases r <;> simp_all only [Discv5.SessionFind.RISCV64.volatile, Discv5.Copy.RISCV64.WritableRegister, Bool.true_eq_false]
  have good {c : Machine} (same : Discv5.Copy.RISCV64.Kept t c) (m : RAMFrame p.ordinary t c) :
      Discv5.SessionFind.RISCV64.Stable p s c := ⟨steady same, frame.1.2.trans m⟩
  have regBack : Discv5.Copy.RISCV64.link t = copyBack base ep := copy_link ep
  refine {
    loaded := ?_
    atEntry := pc
    outputRegister := hp.symm ▸ regDst
    sourceRegister := hs.symm ▸ regSrc
    lengthRegister := hc.symm ▸ regCount
    linkRegister := regBack.symm ▸ hlink
    imageFit := copy_code_valid entry
    inputFit := hin.symm ▸ copy_source_valid entry ep
    bufferDisjoint := ?_
    outputFit := hout.symm ▸ fit
    virtualDisjoint := ?_
    codeAligned := ?_
    stack := ?_
    linkAligned := regBack.symm ▸ site_aligned entry (copyReturn ep)
    linkExecutable := regBack.symm ▸ entry.platform.execGrant _ (.inl (copy_back_code entry ep))
    returnOutside := regBack.symm ▸ copy_back_apart entry ep
    ram := ?_
  }
  · intro i
    have loc : (copyCode base).Contains (copyTarget base + BitVec.ofNat 64 i.val) :=
      Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ (copy_code_valid entry) i.val i.isLt
    exact (frame_byte entry frame (.inl (.inr (.inr (.inr loc))))).trans (entry.copyLoaded i)
  · intro a sameIn sameOut
    exact entry.platform.immutable a a (.inr (src sameIn)) (.inl (dst sameOut)) rfl
  · intro a code wr
    exact entry.platform.immutable a a (.inl (.inr (.inr (.inr code)))) (.inl (dst wr)) rfl
  · rw [copy_target_nat entry]
    have b := entry.below
    have a := entry.aligned
    omega
  · refine ⟨_, regSp, ?_⟩
    rw [localStack_nat entry]
    have a := entry.stackAligned
    have b := entry.stackLower
    omega
  · refine {
      user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
      profile := fun c safe => entry.platform.profile c (steady safe)
      fetchRAM := fun c safe m a w len loan _ => entry.platform.fetchRAM c (good safe m) a w len
        (.inr (.inr (.inr loan)))
      inputRAM := fun c safe m a loan => entry.platform.bytesRAM c (good safe m) a (.inl (src loan))
      addressUnmasked := fun c safe m a loan => entry.platform.address c (good safe m) a (.inl (src loan))
      dataProfile := fun c safe m => entry.platform.dataProfile c (good safe m)
      readGrant := fun a loan => entry.platform.readGrant a (.inl (src loan))
      storeRAM := fun c safe m a loan => entry.platform.writeByte c (good safe m) a (dst loan)
      execGrant := fun a loan => entry.platform.execGrant a (.inr (.inr (.inr loan)))
      writeGrant := fun a loan => entry.platform.writeGrant a (.inl (dst loan))
      codeOrdinary := fun a loan => entry.platform.ordinary a (.inl (.inr (.inr (.inr loan))))
      inputOrdinary := fun a loan => entry.platform.ordinary a (.inr (.inl (.inl (src loan))))
      outputOrdinary := fun a loan => entry.platform.ordinary a (.inr (.inr (.inl (dst loan))))
      disjoint := fun a b code wr => entry.platform.immutable a b (.inl (.inr (.inr (.inr code)))) (.inl (dst wr))
      buffersDisjoint := fun a b rd wr => entry.platform.immutable a b (.inr (src rd)) (.inl (dst wr))
      distinct := fun a b x y => entry.platform.distinct a b (.inl (dst x)) (.inl (dst y))
    }

end Discv5.SessionPut.RISCV64
