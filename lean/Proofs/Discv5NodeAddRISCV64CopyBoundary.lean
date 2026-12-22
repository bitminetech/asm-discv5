import Proofs.Discv5NodeAddRISCV64Zero
import Equal.Discv5CopyRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def copyPlacement (p : Placement) : Discv5.Copy.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.writable,p.readable,p.ordinary⟩

theorem copy_child_kept {s t : Machine} (child : Discv5.Copy.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_,child.tags,child.effects,child.counter,child.choice⟩
  intro r allowed
  apply child.protectedRegisters r
  cases r <;> first | rfl | contradiction

theorem copy_code_in {base a : Address}
    (inside : (childCode base .copy).Contains a) : Text base a :=
  ⟨childCode base .copy, by simp [codeRegions], inside⟩

theorem copy_entry {p : Placement} {s t : Machine} {base : Address} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (childPC base .copy))
    (ra : t.regs.get? .x1 = some (resumePC base offset))
    (offsetFits : offset + 4 < 356) (offsetEven : offset % 2 = 0)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (ptr : t.regs.get? .x10 = some (Discv5.Copy.RISCV64.pointer t))
    (source : t.regs.get? .x11 = some (Discv5.Copy.RISCV64.sourcePointer t))
    (len : t.regs.get? .x12 = some (Discv5.Copy.RISCV64.count t))
    (inputValid : (Discv5.Copy.RISCV64.input t).Valid)
    (outputValid : (Discv5.Copy.RISCV64.output t).Valid)
    (reads : ∀ a, (Discv5.Copy.RISCV64.input t).Contains a → Readable p s a)
    (owns : ∀ a, (Discv5.Copy.RISCV64.output t).Contains a → Writable p s a)
    (different : (Discv5.Copy.RISCV64.input t).Disjoint (Discv5.Copy.RISCV64.output t))
    (separate : (childCode base .copy).Disjoint (Discv5.Copy.RISCV64.output t)) :
    Discv5.Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) t := by
  have aligned := entry.alignment
  have low := entry.codeBelow
  have codeNat : (childPC base .copy).toNat = base.toNat - 7664 := BitVec.toNat_sub_of_le entry.codeBelow
  have retEq : Discv5.Copy.RISCV64.link t = resumePC base offset := by rw [Discv5.Copy.RISCV64.link,ra]; rfl
  have stable (u : Machine) (kept : Discv5.Copy.RISCV64.Kept t u) (ram : RAMFrame p.ordinary t u) :
      Stable p s u := ⟨frame.1.1.trans (copy_child_kept kept),frame.1.2.trans ram⟩
  have codeValid := entry.textValid (childCode base .copy) (by simp [codeRegions])
  refine {
    loaded := ?_
    atEntry := pc
    outputRegister := ptr
    sourceRegister := source
    lengthRegister := len
    linkRegister := retEq ▸ ra
    imageFit := codeValid
    inputFit := inputValid
    bufferDisjoint := different
    outputFit := outputValid
    virtualDisjoint := separate
    codeAligned := by rw [codeNat]; omega
    stack := ⟨(localStack s).base, sp, ?_⟩
    linkAligned := ?_
    linkExecutable := ?_
    returnOutside := ?_
    ram := ?_
  }
  · intro i
    have hi := i.isLt
    have fit : i.val < 20 := by
      change i.val < (childBytes .copy).length at hi
      have length : (childBytes .copy).length ≤ 20 := by decide +kernel
      omega
    exact (code_unchanged entry frame (copy_code_in (offset_in_region codeValid fit))).trans
      (by simpa only [childBytes,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using entry.childLoaded .copy i hi)
  · rw [local_stack_nat entry]
    have bound := entry.stackBelow
    have same := entry.stackAligned
    omega
  · rw [retEq]
    apply halfword_aligned_of_toNat
    rw [native_resume_nat entry offsetFits]
    omega
  · rw [retEq]
    exact (entry.platform.execGrant _ (native_resume_text entry offsetFits)).1
  · rw [retEq]
    intro own
    have hi := own.2
    change (resumePC base offset).toNat < (childPC base .copy).toNat + 20 at hi
    rw [native_resume_nat entry offsetFits,codeNat] at hi
    omega
  · refine {
      user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
      profile := fun u keep => entry.platform.profile u (frame.1.1.trans (copy_child_kept keep))
      fetchRAM := fun u keep ram a w width span _ => entry.platform.fetchRAM u (stable u keep ram) a w width
        (fun j fit => copy_code_in (span j fit))
      inputRAM := ?_
      addressUnmasked := fun u keep ram a inside => entry.platform.addressUnmasked u (stable u keep ram) a (reads a inside)
      dataProfile := fun u keep ram => entry.platform.dataProfile u (stable u keep ram)
      readGrant := fun a inside => (entry.platform.readGrant a (reads a inside)).1
      storeRAM := ?_
      execGrant := fun a inside => (entry.platform.execGrant a (copy_code_in inside)).1
      writeGrant := fun a inside => (entry.platform.writeGrant a (owns a inside)).1
      codeOrdinary := fun a inside => (entry.platform.execGrant a (copy_code_in inside)).2
      inputOrdinary := fun a inside => (entry.platform.readGrant a (reads a inside)).2
      outputOrdinary := fun a inside => (entry.platform.writeGrant a (owns a inside)).2
      disjoint := fun a b code out alias => entry.platform.codeSeparate b a (owns b out) (copy_code_in code) alias.symm
      buffersDisjoint := ?_
      distinct := ?_
    }
    · intro u keep ram a inside
      have span : SpanOf (Readable p s) a 1 := by
        intro j fit
        have eq : j = 0 := by omega
        subst j
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using reads a inside
      exact entry.platform.readRAM u (stable u keep ram) a 1 (.inl rfl) span (Nat.mod_one _)
    · intro u keep ram a inside
      have span : SpanOf (Writable p s) a 1 := by
        intro j fit
        have eq : j = 0 := by omega
        subst j
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using owns a inside
      exact byte_write (entry.platform.writeRAM u (stable u keep ram) a 1 (.inl rfl) span (Nat.mod_one _))
    · intro a b inside owned aliases
      have neq : b ≠ a := fun same => different a inside (same ▸ owned)
      exact entry.platform.backingSeparate b a neq (owns b owned) (.inl (reads a inside)) aliases.symm
    · intro a b left right aliases
      apply Classical.byContradiction
      intro neq
      exact entry.platform.backingSeparate a b neq (owns a left) (.inr (owns b right)) aliases

private theorem copy_offset {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Copy.RISCV64.sites) : site.offset < 20 := by
  simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem copy_replay {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {trace : List Discv5.Copy.RISCV64.Access}
    (replay : Discv5.Copy.RISCV64.Retires (childPC base .copy) t trace u) :
    Replay base (continuation s) t (trace.map copyAccess) u := by
  induction replay with
  | done => exact .done _
  | next site member pc fetch decode retire keep _ rest =>
    have text := copy_code_in (offset_in_region (entry.textValid (childCode base .copy) (by simp [codeRegions]))
      (copy_offset member))
    have running : _ ≠ some (continuation s) :=
      fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ text)
    exact .next running (.copy (.next site member pc fetch decode retire keep (.done _))) rest

end Discv5.NodeAdd.RISCV64
