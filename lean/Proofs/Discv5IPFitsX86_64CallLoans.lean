import Proofs.Discv5IPFitsX86_64Invoke

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 4000

def prefixAuthority (g : Grants) : Discv5.Requirements.PrefixEqual.X86_64.Authority :=
  ⟨g.readable, g.executable⟩

private theorem resume_exec {g : Grants} {initial : Cpu} (entry : Entry g initial) (site : CallSite) :
    canonical (sitePC initial.rip site.resume) = true ∧ g.executable (sitePC initial.rip site.resume) :=
  entry.executable (callerCode initial) (by simp [codeLoans]) _ (caller_site_inside entry site.resume)

private theorem child_sp_aligned {g : Grants} {initial s : Cpu} {site : CallSite} (entry : Entry g initial)
    (cursor : Cursor initial site.site s) : (entered initial s site).regs.rsp.toNat % 16 = 8 := by
  rw [entry_stack cursor]
  change (initial.regs.rsp - 96#64).toNat % 16 = 8
  rw [BitVec.toNat_sub_of_le entry.stackLower]
  change (initial.regs.rsp.toNat - 96) % 16 = 8
  have aligned := entry.stackAligned
  have lower := entry.stackLower
  omega

private theorem child_stack_valid {g : Grants} {initial s : Cpu} {site : CallSite}
    (entry : Entry g initial) (cursor : Cursor initial site.site s) :
    (Region.mk (entered initial s site).regs.rsp 8).Valid := by
  have valid := frame_valid entry
  rw [entry_stack cursor]
  change (stack initial).base.toNat + 8 ≤ 2^64
  change (stack initial).base.toNat + 96 ≤ 2^64 at valid
  omega

private theorem child_stack_read {g : Grants} {initial s : Cpu} {site : CallSite}
    (entry : Entry g initial) (cursor : Cursor initial site.site s) :
    ∀ a, (Region.mk (entered initial s site).regs.rsp 8).Contains a → canonical a = true ∧ g.readable a := by
  intro a found
  rw [entry_stack cursor] at found
  have bounds := found.2
  change a.toNat < (stack initial).base.toNat + 8 at bounds
  exact entry.readable (stack initial) (by simp) a ⟨found.1, by change a.toNat < (stack initial).base.toNat + 96; omega⟩

private theorem lan_image_with {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (stable : stableBytes initial s) : IPLAN.X86_64.ImageLoaded (lanTarget initial.rip) s.mem := by
  have loaded := entry.lanImage
  unfold IPLAN.X86_64.ImageLoaded at loaded ⊢
  rw [← loaded]
  unfold IPLAN.X86_64.memoryImage
  apply List.map_congr_left
  intro i read
  rw [stable]
  exact entry.distinctStack _ (by simp [codeLoans]) _
    (offset_in (lan_valid entry) (List.mem_range.mp read))

theorem LANCall.entry {g : Grants} {initial s : Cpu} {site : CallSite}
    (entry : Entry g initial) (cursor : Cursor initial site.site s)
    (target : site.destination initial.rip = lanTarget initial.rip)
    (valid : (Region.mk s.regs.rdi 32).Valid)
    (family : IPLAN.X86_64.inputFamily (entered initial s site) = 4 ∨
      IPLAN.X86_64.inputFamily (entered initial s site) = 6)
    (inputCovered : ∀ a, (IPLAN.X86_64.input (entered initial s site)).Contains a →
      (candidateLoan initial).Contains a ∨ (tableLoan initial).Contains a) :
    IPLAN.X86_64.Entry g.toGrants (entered initial s site) := by
  let child := entered initial s site
  have here : child.rip = lanTarget initial.rip := target
  have code : IPLAN.X86_64.code child = lanCode initial := by
    unfold IPLAN.X86_64.code lanCode
    rw [here]
  have ret : IPLAN.X86_64.continuation child = sitePC initial.rip site.resume := entry_return cursor
  refine ⟨?_, cursor.live, code.symm ▸ lan_valid entry, valid, child_stack_valid entry cursor, family, child_sp_aligned entry cursor,
    ret.symm ▸ (resume_exec entry site).1, ?_, ret.symm ▸ (resume_exec entry site).2, ?_, ?_, ?_⟩
  · rw [here]
    exact lan_image_with entry (entry_read_frame entry cursor)
  · rw [ret, code]
    intro inside
    exact lan_outside_caller entry _ inside (caller_site_inside entry site.resume)
  · intro a inside
    rw [code] at inside
    exact entry.executable _ (by simp [codeLoans]) _ inside
  · intro a inside
    rcases inputCovered a inside with candidate | table
    · exact entry.readable (candidateLoan initial) (by simp [inputLoans]) _ candidate
    · exact entry.readable (tableLoan initial) (by simp [inputLoans]) _ table
  · exact child_stack_read entry cursor

private theorem prefix_image_with {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (stable : stableBytes initial s) :
    Discv5.Model.PrefixEqual.X86_64.ImageLoaded (prefixTarget initial.rip) s.mem := by
  intro site
  rw [← entry.prefixImage site]
  unfold Discv5.Model.PrefixEqual.X86_64.codeBytes
  apply List.map_congr_left
  intro i scanned
  rw [stable]
  have fit : ∀ j : Fin 24, Discv5.Model.PrefixEqual.X86_64.offsets[j.val]! +
      Discv5.Model.PrefixEqual.X86_64.instructions[j.val]!.len ≤ 70 := by decide +kernel
  have index := List.mem_range.mp scanned
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.distinctStack _ (by simp [codeLoans]) _
    (offset_in (prefix_valid entry) (by change _ < 70; have := fit site; omega))

theorem PrefixCall.entry {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 42 s)
    (leftValid : (Discv5.Requirements.PrefixEqual.X86_64.leftExtent (entered initial s .subnetPrefix)).Valid)
    (rightValid : (Discv5.Requirements.PrefixEqual.X86_64.rightExtent (entered initial s .subnetPrefix)).Valid)
    (leftLoan : ∀ a, (Discv5.Requirements.PrefixEqual.X86_64.leftExtent (entered initial s .subnetPrefix)).Contains a →
      (tableLoan initial).Contains a)
    (rightLoan : ∀ a, (Discv5.Requirements.PrefixEqual.X86_64.rightExtent (entered initial s .subnetPrefix)).Contains a →
      (candidateLoan initial).Contains a)
    (directionClear : s.flags.df = false) :
    Discv5.Requirements.PrefixEqual.X86_64.Entry (prefixAuthority g) (entered initial s .subnetPrefix) := by
  let child := entered initial s .subnetPrefix
  have here : child.rip = prefixTarget initial.rip := rfl
  have code : Discv5.Requirements.PrefixEqual.X86_64.codeExtent child = prefixCode initial := rfl
  have ret : Discv5.Requirements.PrefixEqual.X86_64.returnPC child = sitePC initial.rip 43 := entry_return cursor
  refine ⟨?_, code.symm ▸ prefix_valid entry, ?_, cursor.live, leftValid, rightValid, ?_, ?_,
    child_stack_valid (site := .subnetPrefix) entry cursor, ?_, child_sp_aligned (site := .subnetPrefix) entry cursor, directionClear,
    ret.symm ▸ (resume_exec entry .subnetPrefix).1, ret.symm ▸ (resume_exec entry .subnetPrefix).2, ?_⟩
  · rw [here]
    exact prefix_image_with entry (entry_read_frame entry cursor)
  · intro a member
    rw [code] at member
    exact (entry.executable _ (by simp [codeLoans]) _ member).symm
  · intro a member
    exact (entry.readable (tableLoan initial) (by simp [inputLoans]) _ (leftLoan a member)).symm
  · intro a member
    exact (entry.readable (candidateLoan initial) (by simp [inputLoans]) _ (rightLoan a member)).symm
  · intro a member
    exact (child_stack_read (site := .subnetPrefix) entry cursor a member).symm
  · intro site eq
    rw [ret, here] at eq
    have fit : ∀ j : Fin 24, Discv5.Model.PrefixEqual.X86_64.offsets[j.val]! < 70 := by decide +kernel
    have member : (prefixCode initial).Contains (Discv5.Model.PrefixEqual.X86_64.sitePC (prefixTarget initial.rip) site) :=
      offset_in (prefix_valid entry) (fit site)
    exact prefix_outside_caller entry _ member (eq ▸ caller_site_inside entry 43)

end Discv5.IPFits.X86_64
