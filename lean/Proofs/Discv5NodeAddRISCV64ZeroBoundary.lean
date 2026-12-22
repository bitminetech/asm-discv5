import Proofs.Discv5NodeAddRISCV64Store
import Equal.Discv5ZeroRISCV64
import Proofs.Discv5SetEndpointRISCV64Endpoint

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def zeroPlacement (p : Placement) : Discv5.StoreBE.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.writable,p.ordinary⟩

theorem zero_child_kept {s t : Machine} (child : Discv5.Zero.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_,child.tags,child.effects,child.counter,child.choice⟩
  intro r allowed
  apply child.regs r
  cases r <;> first | rfl | contradiction

theorem native_resume_nat {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {offset : Nat} (inside : offset + 4 < 356) :
    (resumePC base offset).toNat = base.toNat + (offset + 4) := by
  have valid := entry.textValid (callerCode base) (by simp [codeRegions])
  change base.toNat + 356 ≤ 2^64 at valid
  unfold resumePC
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset + 4 < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (offset + 4) < 2^64 by omega)]

theorem native_resume_text {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {offset : Nat} (inside : offset + 4 < 356) : Text base (resumePC base offset) :=
  ⟨callerCode base, by simp [codeRegions],
    offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions])) inside⟩

theorem zero_code_in {base a : Address}
    (inside : (childCode base .zero).Contains a) : Text base a :=
  ⟨childCode base .zero, by simp [codeRegions], inside⟩

theorem zero_entry {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (childPC base .zero))
    (ra : t.regs.get? .x1 = some (resumePC base 204))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (ptr : t.regs.get? .x10 = some (Discv5.StoreBE.RISCV64.pointer t))
    (len : t.regs.get? .x11 = some (Discv5.Zero.RISCV64.count t))
    (outputValid : (Discv5.Zero.RISCV64.output t).Valid)
    (owns : ∀ a, (Discv5.Zero.RISCV64.output t).Contains a → Writable p s a)
    (separate : (childCode base .zero).Disjoint (Discv5.Zero.RISCV64.output t)) :
    Discv5.Zero.RISCV64.Entry (zeroPlacement p) p.ordinary (childPC base .zero) t := by
  have low := entry.codeBelow
  have aligned := entry.alignment
  have codeNat : (childPC base .zero).toNat = base.toNat - 7632 :=
    BitVec.toNat_sub_of_le (show 7632 ≤ base.toNat by omega)
  have retEq : Discv5.StoreBE.RISCV64.link t = resumePC base 204 := by
    simp [Discv5.StoreBE.RISCV64.link,ra]
  have stable (u : Machine) (kept : Discv5.Zero.RISCV64.Kept t u) (ram : RAMFrame p.ordinary t u) :
      Stable p s u := ⟨frame.1.1.trans (zero_child_kept kept),frame.1.2.trans ram⟩
  have codeValid := entry.textValid (childCode base .zero) (by simp [codeRegions])
  refine {
    env := ?_
    loaded := ?_
    codeValid := codeValid
    outputValid := outputValid
    noOverlap := separate
    aligned := by rw [codeNat]; omega
    starts := pc
    ptr := ptr
    len := len
    stack := ⟨(localStack s).base, sp, ?_⟩
    returnReg := retEq ▸ ra
    returnAligned := ?_
    returnExecutable := ?_
    returnSeparate := ?_
  }
  · refine {
      user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
      profile := fun u keep => entry.platform.profile u (frame.1.1.trans (zero_child_kept keep))
      fetchRAM := ?_
      storeRAM := ?_
      execGrant := fun a inside => (entry.platform.execGrant a (zero_code_in inside)).1
      writeGrant := fun a inside => (entry.platform.writeGrant a (owns a inside)).1
      ordinaryOutput := fun a inside => (entry.platform.writeGrant a (owns a inside)).2
      disjoint := fun a b code out alias => entry.platform.codeSeparate b a (owns b out) (zero_code_in code) alias.symm
      distinct := ?_
    }
    · intro u keep ram a w width _ span
      obtain ⟨translate,fetch⟩ := entry.platform.fetchRAM u (stable u keep ram) a w width
        (fun j fit => zero_code_in (span j fit))
      refine ⟨translate,?_⟩
      have same : mappedBytes (Discv5.StoreBE.RISCV64.codeView (zeroPlacement p) u) a w =
          mappedBytes (view p u) a w := by
        apply Discv5.SetEndpoint.RISCV64.mappedBytes_congr_at
        intros
        rfl
      rw [same]
      exact fetch
    · intro u keep ram a inside
      have span : SpanOf (Writable p s) a 1 := by
        intro j fit
        have eq : j = 0 := by omega
        subst j
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using owns a inside
      exact byte_write (entry.platform.writeRAM u (stable u keep ram) a 1 (.inl rfl) span (Nat.mod_one _))
    · intro a b left right aliases
      apply Classical.byContradiction
      intro different
      exact entry.platform.backingSeparate a b different (owns a left) (.inr (owns b right)) aliases
  · intro i hi
    have fit : i < 16 := by
      have length : Discv5.Zero.RISCV64.image.length ≤ 16 := by decide +kernel
      omega
    have text := zero_code_in (offset_in_region codeValid fit)
    exact (code_unchanged entry frame text).trans (entry.childLoaded .zero i hi)
  · rw [local_stack_nat entry]
    have bound := entry.stackBelow
    have same := entry.stackAligned
    omega
  · rw [retEq]
    apply halfword_aligned_of_toNat
    rw [native_resume_nat entry (by decide)]
    omega
  · rw [retEq]
    exact (entry.platform.execGrant _ (native_resume_text entry (by decide))).1
  · rw [retEq]
    intro own
    have hi := own.2
    change (resumePC base 204).toNat < (childPC base .zero).toNat + 16 at hi
    rw [native_resume_nat entry (by decide),codeNat] at hi
    omega

theorem zero_replay {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {trace : List Discv5.Zero.RISCV64.Access}
    (replay : Discv5.Zero.RISCV64.Retires (childPC base .zero) (resumePC base 204) t trace u) :
    Replay base (continuation s) t (trace.map zeroAccess) u := by
  induction replay with
  | done => exact .done _
  | next site member pc inner fetch decode retire keep _ rest =>
    have bound : site.offset + 2 ≤ 16 := (Discv5.Zero.RISCV64.geometry member).2.1
    have len : Discv5.Zero.RISCV64.image.length ≤ 16 := by decide +kernel
    have text : Text base (childPC base .zero + BitVec.ofNat 64 site.offset) :=
      zero_code_in (offset_in_region (entry.textValid (childCode base .zero) (by simp [codeRegions]))
        (show site.offset < 16 by omega))
    have running : _ ≠ some (continuation s) :=
      fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ text)
    exact .next running (.zero (.next site member pc inner fetch decode retire keep (.done _))) rest

end Discv5.NodeAdd.RISCV64
