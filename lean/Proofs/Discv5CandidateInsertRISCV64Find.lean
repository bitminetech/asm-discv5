import Proofs.Discv5CandidateInsertRISCV64ReadOnly

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 4096
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false


private theorem find_keep (r : Register) (stays : writableRegister r = false) :
    Discv5.CandidateFind.RISCV64.volatile r = false := by
  cases r <;> first | rfl | contradiction

theorem Frame.find {p : Placement} {s before after : Machine} {base : Address} (frame : Frame p s before)
    (entry : Entry p s (base := base))
    (kept : Discv5.CandidateFind.RISCV64.Kept before after)
    (stack : Discv5.CandidateFind.RISCV64.stack before = childStack s)
    (outside : Discv5.CandidateFind.RISCV64.OutsideSpill p before after) :
    Frame p s after := by
  have bound (a : Address) (untouched : ¬OwnsPhysical p s a) :
      after.mem[a.toNat]? = before.mem[a.toNat]? := by
    apply outside
    rintro ⟨addr, onStack, eq⟩
    exact untouched ⟨addr, .inr (.inl (stack ▸ onStack)), eq.symm⟩
  have metadata : RAMFrame p.ordinary before after := by
    intro a nonRAM
    apply bound
    rintro ⟨addr, written, eq⟩
    exact nonRAM (eq ▸ (entry.platform.writeGrant addr written).2)
  exact ⟨⟨frame.stable.1.trans ⟨fun r h => kept.registers r (find_keep r h), kept.tags,
    kept.effects, kept.cycles, kept.nondeterminism⟩, frame.stable.2.trans metadata⟩,
    fun a untouched => (bound a untouched).trans (frame.outside a untouched),
    (kept.registers .x13 rfl).trans frame.a3,(kept.registers .x14 rfl).trans frame.a4⟩

private theorem nested_target (base : Address) :
    Discv5.CandidateFind.RISCV64.target (childPC base .find) = childPC base .equal := by
  unfold Discv5.CandidateFind.RISCV64.target childPC Callee.targetDelta
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem nested_code (base : Address) :
    Discv5.CandidateFind.RISCV64.calleeCode (childPC base .find) = childCode base .equal := by
  simp only [Discv5.CandidateFind.RISCV64.calleeCode, nested_target]
  rfl

theorem childStack_base {s t : Machine}
    (sp : t.regs.get? .x2 = some (callerStack s).base) :
    Discv5.CandidateFind.RISCV64.stack t = childStack s := by
  unfold Discv5.CandidateFind.RISCV64.stack Discv5.CandidateFind.RISCV64.stackPointer
  rw [sp, Option.getD_some]
  unfold callerStack childStack
  change (⟨stackPointer s - 112#64 - 112#64, 112⟩ : Region) = _
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    show (-112#64) + (-112#64) = -224#64 by decide +kernel]
  rw [BitVec.sub_eq_add_neg]

theorem slot_nonzero {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {i : Nat} (fit : i < capacity) : slot s i ≠ 0#64 := by
  intro zero
  have valid : (lookup s).toNat + 1848 ≤ 2^64 := entry.lookupValid
  change i < 16 at fit
  have offset : 56 + i * 112 < 1848 := by omega
  have exactAddress : (slot s i).toNat = (lookup s).toNat + (56 + i * 112) := by
    unfold slot Discv5.Reference.CandidateFind.slotAddress
    change ((lookup s) + BitVec.ofNat 64 (56 + i * 112)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 56 + i * 112 < 2^64),
      Nat.mod_eq_of_lt (by omega : (lookup s).toNat + (56 + i * 112) < 2^64)]
  rw [zero] at exactAddress
  change 0 = _ at exactAddress
  omega

theorem find_entry {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (childPC base .find))
    (left : t.regs.get? .x10 = some (lookup s)) (right : t.regs.get? .x11 = some (node s))
    (sp : t.regs.get? .x2 = some (callerStack s).base)
    (returnReg : t.regs.get? .x1 = some (resumePC base 58))
    (count : Discv5.CandidateFind.RISCV64.count p t = count p s s)
    (saved : ∀ i < 13, ∃ value, savedGpr t i = some value) :
    Discv5.CandidateFind.RISCV64.Entry p t (childPC base .find) := by
  let start := childPC base .find
  have loc : Discv5.CandidateFind.RISCV64.lookup t = lookup s := by
    simp [Discv5.CandidateFind.RISCV64.lookup, left]
  have source : Discv5.CandidateFind.RISCV64.needle t = node s := by
    simp [Discv5.CandidateFind.RISCV64.needle, right]
  have returnAt : link t = resumePC base 58 := by
    simp [link, returnReg]
  have stack := childStack_base sp
  have space : Discv5.CandidateFind.RISCV64.stackPointer t = stackPointer s - 112#64 := by
    simp [Discv5.CandidateFind.RISCV64.stackPointer, sp, callerStack]
  have spaceNat : (Discv5.CandidateFind.RISCV64.stackPointer t).toNat = (stackPointer s).toNat - 112 := by
    rw [space, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ _; have h := entry.stackBelow; omega)]
    rfl
  have small : 10272 ≤ base.toNat := entry.calleeBelow
  have startNat : (childPC base .find).toNat = base.toNat - 176 := child_nat entry .find
  have parentStack := entry.stackBelow
  have aligned := entry.stackAligned
  have callerFit := entry.textValid _ (child_code_listed base .find)
  have compareFit := entry.textValid _ (child_code_listed base .equal)
  have callerImage := child_loaded entry frame .find
  have compareImage := child_loaded entry frame .equal
  have marker : (58, Callee.find) ∈ calls := by decide +kernel
  have childNonAlias : (childCode base .equal).Disjoint (childCode base .find) := by
    have outer := (List.pairwise_cons.mp entry.textDisjoint).2
    exact (List.pairwise_cons.mp outer).1 _ (by simp)
  have childTable : Discv5.CandidateFind.RISCV64.tableLoan t = lookupLoan s := by
    simp [Discv5.CandidateFind.RISCV64.tableLoan, loc, lookupLoan]
  have childNeedle : Discv5.CandidateFind.RISCV64.needleLoan t = ⟨node s, 32⟩ := by
    simp [Discv5.CandidateFind.RISCV64.needleLoan, source, Discv5.Reference.CandidateFind.identifierSize]
  have childCount : Discv5.CandidateFind.RISCV64.countAddress t = countAddress s := by
    simp [Discv5.CandidateFind.RISCV64.countAddress, loc, countAddress,
      Discv5.Reference.CandidateFind.countOffset]
  have readable (a : Address) (h : Discv5.CandidateFind.RISCV64.InputData t a) : Readable p s a := by
    unfold Discv5.CandidateFind.RISCV64.InputData at h
    rw [childTable, childNeedle] at h
    rcases h with table | id
    · exact .inr (.inr (.inr (.inl table)))
    · have inside : (nodeLoan s).Contains a := by
        change (node s).toNat ≤ a.toNat ∧ a.toNat < (node s).toNat + 104
        change (node s).toNat ≤ a.toNat ∧ a.toNat < (node s).toNat + 32 at id
        omega
      exact .inr (.inr (.inl inside))
  have stackReadable (a : Address) (h : (Discv5.CandidateFind.RISCV64.stack t).Contains a) :
      Readable p s a :=
    .inr (.inr (.inr (.inr (.inr (stack ▸ h)))))
  have stackWritable (a : Address) (h : (Discv5.CandidateFind.RISCV64.stack t).Contains a) :
      Writable s a := .inr (.inl (stack ▸ h))
  have codeIncluded (a : Address) (h : Discv5.CandidateFind.RISCV64.InputCode start a) : InputCode base a := by
    unfold Discv5.CandidateFind.RISCV64.InputCode at h
    rw [show start = childPC base .find from rfl, nested_code] at h
    rcases h with current | child
    · exact ⟨_, child_code_listed base .find, current⟩
    · exact ⟨_, child_code_listed base .equal, child⟩
  have stable (u : Machine) (preserved : Discv5.CandidateFind.RISCV64.Kept t u) : Kept s u :=
    frame.stable.1.trans ⟨fun r h => preserved.registers r (find_keep r h), preserved.tags,
      preserved.effects, preserved.cycles, preserved.nondeterminism⟩
  have stableRAM (u : Machine) (preserved : Discv5.CandidateFind.RISCV64.Stable p t u) : Stable p s u :=
    ⟨stable u preserved.1, frame.stable.2.trans preserved.2⟩
  refine ⟨pc, child_aligned entry .find, callerFit, ?_, by omega, callerImage, ?_, ?_,
    ?_, by rw [spaceNat]; omega, by rw [spaceNat]; omega, ?_,
    loc ▸ left, source ▸ right, childTable.symm ▸ entry.lookupValid, ?_, ?_, count ▸ entry.countLimit,
    returnAt ▸ returnReg, ?_, ?_, ?_, saved, ?_⟩
  · rw [nested_code]
    exact compareFit
  · rw [nested_target]
    intro i fit
    have inRange : i < Discv5.Model.ByteEqual.Image.riscv64Bytes.length := by
      simpa only [Discv5.Model.ByteEqual.RISCV64.linkedBytes, List.length_map] using fit
    simpa only [childImage, Discv5.Model.ByteEqual.RISCV64.linkedBytes, List.getElem!_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem inRange, Option.map_some, Option.getD_some] using compareImage i inRange
  · rw [nested_code]
    exact childNonAlias
  · simpa [Discv5.CandidateFind.RISCV64.stackPointer, sp] using sp
  · intro a h
    have inChild : (childStack s).Contains a := stack ▸ h
    refine ⟨?_, ?_⟩
    · intro native
      exact entry.platform.codeSeparate a a (stackWritable a h) (codeIncluded a native) rfl
    · intro data
      unfold Discv5.CandidateFind.RISCV64.InputData at data
      rw [childTable, childNeedle] at data
      rcases data with table | query
      · exact entry.stackSeparate a (.inr inChild) table
      · apply (entry.stableSeparate a (stackWritable a h)).2.2
        change (node s).toNat ≤ a.toNat ∧ a.toNat < (node s).toNat + 104
        change (node s).toNat ≤ a.toNat ∧ a.toNat < (node s).toNat + 32 at query
        omega
  · rw [childNeedle]
    have h : (node s).toNat + 104 ≤ 2^64 := entry.nodeValid
    change (node s).toNat + 32 ≤ 2^64
    omega
  · rw [childCount]
    have h : (lookup s).toNat + 1848 ≤ 2^64 := entry.lookupValid
    have align := entry.lookupAligned
    unfold countAddress
    rw [BitVec.toNat_add, show (48#64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega : (lookup s).toNat + 48 < 2^64)]
    omega
  · rw [returnAt]
    have fit : base.toNat + 236 ≤ 2^64 := entry.textValid _ (code_listed base)
    have sum : base.toNat + 62 < 2^64 := by omega
    unfold resumePC
    change (base + 62#64).toNat % 2 = 0
    rw [BitVec.toNat_add, show (62#64).toNat = 62 by rfl, Nat.mod_eq_of_lt sum]
    have a := entry.alignment
    omega
  · rw [returnAt]
    exact (entry.platform.execGrant _ ⟨_, code_listed base, resume_inside entry marker⟩).1
  · refine ⟨?_, ?_⟩
    · rw [returnAt]
      intro inside
      unfold Discv5.CandidateFind.RISCV64.InputCode at inside
      rw [nested_code] at inside
      exact inside.elim (resume_outside_child entry marker)
        (code_disjoint entry .equal _ (resume_inside entry marker))
    · intro i fit
      intro onStack
      have noAlias := entry.platform.codeSeparate _ (link t + BitVec.ofNat 64 i) (stackWritable _ onStack)
      -- The executable continuation and all four bytes are in the caller body.
      have contained : (code base).Contains (link t + BitVec.ofNat 64 i) := by
        rw [returnAt, resumePC, address_offset]
        exact offset_in_region (entry.textValid _ (code_listed base)) (by change 62 + i < 236; omega)
      exact noAlias ⟨_, code_listed base, contained⟩ rfl
  · refine ⟨(frame.stable.1.registers _ rfl).trans entry.platform.user, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u same
      exact entry.platform.profile u (stableRAM u same).1
    · intro u same a width sizes spans
      apply entry.platform.fetchRam u (stableRAM u same) a width sizes
      rcases spans with caller | nested
      · exact ⟨_, child_code_listed base .find, caller⟩
      · rw [nested_code] at nested
        exact ⟨_, child_code_listed base .equal, nested⟩
    · intro u same address input
      exact entry.platform.bytesRam u (stableRAM u same) address (readable address input)
    · intro u same
      rw [childCount]
      apply entry.platform.wordsRam u (stableRAM u same)
      · intro i hi
        have onTable : (lookupLoan s).Contains (countAddress s + BitVec.ofNat 64 i) := by
          unfold countAddress
          rw [show 48#64 = BitVec.ofNat 64 48 by rfl, address_offset]
          exact offset_in_region entry.lookupValid (by change 48 + i < 1848; omega)
        exact .inr (.inr (.inr (.inl onTable)))
      · have h : (lookup s).toNat + 1848 ≤ 2^64 := entry.lookupValid
        have align := entry.lookupAligned
        unfold countAddress
        rw [BitVec.toNat_add, show (48#64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega : (lookup s).toNat + 48 < 2^64)]
        omega
    · intro u same a span aligned
      exact entry.platform.wordsRam u (stableRAM u same) a (fun j hj => stackReadable _ (span j hj)) aligned
    · intro u same a span aligned
      exact entry.platform.wordWriteRam u (stableRAM u same) a (fun j hj => stackWritable _ (span j hj)) aligned
    · intro u same a inside
      exact entry.platform.addressUnmasked u (stableRAM u same) a
        (inside.elim (readable a) (stackReadable a))
    · intro u same
      exact entry.platform.dataProfile u (stableRAM u same)
    · intro a inside
      exact (entry.platform.execGrant a (codeIncluded a inside)).1
    · intro a inside
      exact (entry.platform.readGrant a (inside.elim (readable a) (stackReadable a))).1
    · intro a inside
      exact (entry.platform.writeGrant a (stackWritable a inside)).1
    · intro a inside
      exact (entry.platform.writeGrant a (stackWritable a inside)).2
    · intro a span aligned j hj
      exact entry.platform.contiguous a (fun k hk => stackWritable _ (span k hk)) aligned j hj
    · intro a b reads stores eq
      rcases reads with native | input
      · exact entry.platform.codeSeparate b a (stackWritable b stores) (codeIncluded a native) eq.symm
      · have apart : b ≠ a := by
          intro same
          have fit := same ▸ stores
          unfold Discv5.CandidateFind.RISCV64.InputData at input
          rw [childTable, childNeedle] at input
          rcases input with tbl | nd
          · exact entry.stackSeparate a (.inr (stack ▸ fit)) tbl
          · apply (entry.stableSeparate a (stackWritable a fit)).2.2
            change (node s).toNat ≤ a.toNat ∧ a.toNat < (node s).toNat + 104
            change (node s).toNat ≤ a.toNat ∧ a.toNat < (node s).toNat + 32 at nd
            omega
        exact entry.platform.backingSeparate b a apart (stackWritable b stores) (.inl (readable a input)) eq.symm
    · intro a b aw bw eq
      by_cases same : a = b
      · exact same
      · exact (entry.platform.backingSeparate a b same (stackWritable a aw) (.inr (stackWritable b bw)) eq).elim

end Discv5.CandidateInsert.RISCV64
