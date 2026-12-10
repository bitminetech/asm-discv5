import Proofs.Discv5NodeAddX86_64FitsRun

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private theorem fits_fetch_sites {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.IPFits.X86_64.fetch (childPC base .fits) s = some i) :
    (∃ off ∈ Discv5.IPFits.X86_64.offsets, s.rip = childPC base .fits + BitVec.ofNat 64 off) ∨
    (∃ off ∈ Discv5.IPLAN.X86_64.offsets, s.rip = (Discv5.IPFits.X86_64.lanTarget (childPC base .fits)) + BitVec.ofNat 64 off) ∨
    (∃ site : Fin 24, s.rip = Discv5.Model.PrefixEqual.X86_64.sitePC
      (Discv5.IPFits.X86_64.prefixTarget (childPC base .fits)) site) := by
  unfold Discv5.IPFits.X86_64.fetch Discv5.IPFits.X86_64.fetchCaller at fetched
  dsimp only at fetched
  split at fetched
  · left
    refine ⟨(s.rip - childPC base .fits).toNat, ?_, ?_⟩
    · assumption
    · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · right
    unfold Discv5.IPLAN.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · left
      refine ⟨(s.rip - Discv5.IPFits.X86_64.lanTarget (childPC base .fits)).toNat, ?_, ?_⟩
      · assumption
      · change s.rip = Discv5.IPFits.X86_64.lanTarget (childPC base .fits) + _
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    · right
      change (Discv5.Model.PrefixEqual.X86_64.siteAt
        (s.rip - Discv5.IPFits.X86_64.prefixTarget (childPC base .fits)).toNat).bind
        (fun site => Discv5.Model.PrefixEqual.X86_64.decode
          (Discv5.Model.PrefixEqual.X86_64.codeBytes s.mem s.rip
            Discv5.Model.PrefixEqual.X86_64.instructions[site.val]!.len)) = some i at fetched
      cases h : Discv5.Model.PrefixEqual.X86_64.siteAt
          (s.rip - Discv5.IPFits.X86_64.prefixTarget (childPC base .fits)).toNat with
      | none => rw [h] at fetched; contradiction
      | some site =>
        refine ⟨site, ?_⟩
        unfold Discv5.Model.PrefixEqual.X86_64.siteAt at h
        have selected := List.find?_some h
        simp only [beq_iff_eq] at selected
        unfold Discv5.Model.PrefixEqual.X86_64.sitePC
        rw [selected, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private def fitsDeltas : List Val :=
  (Discv5.IPFits.X86_64.offsets.map (fun i => BitVec.ofNat 64 i - 320#64)) ++
  (Discv5.IPLAN.X86_64.offsets.map (fun i => BitVec.ofNat 64 i - 592#64)) ++
  (Discv5.Model.PrefixEqual.X86_64.offsets.map (fun i => BitVec.ofNat 64 i - 400#64))

theorem fits_position {g : Grants} {initial current : Cpu} {i : Instr}
    (entry : Entry g initial enr)
    (fetched : Discv5.IPFits.X86_64.fetch (childPC initial.rip .fits) current = some i) :
    ∃ d ∈ fitsDeltas, current.rip = initial.rip + d ∧ current.rip ≠ continuation initial := by
  rcases fits_fetch_sites fetched with ⟨off, member, pc⟩ | ⟨off, member, pc⟩ | ⟨site, pc⟩
  · have bounds : ∀ j ∈ Discv5.IPFits.X86_64.offsets, j < Discv5.IPFits.Image.x86_64.length := by decide +kernel
    let d := BitVec.ofNat 64 off - 320#64
    refine ⟨d, ?_, ?_, ?_⟩
    · apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨off, member, rfl⟩
    · rw [pc]; simp [d, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm]; bv_decide
    · have region : childCode initial .fits ∈ codeRegions initial := by simp [codeRegions]
      have inside : (childCode initial .fits).Contains current.rip := by
        rw [pc]; exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bounds off member)
      exact fun same => entry.returnOutside _ region (same ▸ inside)
  · have bounds : ∀ j ∈ Discv5.IPLAN.X86_64.offsets, j < Discv5.IPLAN.Image.x86_64.length := by decide +kernel
    let d := BitVec.ofNat 64 off - 592#64
    refine ⟨d, ?_, ?_, ?_⟩
    · apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨off, member, rfl⟩
    · rw [pc]; simp [d, childPC, childOffset, Discv5.IPFits.X86_64.lanTarget, BitVec.sub_sub,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm]; bv_decide
    · have region : lanCode initial ∈ codeRegions initial := by simp [codeRegions]
      have inside : (lanCode initial).Contains current.rip := by
        rw [pc]; exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bounds off member)
      exact fun same => entry.returnOutside _ region (same ▸ inside)
  · have bounds : ∀ j : Fin 24, Discv5.Model.PrefixEqual.X86_64.offsets[j.val]! <
        Discv5.Model.PrefixEqual.Image.x86_64Bytes.length := by decide +kernel
    have member : Discv5.Model.PrefixEqual.X86_64.offsets[site.val]! ∈ Discv5.Model.PrefixEqual.X86_64.offsets := by
      have all : ((List.finRange 24).all (fun j => decide (Discv5.Model.PrefixEqual.X86_64.offsets[j.val]! ∈ Discv5.Model.PrefixEqual.X86_64.offsets))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all site (List.mem_finRange site))
    let d := BitVec.ofNat 64 Discv5.Model.PrefixEqual.X86_64.offsets[site.val]! - 400#64
    refine ⟨d, ?_, ?_, ?_⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨_, member, rfl⟩
    · rw [pc]; simp [d, Discv5.Model.PrefixEqual.X86_64.sitePC, childPC, childOffset,
        Discv5.IPFits.X86_64.prefixTarget, BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm]
    · have region : prefixCode initial ∈ codeRegions initial := by simp [codeRegions]
      have inside : (prefixCode initial).Contains current.rip := by
        rw [pc]; exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bounds site)
      exact fun same => entry.returnOutside _ region (same ▸ inside)

theorem fits_outer_fetch_none (base : Val) (s : Cpu) (d : Val)
    (member : d ∈ fitsDeltas) (pc : s.rip = base + d) :
    fetch base s = none ∧ Discv5.ENREndpoint.X86_64.fetch (childPC base .endpoint) s = none ∧
    Discv5.Model.ByteEqual.X86_64.fetch (childPC base .equal) s = none ∧
    Discv5.NodeFind.X86_64.fetch (childPC base .find) s = none := by
  have ownAbsent : d.toNat ∉ offsets := by
    have all : (fitsDeltas.all (fun d => decide (d.toNat ∉ offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have endpointAbsent : (d + 1840#64).toNat ∉ Discv5.ENREndpoint.X86_64.offsets := by
    have all : (fitsDeltas.all (fun d => decide ((d + 1840#64).toNat ∉ Discv5.ENREndpoint.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have equalAbsent : Discv5.Model.ByteEqual.X86_64.siteAt (d + 8512#64).toNat = none := by
    have all : (fitsDeltas.all (fun d => decide (Discv5.Model.ByteEqual.X86_64.siteAt (d + 8512#64).toNat = none))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have findOutside : ¬(d + 816#64).toNat < Discv5.NodeFind.Image.x86_64.length := by
    have all : (fitsDeltas.all (fun d => decide (¬(d + 816#64).toNat < Discv5.NodeFind.Image.x86_64.length))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have delta (k : Val) : base + d - (base - k) = d + k := by
    simpa using relative_difference base d 0#64 k
  constructor
  · unfold fetch
    rw [pc, BitVec.add_comm base d, BitVec.add_sub_cancel, if_neg ownAbsent]
  constructor
  · unfold Discv5.ENREndpoint.X86_64.fetch
    rw [pc, show childPC base .endpoint = base - 1840#64 from rfl, delta, if_neg endpointAbsent]
  constructor
  · unfold Discv5.Model.ByteEqual.X86_64.fetch
    rw [pc, show childPC base .equal = base - 8512#64 from rfl, delta, equalAbsent]
    rfl
  · unfold Discv5.NodeFind.X86_64.fetch
    rw [pc, show childPC base .find = base - 816#64 from rfl, delta, if_neg findOutside]
    have target : Discv5.NodeFind.X86_64.target (base - 816#64) = base - 8512#64 := by
      simp [Discv5.NodeFind.X86_64.target, BitVec.sub_sub]
    rw [target]
    unfold Discv5.Model.ByteEqual.X86_64.fetch
    rw [pc, delta, equalAbsent]
    rfl

theorem inline_fits {g : Grants} {initial u v : Cpu} (entry : Entry g initial enr)
    {trace : List Discv5.IPFits.X86_64.Access}
    (run : Discv5.IPFits.X86_64.Replay (childPC initial.rip .fits) stop u trace v) :
    ∃ events, Replay initial.rip (continuation initial) u events v ∧ events.length = trace.length := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | @next current final instruction tail live inside fetched rest ih =>
    obtain ⟨d, member, pc, away⟩ := fits_position entry fetched
    obtain ⟨caller, endpoint, equal, find⟩ := fits_outer_fetch_none initial.rip current d member pc
    have outer : linkedFetch initial.rip current = some instruction := by
      simp [linkedFetch, caller, endpoint, equal, find, fetched]
    obtain ⟨events, path, length⟩ := ih
    refine ⟨observe current instruction :: events, Replay.next live away outer path, ?_⟩
    simpa using congrArg Nat.succ length

theorem native_fits_completed {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64) :
    ∃ last childTrace parentTrace,
      Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last childTrace ∧
      Replay initial.rip (continuation initial) (fitsCallState initial result) parentTrace last ∧
      parentTrace.length = childTrace.length ∧
      parentTrace.length ≤ 236 * Discv5.IPFits.X86_64.slots + 100 ∧
      last.regs.rax = Discv5.IPFits.X86_64.result (fitsCallState initial result) ∧
      last.rip = sitePC initial.rip ⟨52, by decide⟩ ∧ last.ms = none ∧
      last.regs.rsp = initial.regs.rsp - 88#64 ∧
      (∀ p, ¬(stack initial).Contains p → last.mem.read p = initial.mem.read p) := by
  obtain ⟨last, childTrace, complete, bound, value, pc, live, sp, grants, stable⟩ :=
    fits_completed entry run equalDone done bucketDone accepted
  have base := (fits_call_registers entry run equalDone done bucketDone).2.2.2.2.2
  have path : Discv5.IPFits.X86_64.Replay (childPC initial.rip .fits)
      (Discv5.IPFits.X86_64.returnPC (fitsCallState initial result))
      (fitsCallState initial result) childTrace last := by
    simpa only [← base] using complete.1
  obtain ⟨parentTrace, lifted, length⟩ := inline_fits entry path
  have frame : ∀ p, ¬(stack initial).Contains p → last.mem.read p = initial.mem.read p := by
    intro p outside
    rw [stable p (by intro hit; exact outside ((stack_slice_nat entry (offset := 192) (width := 96) (by omega) (by omega)).2 p hit))]
    exact fits_mem_outside entry run equalDone done bucketDone outside
  exact ⟨last,childTrace,parentTrace,complete,lifted,length,length ▸ bound,value,pc,live,sp,frame⟩

end Discv5.NodeAdd.X86_64
