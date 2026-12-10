import Proofs.Discv5NodeAddX86_64BucketRun

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def bucketDeltas : List Val :=
  (Discv5.Bucket.X86_64.offsets.map (fun i => BitVec.ofNat 64 i - 880#64)) ++
  (Discv5.LogDistance.X86_64.offsets.map (fun i => BitVec.ofNat 64 i - 8464#64))

private theorem relative_delta (base d k : Val) : base + d - (base - k) = d + k := by
  simpa using relative_difference base d 0#64 k

theorem outer_fetch_none (base : Val) (s : Cpu) (d : Val)
    (member : d ∈ bucketDeltas) (pc : s.rip = base + d) :
    fetch base s = none ∧ Discv5.ENREndpoint.X86_64.fetch (childPC base .endpoint) s = none ∧
    Discv5.Model.ByteEqual.X86_64.fetch (childPC base .equal) s = none ∧
    Discv5.NodeFind.X86_64.fetch (childPC base .find) s = none ∧
    Discv5.IPFits.X86_64.fetch (childPC base .fits) s = none := by
  have ownAbsent (d : Val) (h : d ∈ bucketDeltas) : d.toNat ∉ offsets := by
    have all : (bucketDeltas.all (fun d => decide (d.toNat ∉ offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d h)
  have endpointAbsent (d : Val) (h : d ∈ bucketDeltas) : (d + 1840#64).toNat ∉ Discv5.ENREndpoint.X86_64.offsets := by
    have all : (bucketDeltas.all (fun d => decide ((d + 1840#64).toNat ∉ Discv5.ENREndpoint.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d h)
  have equalAbsent (d : Val) (h : d ∈ bucketDeltas) : Discv5.Model.ByteEqual.X86_64.siteAt (d + 8512#64).toNat = none := by
    have all : (bucketDeltas.all (fun d => decide (Discv5.Model.ByteEqual.X86_64.siteAt (d + 8512#64).toNat = none))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d h)
  have findOutside (d : Val) (h : d ∈ bucketDeltas) : ¬(d + 816#64).toNat < Discv5.NodeFind.Image.x86_64.length := by
    have all : (bucketDeltas.all (fun d => decide (¬(d + 816#64).toNat < Discv5.NodeFind.Image.x86_64.length))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d h)
  have fitsAbsent (d : Val) (h : d ∈ bucketDeltas) : (d + 320#64).toNat ∉ Discv5.IPFits.X86_64.offsets := by
    have all : (bucketDeltas.all (fun d => decide ((d + 320#64).toNat ∉ Discv5.IPFits.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d h)
  have lanAbsent (d : Val) (h : d ∈ bucketDeltas) : (d + 592#64).toNat ∉ Discv5.IPLAN.X86_64.offsets := by
    have all : (bucketDeltas.all (fun d => decide ((d + 592#64).toNat ∉ Discv5.IPLAN.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d h)
  have prefixAbsent (d : Val) (h : d ∈ bucketDeltas) : Discv5.Model.PrefixEqual.X86_64.siteAt (d + 400#64).toNat = none := by
    have all : (bucketDeltas.all (fun d => decide (Discv5.Model.PrefixEqual.X86_64.siteAt (d + 400#64).toNat = none))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d h)
  have delta (k : Val) : base + d - (base - k) = d + k := relative_delta base d k
  constructor
  · unfold fetch
    rw [pc, BitVec.add_comm base d, BitVec.add_sub_cancel, if_neg (ownAbsent d member)]
  constructor
  · unfold Discv5.ENREndpoint.X86_64.fetch
    rw [pc, show childPC base .endpoint = base - 1840#64 from rfl, delta, if_neg (endpointAbsent d member)]
  constructor
  · unfold Discv5.Model.ByteEqual.X86_64.fetch
    rw [pc, show childPC base .equal = base - 8512#64 from rfl, delta, equalAbsent d member]
    rfl
  constructor
  · unfold Discv5.NodeFind.X86_64.fetch
    rw [pc, show childPC base .find = base - 816#64 from rfl, delta, if_neg (findOutside d member)]
    have target : Discv5.NodeFind.X86_64.target (base - 816#64) = base - 8512#64 := by
      simp [Discv5.NodeFind.X86_64.target, BitVec.sub_sub]
    rw [target]
    unfold Discv5.Model.ByteEqual.X86_64.fetch
    rw [pc, delta, equalAbsent d member]
    rfl
  · unfold Discv5.IPFits.X86_64.fetch Discv5.IPFits.X86_64.fetchCaller
      Discv5.IPLAN.X86_64.fetch Discv5.Model.PrefixEqual.X86_64.fetch
    rw [pc]
    simp only [childPC, childOffset, Discv5.IPFits.X86_64.lanTarget,
      Discv5.IPFits.X86_64.prefixTarget, BitVec.sub_sub, delta,
      show (320#64 + 272#64) = 592#64 from rfl,
      show (320#64 + 80#64) = 400#64 from rfl]
    simp only [show (320 : Val) = 320#64 from rfl,
      show ((320 : Val) + 272#64) = 592#64 from rfl,
      show ((320 : Val) + 80#64) = 400#64 from rfl,
      fitsAbsent d member, if_false, Option.orElse_none]
    rw [show (320#64 + 272#64) = 592#64 from rfl,
      show (320#64 + 80#64) = 400#64 from rfl]
    simp only [lanAbsent d member, prefixAbsent d member, if_false, Option.orElse_none]
    rfl


theorem fetched_position {g : Grants} {initial current origin : Cpu} {e : Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (originPC : origin.rip = childPC initial.rip .bucket)
    (pc : e.pc = current.rip)
    (grant : Discv5.Bucket.X86_64.FetchGrant (bucketAuthority g) origin e.pc) :
    ∃ d ∈ bucketDeltas, current.rip = initial.rip + d ∧ current.rip ≠ continuation initial := by
  have convert (base off : Val) : base - off + BitVec.ofNat 64 0 = base + (0#64 - off) := by
    simp [BitVec.sub_eq_add_neg]
  rcases grant with ⟨site, member, atPC, span⟩ | ⟨site, member, atPC, span⟩
  · have validOffsets : ∀ x ∈ Discv5.Bucket.X86_64.callerSites, x.1 ∈ Discv5.Bucket.X86_64.offsets := by decide +kernel
    have bounds : ∀ j ∈ Discv5.Bucket.X86_64.offsets, j < Discv5.Bucket.X86_64.image.length := by decide +kernel
    have siteMember := validOffsets site member
    let d := BitVec.ofNat 64 site.1 - 880#64
    refine ⟨d, ?_, ?_, ?_⟩
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨site.1, siteMember, rfl⟩
    · rw [← pc, atPC, originPC]
      simp [d, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm]
      bv_decide
    · have region : childCode initial .bucket ∈ codeRegions initial := by simp [codeRegions]
      have inside : (childCode initial .bucket).Contains current.rip := by
        rw [← pc, atPC, originPC]
        exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bounds site.1 siteMember)
      exact fun same => entry.returnOutside _ region (same ▸ inside)
  · have validOffsets : ∀ x ∈ Discv5.LogDistance.X86_64.instructionSites, x.1 ∈ Discv5.LogDistance.X86_64.offsets := by decide +kernel
    have bounds : ∀ j ∈ Discv5.LogDistance.X86_64.offsets, j < Discv5.LogDistance.X86_64.byteImage.length := by decide +kernel
    have siteMember := validOffsets site member
    let d := BitVec.ofNat 64 site.1 - 8464#64
    refine ⟨d, ?_, ?_, ?_⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨site.1, siteMember, rfl⟩
    · rw [← pc, atPC, originPC]
      simp [d, childPC, childOffset, Discv5.Bucket.X86_64.target, BitVec.sub_sub,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm]
      bv_decide
    · have region : logCode initial ∈ codeRegions initial := by simp [codeRegions]
      have inside : (logCode initial).Contains current.rip := by
        rw [← pc, atPC, originPC]
        exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bounds site.1 siteMember)
      exact fun same => entry.returnOutside _ region (same ▸ inside)


theorem observe_pc (s : Cpu) (i : Instr) : (Discv5.Bucket.X86_64.observe s i).pc = s.rip := by
  cases i with
  | mk op len =>
    cases op <;> try rfl
    case mov sz dst src =>
      cases sz <;> cases dst <;> cases src <;> try rfl
      all_goals cases ‹GPR› <;> try rfl
      all_goals cases ‹GPR› <;> rfl
    case bin kind sz dst src =>
      cases kind <;> cases sz <;> cases dst <;> cases src <;> try rfl
      all_goals cases ‹GPR› <;> try rfl
      all_goals cases ‹GPR› <;> rfl
    case push sz src => cases sz <;> cases src <;> try rfl
    case pop sz dst => cases sz <;> cases dst <;> try rfl
    case call tgt => cases tgt <;> try rfl


theorem inline_bucket {g : Grants} {initial origin u v : Cpu}
    (entry : Entry g initial enr) (originPC : origin.rip = childPC initial.rip .bucket)
    {trace : List Discv5.Bucket.X86_64.Access}
    (run : Discv5.Bucket.X86_64.Replay origin.rip (Discv5.Bucket.X86_64.continuation origin) u trace v)
    (grants : ∀ e ∈ trace, Discv5.Bucket.X86_64.Granted (bucketAuthority g) origin e) :
    ∃ events, Replay initial.rip (continuation initial) u events v ∧ events.length = trace.length := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | @next current final instruction tail live inside fetched rest ih =>
    have first := (grants (Discv5.Bucket.X86_64.observe current instruction) (by exact List.mem_cons.mpr (Or.inl rfl))).1
    obtain ⟨d, member, pc, away⟩ := fetched_position entry originPC (observe_pc current instruction) first
    obtain ⟨caller, endpoint, equal, find, fits⟩ := outer_fetch_none initial.rip current d member pc
    have outer : linkedFetch initial.rip current = some instruction := by
      simp [linkedFetch, caller, endpoint, equal, find, fits, ← originPC, fetched]
    have tailGrants : ∀ e ∈ tail, Discv5.Bucket.X86_64.Granted (bucketAuthority g) origin e := by
      intro e member
      exact grants e (by simp [member])
    obtain ⟨events, path, length⟩ := ih tailGrants
    refine ⟨observe current instruction :: events, Replay.next live away outer path, ?_⟩
    simpa using congrArg Nat.succ length


theorem native_bucket_completed {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    ∃ result childTrace trace,
      Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result childTrace ∧
      Replay initial.rip (continuation initial) (bucketCallState initial found) trace result ∧
      trace.length = childTrace.length ∧ trace.length ≤ 60 ∧
      result.regs.rax = BitVec.ofNat 64 (Discv5.Bucket.reference (view initial).localId (decodedRecord initial enr).id) ∧
      result.rip = sitePC initial.rip ⟨46, by decide⟩ ∧ result.ms = none ∧
      result.regs.rsp = initial.regs.rsp - 88#64 ∧
      (∀ p, ¬(stack initial).Contains p → result.mem.read p = initial.mem.read p) := by
  obtain ⟨result, childTrace, complete, bound, value, pc, live, sp, grants, stable⟩ :=
    bucket_completed entry run equalDone done
  have base := (bucket_call_registers entry run equalDone done).2.2.2
  obtain ⟨trace, lifted, length⟩ := inline_bucket entry base complete.1 grants
  have resultPC := pc.trans (bucket_call_return initial found)
  have resultSP : result.regs.rsp = initial.regs.rsp - 88#64 := by
    rw [sp, (bucket_call_registers entry run equalDone done).2.2.1]
    have eq : 96#64 = 88#64 + 8#64 := by decide
    rw [eq, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have frame : ∀ p, ¬(stack initial).Contains p → result.mem.read p = initial.mem.read p := by
    intro p outside
    rw [stable p (by
      rw [(bucket_regions entry run equalDone done).2.2.2.2.1]
      intro hit
      exact outside ((stack_slice_nat entry (offset := 160) (width := 64) (by omega) (by omega)).2 p hit))]
    exact bucket_mem_outside entry run equalDone done outside
  rw [bucket_reference_original entry run equalDone done] at value
  exact ⟨result, childTrace, trace, complete, lifted, length, length ▸ bound,
    value, resultPC, live, resultSP, frame⟩


theorem bucket_result_frame {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    result.rip = sitePC initial.rip ⟨46, by decide⟩ ∧ result.ms = none ∧
    result.regs.rsp = initial.regs.rsp - 88#64 ∧
    ∀ p, ¬(stack initial).Contains p → result.mem.read p = initial.mem.read p := by
  have childEntry := bucket_entry entry run equalDone done
  have abi := X86_64.discv5_bucket.equal.abi (bucketAuthority g) _ _ _ childEntry bucketDone
  have stable := (X86_64.discv5_bucket.equal.memorySafety (bucketAuthority g) _ _ _ childEntry bucketDone).2
  refine ⟨abi.1.trans (bucket_call_return initial found), abi.2.1, ?_, ?_⟩
  · rw [abi.2.2.1, (bucket_call_registers entry run equalDone done).2.2.1]
    have eq : 96#64 = 88#64 + 8#64 := by decide
    rw [eq, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  · intro p outside
    rw [stable p (by
      rw [(bucket_regions entry run equalDone done).2.2.2.2.1]
      intro hit
      exact outside ((stack_slice_nat entry (offset := 160) (width := 64) (by omega) (by omega)).2 p hit))]
    exact bucket_mem_outside entry run equalDone done outside

theorem bucket_return_cursor {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Cursor initial ⟨46, by decide⟩ result := by
  have frame := bucket_result_frame entry run equalDone done bucketDone
  refine ⟨frame.1, frame.2.1, ?_⟩
  change memoryImage initial.rip result.mem = Image.x86_64
  have loaded := entry.ownImage
  change memoryImage initial.rip initial.mem = Image.x86_64 at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i inRange
  apply congrArg UInt8.ofBitVec
  apply frame.2.2.2
  intro inStack
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have ne : callerCode initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 449 = 192 at h; omega
  exact entry.stackSeparate (callerCode initial) (List.mem_append_right _ member) ne _ inStack
    (Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))


theorem bucket_return_registers {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    result.regs.r15 = scratchBase initial ∧ result.regs.rbx = enrBase initial ∧ result.regs.rbp = recordBase initial := by
  have abi := X86_64.discv5_bucket.equal.abi (bucketAuthority g) _ _ _ (bucket_entry entry run equalDone done) bucketDone
  have a := congrArg (fun c : Cpu => c.regs.r15) abi.2.2.2
  have b := congrArg (fun c : Cpu => c.regs.rbx) abi.2.2.2
  have c := congrArg (fun c : Cpu => c.regs.rbp) abi.2.2.2
  change result.regs.r15 = found.regs.r15 at a
  change result.regs.rbx = found.regs.rbx at b
  change result.regs.rbp = found.regs.rbp at c
  have regs := find_return_registers entry run equalDone done
  exact ⟨a.trans regs.1, b.trans regs.2.1, c.trans regs.2.2⟩

end Discv5.NodeAdd.X86_64
