import Proofs.Discv5NodeAddX86_64ZeroEntry

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem zero_fetch_instruction {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Zero.X86_64.fetch base s = some i) :
    i ∈ Discv5.Zero.X86_64.instructions := by
  unfold Discv5.Zero.X86_64.fetch at fetched
  dsimp only at fetched

  split at fetched
  · unfold Discv5.Zero.X86_64.decode at fetched
    split at fetched <;> simp_all [Discv5.Zero.X86_64.instructions]
  · contradiction

private def zeroDeltas : List Val :=
  Discv5.Zero.X86_64.offsets.map (fun off => BitVec.ofNat 64 off - 8528#64)

private theorem zero_outer_fetch_none (base : Val) (s : Cpu) (d : Val)
    (member : d ∈ zeroDeltas) (pc : s.rip = base + d) :
    fetch base s = none ∧ Discv5.ENREndpoint.X86_64.fetch (childPC base .endpoint) s = none ∧
    Discv5.Model.ByteEqual.X86_64.fetch (childPC base .equal) s = none ∧
    Discv5.NodeFind.X86_64.fetch (childPC base .find) s = none ∧
    Discv5.IPFits.X86_64.fetch (childPC base .fits) s = none ∧
    Discv5.Bucket.X86_64.fetch (childPC base .bucket) s = none := by
  have ownAbsent : d.toNat ∉ offsets := by
    have all : (zeroDeltas.all (fun d => decide (d.toNat ∉ offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have endpointAbsent : (d + 1840#64).toNat ∉ Discv5.ENREndpoint.X86_64.offsets := by
    have all : (zeroDeltas.all (fun d => decide ((d + 1840#64).toNat ∉ Discv5.ENREndpoint.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have equalAbsent : Discv5.Model.ByteEqual.X86_64.siteAt (d + 8512#64).toNat = none := by
    have all : (zeroDeltas.all (fun d => decide (Discv5.Model.ByteEqual.X86_64.siteAt (d + 8512#64).toNat = none))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have findOutside : ¬(d + 816#64).toNat < Discv5.NodeFind.Image.x86_64.length := by
    have all : (zeroDeltas.all (fun d => decide (¬(d + 816#64).toNat < Discv5.NodeFind.Image.x86_64.length))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have fitsAbsent : (d + 320#64).toNat ∉ Discv5.IPFits.X86_64.offsets := by
    have all : (zeroDeltas.all (fun d => decide ((d + 320#64).toNat ∉ Discv5.IPFits.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have lanAbsent : (d + 592#64).toNat ∉ Discv5.IPLAN.X86_64.offsets := by
    have all : (zeroDeltas.all (fun d => decide ((d + 592#64).toNat ∉ Discv5.IPLAN.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have prefixAbsent : Discv5.Model.PrefixEqual.X86_64.siteAt (d + 400#64).toNat = none := by
    have all : (zeroDeltas.all (fun d => decide (Discv5.Model.PrefixEqual.X86_64.siteAt (d + 400#64).toNat = none))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have bucketOutside : ¬(d + 880#64).toNat < Discv5.Bucket.X86_64.image.length := by
    have all : (zeroDeltas.all (fun d => decide (¬(d + 880#64).toNat < Discv5.Bucket.X86_64.image.length))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have logBeyond : Discv5.LogDistance.X86_64.byteImage.length ≤ (d + 8464#64).toNat := by
    have all : (zeroDeltas.all (fun d => decide (Discv5.LogDistance.X86_64.byteImage.length ≤ (d + 8464#64).toNat))) = true := by decide +kernel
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
  constructor
  · unfold Discv5.NodeFind.X86_64.fetch
    rw [pc, show childPC base .find = base - 816#64 from rfl, delta, if_neg findOutside]
    have target : Discv5.NodeFind.X86_64.target (base - 816#64) = base - 8512#64 := by
      simp [Discv5.NodeFind.X86_64.target, BitVec.sub_sub]
    rw [target]
    unfold Discv5.Model.ByteEqual.X86_64.fetch
    rw [pc, delta, equalAbsent]
    rfl
  constructor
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
      fitsAbsent, if_false, Option.orElse_none]
    rw [show (320#64 + 272#64) = 592#64 from rfl,
      show (320#64 + 80#64) = 400#64 from rfl]
    simp only [lanAbsent, prefixAbsent, if_false, Option.orElse_none]
    rfl
  · unfold Discv5.Bucket.X86_64.fetch
    rw [pc, show childPC base .bucket = base - 880#64 from rfl, delta, if_neg bucketOutside]
    have target : Discv5.Bucket.X86_64.target (base - 880#64) = base - 8464#64 := by
      simp [Discv5.Bucket.X86_64.target, BitVec.sub_sub]
    rw [target]
    unfold Discv5.LogDistance.X86_64.fetch
    rw [pc, delta]
    have gone : ((Discv5.LogDistance.X86_64.memoryImage (base - 8464#64) s.mem).drop (d + 8464#64).toNat) = [] := by
      apply List.drop_eq_nil_of_le
      simpa [Discv5.LogDistance.X86_64.memoryImage] using logBeyond
    rw [gone]
    rfl

theorem zero_fetch_position {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Zero.X86_64.fetch (childPC base .zero) s = some i) :
    ∃ off ∈ Discv5.Zero.X86_64.offsets,
      s.rip = childPC base .zero + BitVec.ofNat 64 off ∧
      (BitVec.ofNat 64 off - 8528#64) ∈ zeroDeltas := by
  have off : (s.rip - childPC base .zero).toNat ∈ Discv5.Zero.X86_64.offsets := by
    unfold Discv5.Zero.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · assumption
    · contradiction
  refine ⟨_, off, ?_, ?_⟩
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · exact List.mem_map.mpr ⟨_, off, rfl⟩

theorem inline_zero {g : Grants} {initial u v : Cpu} (entry : Entry g initial enr)
    {trace : List Discv5.Zero.X86_64.Observation} {stop : Address}
    (run : Discv5.Zero.X86_64.Retires (childPC initial.rip .zero) stop u trace v) :
    ∃ events, Replay initial.rip (continuation initial) u events v ∧ events.length = trace.length := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | @next current final instruction tail live inside fetched rest ih =>
    obtain ⟨off, offMember, here, member⟩ := zero_fetch_position fetched
    let d := BitVec.ofNat 64 off - 8528#64
    have pc : current.rip = initial.rip + d := by
      rw [here]
      simp only [d, childPC, childOffset, BitVec.sub_eq_add_neg]
      ac_rfl
    have region : childCode initial .zero ∈ codeRegions initial := by simp [codeRegions]
    have bound : ∀ off ∈ Discv5.Zero.X86_64.offsets, off < Discv5.Zero.X86_64.image.length := by decide +kernel
    have pos : (childCode initial .zero).Contains current.rip := by
      rw [here]
      exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bound off offMember)
    have away : current.rip ≠ continuation initial := fun same => entry.returnOutside _ region (same ▸ pos)
    obtain ⟨caller, endpoint, equal, find, fits, bucket⟩ := zero_outer_fetch_none initial.rip current d member pc
    have absent : Discv5.Model.NodeCount.X86_64.siteAt (d + 704#64).toNat = none := by
      have all : (zeroDeltas.all (fun d => decide (Discv5.Model.NodeCount.X86_64.siteAt (d + 704#64).toNat = none))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all d member)
    have count : Discv5.Model.NodeCount.X86_64.fetch (childPC initial.rip .count) current = none := by
      unfold Discv5.Model.NodeCount.X86_64.fetch
      rw [pc, show childPC initial.rip .count = initial.rip - 704#64 from rfl,
        show initial.rip + d - (initial.rip - 704#64) = d + 704#64 from by
          simpa using relative_difference initial.rip d 0#64 704#64, absent]
      rfl
    have outer : linkedFetch initial.rip current = some instruction := by
      simp [linkedFetch, caller, endpoint, equal, find, fits, bucket, count, fetched]
    obtain ⟨events, path, length⟩ := ih
    refine ⟨observe current instruction :: events, Replay.next live away outer path, ?_⟩
    simpa using congrArg Nat.succ length

def zeroAccess (e : Discv5.Zero.X86_64.Observation) : Access :=
  ⟨e.fetch, e.width, e.read, e.write.map (fun a => (a,1))⟩

theorem zero_observe {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Zero.X86_64.fetch base s = some i) :
    observe s i = zeroAccess (Discv5.Zero.X86_64.observe s i) := by
  have member := zero_fetch_instruction fetched
  simp only [Discv5.Zero.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;>
    simp [observe, zeroAccess, Discv5.Zero.X86_64.observe, Discv5.Zero.X86_64.loadCounter,
      Discv5.Zero.X86_64.clear, Discv5.Zero.X86_64.zeroBytes, Discv5.Zero.X86_64.setResult,
      Discv5.Zero.X86_64.ret] <;> split <;> rfl

theorem inline_zero_exact {g : Grants} {initial u v : Cpu} (entry : Entry g initial enr)
    {trace : List Discv5.Zero.X86_64.Observation} {stop : Address}
    (run : Discv5.Zero.X86_64.Retires (childPC initial.rip .zero) stop u trace v) :
    Replay initial.rip (continuation initial) u (trace.map zeroAccess) v := by
  induction run with
  | done => exact .done _
  | @next current final instruction tail live inside fetched rest ih =>
    obtain ⟨off, offMember, here, member⟩ := zero_fetch_position fetched
    let d := BitVec.ofNat 64 off - 8528#64
    have pc : current.rip = initial.rip + d := by
      rw [here]
      simp only [d, childPC, childOffset, BitVec.sub_eq_add_neg]
      ac_rfl
    have region : childCode initial .zero ∈ codeRegions initial := by simp [codeRegions]
    have bound : ∀ off ∈ Discv5.Zero.X86_64.offsets, off < Discv5.Zero.X86_64.image.length := by decide +kernel
    have pos : (childCode initial .zero).Contains current.rip := by
      rw [here]
      exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bound off offMember)
    have away : current.rip ≠ continuation initial := fun same => entry.returnOutside _ region (same ▸ pos)
    obtain ⟨caller, endpoint, equal, find, fits, bucket⟩ := zero_outer_fetch_none initial.rip current d member pc
    have absent : Discv5.Model.NodeCount.X86_64.siteAt (d + 704#64).toNat = none := by
      have all : (zeroDeltas.all (fun d => decide (Discv5.Model.NodeCount.X86_64.siteAt (d + 704#64).toNat = none))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all d member)
    have count : Discv5.Model.NodeCount.X86_64.fetch (childPC initial.rip .count) current = none := by
      unfold Discv5.Model.NodeCount.X86_64.fetch
      rw [pc, show childPC initial.rip .count = initial.rip - 704#64 from rfl,
        show initial.rip + d - (initial.rip - 704#64) = d + 704#64 from by
          simpa using relative_difference initial.rip d 0#64 704#64, absent]
      rfl
    have outer : linkedFetch initial.rip current = some instruction := by
      simp [linkedFetch, caller, endpoint, equal, find, fits, bucket, count, fetched]
    simpa only [List.map_cons, ← zero_observe fetched] using Replay.next live away outer ih

theorem native_zero_completed {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) :
    ∃ (final : Cpu) (events : List Access),
      Replay initial.rip (continuation initial) (zeroCallState initial ready) events final ∧
      events.length = 453 ∧ final.rip = sitePC initial.rip ⟨78, by decide⟩ ∧ final.ms = none ∧
      final.regs.rsp = initial.regs.rsp - 88#64 ∧
      (∀ p, final.mem.read p = Discv5.Zero.reference (zeroCallState initial ready).mem.read ready.regs.r12 448 p) := by
  have ce := zero_entry entry facts
  have regs := zero_call_registers facts
  obtain ⟨final, trace, complete, alive, length⟩ := (X86_64.discv5_zero.equal.termination (zeroAuthority g) _ ce).1
  have reference := X86_64.discv5_zero.equal.reference (zeroAuthority g) _ _ _ ce complete
  have abi := X86_64.discv5_zero.equal.abi (zeroAuthority g) _ _ _ ce complete
  have path := complete.1
  rw [regs.2.2.2.1] at path
  obtain ⟨events, lifted, size⟩ := inline_zero entry path
  have count : events.length = 453 := by rw [size, length, regs.2.1]; decide +kernel
  have stack : final.regs.rsp = initial.regs.rsp - 88#64 := by
    rw [abi.2.1, regs.2.2.1]
    bv_decide
  refine ⟨final, events, lifted, count, abi.2.2.trans (zero_call_return initial ready), alive, stack, ?_⟩
  intro p
  simpa [regs.1, regs.2.1] using reference.2 p

theorem zero_completed {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) :
    ∃ (final : Cpu) (trace : List Discv5.Zero.X86_64.Observation),
      Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace ∧
      trace.length = 453 ∧ final.rip = sitePC initial.rip ⟨78, by decide⟩ ∧ final.ms = none ∧
      final.regs.rsp = initial.regs.rsp - 88#64 ∧
      final.regs.r12 = ready.regs.r12 ∧ final.regs.r13 = ready.regs.r13 ∧
      final.regs.r14 = ready.regs.r14 ∧ final.regs.r15 = ready.regs.r15 ∧
      final.regs.rbx = ready.regs.rbx ∧ final.regs.rbp = ready.regs.rbp ∧ final.flags.df = false ∧
      (∀ p, final.mem.read p = Discv5.Zero.reference (zeroCallState initial ready).mem.read ready.regs.r12 448 p) := by
  have ce := zero_entry entry facts
  have regs := zero_call_registers facts
  obtain ⟨final, trace, complete, alive, length⟩ := (X86_64.discv5_zero.equal.termination (zeroAuthority g) _ ce).1
  have reference := X86_64.discv5_zero.equal.reference (zeroAuthority g) _ _ _ ce complete
  have abi := X86_64.discv5_zero.equal.abi (zeroAuthority g) _ _ _ ce complete
  have count : trace.length = 453 := by rw [length, regs.2.1]; decide +kernel
  have stack : final.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, regs.2.2.1]; bv_decide
  have r12 := congrArg (fun c : Cpu => c.regs.r12) abi.1
  have r13 := congrArg (fun c : Cpu => c.regs.r13) abi.1
  have r14 := congrArg (fun c : Cpu => c.regs.r14) abi.1
  have r15 := congrArg (fun c : Cpu => c.regs.r15) abi.1
  have rbx := congrArg (fun c : Cpu => c.regs.rbx) abi.1
  have rbp := congrArg (fun c : Cpu => c.regs.rbp) abi.1
  have df := congrArg (fun c : Cpu => c.flags.df) abi.1
  simp [Discv5.Zero.X86_64.kept, zeroCallState, zeroArg2, zeroArg1, selectedSlotState,
    slotTested, slotZeroed, testRegister, zeroRegister, movePC, Cpu.push, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView_q] at r12 r13 r14 r15 rbx rbp
  change final.flags.df = (zeroCallState initial ready).flags.df at df
  refine ⟨final, trace, complete, count, abi.2.2.trans (zero_call_return initial ready), alive, stack,
    r12, r13, r14, r15, rbx, rbp, df.trans regs.2.2.2.2.1, ?_⟩
  intro p
  simpa [regs.1, regs.2.1] using reference.2 p

theorem zero_return_cursor {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) : Cursor initial ⟨78, by decide⟩ final := by
  have ce := zero_entry entry facts
  have regs := zero_call_registers facts
  refine ⟨complete.2.trans (zero_call_return initial ready), live, ?_⟩
  change memoryImage initial.rip final.mem = Image.x86_64
  rw [← entry.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)
  have slot := zero_slot_region entry facts
  have outside : ¬(Discv5.Zero.X86_64.outputExtent (zeroCallState initial ready)).Contains
      (initial.rip + BitVec.ofNat 64 i) := by
    intro hit
    apply entry.portableSeparate (tableLoan initial) (by simp) (callerCode initial)
      (List.mem_append_right _ member) _ _ pos
    apply slot.2
    simpa [Discv5.Zero.X86_64.outputExtent, regs.1, regs.2.1] using hit
  rw [(X86_64.discv5_zero.equal.memorySafety (zeroAuthority g) _ _ _ ce complete).2 _ outside]
  apply zero_mem_outside entry facts
  intro hit
  have ne : callerCode initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 449 = 192 at h; omega
  exact entry.stackSeparate _ (List.mem_append_right _ member) ne _ hit pos

end Discv5.NodeAdd.X86_64
