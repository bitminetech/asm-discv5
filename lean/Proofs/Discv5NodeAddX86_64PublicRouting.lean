import Proofs.Discv5NodeAddX86_64PublicTrace

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def bucketPrelude (s : Cpu) : List Access :=
  [event s.rip ⟨27, by decide⟩, event s.rip ⟨28, by decide⟩, event s.rip ⟨29, by decide⟩,
   ⟨sitePC s.rip ⟨43, by decide⟩,4,some (scratchBase s+8#64,8),none⟩,
   event s.rip ⟨44, by decide⟩, ⟨sitePC s.rip ⟨45, by decide⟩,5,none,some (s.regs.rsp-96#64,8)⟩]

theorem bucket_prelude {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (absent : findIndex initial enr = none) :
    Replay initial.rip (continuation initial) found (bucketPrelude initial) (bucketCallState initial found) := by
  have zero : found.regs.rax = 0#64 := (find_result_none entry run equalDone done).2 absent
  obtain ⟨before, _, _⟩ := find_result_test entry run equalDone done
  have branch := find_decision entry run equalDone done
  simp only [zero, if_pos] at branch
  have cursor : Cursor initial ⟨43, by decide⟩ (absentState initial found) := branch.2
  have regs := find_return_registers entry run equalDone done
  have mem := find_return_state entry run equalDone done
  have address : ({base := some .r15, disp := 8} : Ea).addr (absentState initial found)
      ((absentState initial found).rip + 4#64) = scratchBase initial + 8#64 := by
    simp [Ea.addr, Ea.offset, absentState, findResultTest, findResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set, regs.1]
  obtain ⟨load, loaded⟩ := cursor.loadAt (j := ⟨44, by decide⟩) entry .rdi
    {base := some .r15, disp := 8} 4 (by decide +kernel) rfl (by decide +kernel)
  rw [address] at load loaded
  change found.mem.readSize .q (scratchBase initial + 8#64) = stateBase initial at mem
  have mem' : (absentState initial found).mem.readSize .q (scratchBase initial + 8#64) = stateBase initial := mem
  rw [mem'] at load loaded
  change Cursor initial ⟨44, by decide⟩ (bucketArg1 initial found) at loaded
  have bx : (bucketArg1 initial found).regs.get .rbx = enrBase initial := by
    simpa [bucketArg1, absentState, findResultTest, findResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set] using regs.2.1
  obtain ⟨move, next⟩ := loaded.moveAt (j := ⟨45, by decide⟩) entry .rsi .rbx 3
    (by decide +kernel) (by decide +kernel)
  rw [bx] at move next
  change Cursor initial ⟨45, by decide⟩ (bucketArg2 initial found) at next
  have call := native_bucket_call entry run equalDone done absent
  have observed : observe (bucketArg2 initial found) (instructionAt ⟨45, by decide⟩) =
      ⟨sitePC initial.rip ⟨45, by decide⟩,5,none,some (initial.regs.rsp-96#64,8)⟩ := by
    change (⟨(bucketArg2 initial found).rip,5,none,some (found.regs.rsp-8#64,8)⟩ : Access) = _
    rw [next.pc, (find_result_frame entry run equalDone done).2.1, BitVec.sub_sub]
    rfl
  simpa only [bucketPrelude, observed, List.append_assoc] using ((((before.append branch.1).append load).append move).append call)

theorem bucket_id_words {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    {i : Nat} (within : i < 4) :
    Discv5.LogDistance.X86_64.idWord (bucketCallState initial found).mem
      (Discv5.Bucket.X86_64.localId (bucketCallState initial found)).base i =
      Discv5.LogDistance.X86_64.idWord initial.mem (stateBase initial+72#64) i ∧
    Discv5.LogDistance.X86_64.idWord (bucketCallState initial found).mem
      (Discv5.Bucket.X86_64.candidateId (bucketCallState initial found)).base i =
      Discv5.LogDistance.X86_64.idWord initial.mem (enrBase initial) i := by
  have region := bucket_regions entry run equalDone done
  rw [region.2.2.1, region.2.2.2.1]
  unfold Discv5.LogDistance.X86_64.idWord
  constructor
  · apply congrArg (Value.bswap .q)
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j hj
    apply bucket_mem_outside entry run equalDone done
    intro hit
    have member : stateHeader initial ∈ readRegions initial := by simp [readRegions]
    have ne : stateHeader initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 2096 = 192 at h; omega
    apply entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit
    rw [BitVec.add_assoc, BitVec.add_assoc, show 72#64 = BitVec.ofNat 64 72 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 72+(8*i+j) < 2096 by omega)
  · apply congrArg (Value.bswap .q)
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j hj
    apply bucket_mem_outside entry run equalDone done
    intro hit
    have member : enrInput initial ∈ readRegions initial := by simp [readRegions]
    have ne : enrInput initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 128 = 192 at h; omega
    apply entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 8*i+j < 128 by omega)

theorem id_public_word {a b : Mem} {p q : Val}
    (same : Discv5.LogDistance.X86_64.readNodeId a p = Discv5.LogDistance.X86_64.readNodeId b q)
    {i : Nat} (within : i < 4) :
    Discv5.LogDistance.X86_64.idWord a p i = Discv5.LogDistance.X86_64.idWord b q i := by
  unfold Discv5.LogDistance.X86_64.idWord
  apply congrArg (Value.bswap .q)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have splitBit : 8 * (j / 8) + j % 8 = j := by omega
  have k : j / 8 < 8 := by omega
  have r : j % 8 < 8 := by omega
  have withinByte : 8 * i + j / 8 < 32 := by omega
  have idByte := congrArg (fun id => idBytes id (8 * i + j / 8)) same
  dsimp only at idByte
  rw [node_id_at _ _ withinByte, node_id_at _ _ withinByte] at idByte
  change (a.readN (p + BitVec.ofNat 64 (8*i)) 8).getLsbD j =
    (b.readN (q + BitVec.ofNat 64 (8*i)) 8).getLsbD j
  rw [← splitBit, Discv5.Bucket.X86_64.readN_bit a _ 8 (j/8) (j%8) k r (by omega),
    Discv5.Bucket.X86_64.readN_bit b _ 8 (j/8) (j%8) k r (by omega),
    BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (fun byte => byte.getLsbD (j%8)) idByte

theorem public_bucket_child {ga gb : Grants} {a b ua ub ta tb fa fb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb) :
    Discv5.Bucket.X86_64.SamePublic (bucketCallState a fa) (bucketCallState b fb) := by
  have ra := bucket_call_registers entryA runA equalA findA
  have rb := bucket_call_registers entryB runB equalB findB
  have ga := bucket_regions entryA runA equalA findA
  have gb := bucket_regions entryB runB equalB findB
  refine ⟨by rw [ra.2.2.2, rb.2.2.2, same.pc], by rw [ra.2.2.1, rb.2.2.1, same.sp],
    by rw [bucket_call_return, bucket_call_return, same.pc], ?_, ?_, ?_⟩
  · rw [ga.2.2.1, gb.2.2.1, same.stateAddress]
  · rw [ga.2.2.2.1, gb.2.2.2.1, same.enrAddress]
  · intro i within
    have wa := bucket_id_words entryA runA equalA findA within
    have wb := bucket_id_words entryB runB equalB findB within
    rw [wa.1, wa.2, wb.1, wb.2]
    exact ⟨id_public_word same.localId within, id_public_word same.nodeId within⟩

theorem public_bucket_phase {ga gb : Grants} {a b ua ub ta tb fa fb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (absentA : findIndex a left = none) (absentB : findIndex b right = none) :
    ∃ ra rb ea eb events,
      Discv5.Bucket.X86_64.Completed (bucketCallState a fa) ra ea ∧
      Discv5.Bucket.X86_64.Completed (bucketCallState b fb) rb eb ∧
      Replay a.rip (continuation a) fa events ra ∧ Replay b.rip (continuation b) fb events rb ∧
      ra.regs.rax = rb.regs.rax := by
  obtain ⟨ra, ca, _, completedA, _⟩ := native_bucket_completed entryA runA equalA findA
  obtain ⟨rb, cb, _, completedB, _⟩ := native_bucket_completed entryB runB equalB findB
  obtain ⟨_, actualA, _, _, rfl⟩ := bucket_completed_granted entryA runA equalA findA completedA
  obtain ⟨_, actualB, _, _, rfl⟩ := bucket_completed_granted entryB runB equalB findB completedB
  have pub := public_bucket_child entryA entryB same runA runB equalA equalB findA findB
  have shared := X86_64.discv5_bucket.equal.disclosure (bucketAuthority ga) (bucketAuthority gb)
    _ _ _ _ _ _ (bucket_entry entryA runA equalA findA) (bucket_entry entryB runB equalB findB)
    pub completedA completedB
  have fullA := (bucket_prelude entryA runA equalA findA absentA).append actualA
  have fullB := (bucket_prelude entryB runB equalB findB absentB).append actualB
  have prelude : bucketPrelude a = bucketPrelude b := by
    have scratch : scratchBase a = scratchBase b := same.scratch
    simp only [bucketPrelude, same.pc, same.sp, scratch]
  refine ⟨ra, rb, ca, cb, _, completedA, completedB, fullA, ?_, shared.2.2⟩
  rw [prelude, shared.1, pub.1]
  exact fullB

theorem public_fits_child {ga gb : Grants} {a b ua ub ta tb fa fb ra rb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access} {ba bb : List Discv5.Bucket.X86_64.Access}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (bucketA : Discv5.Bucket.X86_64.Completed (bucketCallState a fa) ra ba)
    (bucketB : Discv5.Bucket.X86_64.Completed (bucketCallState b fb) rb bb)
    (bucketEq : ra.regs.rax = rb.regs.rax) :
    Discv5.IPFits.X86_64.PublicEq (fitsCallState a ra) (fitsCallState b rb) := by
  have ra := fits_call_registers entryA runA equalA findA bucketA
  have rb := fits_call_registers entryB runB equalB findB bucketB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ra.2.2.2.2.2, rb.2.2.2.2.2, same.pc]
  · rw [ra.2.2.2.2.1, rb.2.2.2.2.1, same.sp]
  · rw [fits_call_return, fits_call_return, same.pc]
  · simp only [Discv5.IPFits.X86_64.context, ra.1, rb.1, same.scratch]
  · rw [fits_stateBase entryA runA equalA findA bucketA,
      fits_stateBase entryB runB equalB findB bucketB, same.stateAddress]
  · simp only [Discv5.IPFits.X86_64.candidateBase, ra.2.1, rb.2.1, same.sp]
  · rw [fits_policy entryA runA equalA findA bucketA,
      fits_policy entryB runB equalB findB bucketB, same.policy]
  · rw [fits_candidate entryA runA equalA findA bucketA,
      fits_candidate entryB runB equalB findB bucketB]
    exact congrArg (fun x => subnetEndpoint x.2) (public_endpoint_agrees entryA entryB same)
  · rw [ra.2.2.1, rb.2.2.1, bucketEq]
  · rw [ra.2.2.2.1, rb.2.2.2.1]
  · intro i fit
    rw [fits_slot entryA runA equalA findA bucketA fit, fits_slot entryB runB equalB findB bucketB fit]
    have slot := same.slots i fit
    rw [public_slot_address same, slot.marker, slot.bucket, slot.endpoint]

def fitsPrelude (s : Cpu) : List Access :=
  [event s.rip ⟨46, by decide⟩, event s.rip ⟨47, by decide⟩, event s.rip ⟨48, by decide⟩,
    event s.rip ⟨49, by decide⟩, event s.rip ⟨50, by decide⟩,
    ⟨sitePC s.rip ⟨51, by decide⟩,5,none,some (s.regs.rsp-96#64,8)⟩]

theorem fits_prelude {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Replay initial.rip (continuation initial) result (fitsPrelude initial) (fitsCallState initial result) := by
  have setup := fits_prepare_exact entry run equalDone done bucketDone
  have call := native_fits_call entry run equalDone done bucketDone
  have access : observe (fitsArg5 initial result) (instructionAt ⟨51, by decide⟩) =
      ⟨sitePC initial.rip ⟨51, by decide⟩,5,none,some (initial.regs.rsp-96#64,8)⟩ := by
    change (⟨(fitsArg5 initial result).rip,5,none,some ((fitsCallState initial result).regs.rsp,8)⟩ : Access) = _
    rw [setup.2.pc, (fits_call_registers entry run equalDone done bucketDone).2.2.2.2.1]
  rw [access] at call
  exact setup.1.append call

theorem public_fits_phase {ga gb : Grants} {a b ua ub ta tb fa fb ra rb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access} {ba bb : List Discv5.Bucket.X86_64.Access}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (bucketA : Discv5.Bucket.X86_64.Completed (bucketCallState a fa) ra ba)
    (bucketB : Discv5.Bucket.X86_64.Completed (bucketCallState b fb) rb bb)
    (bucketEq : ra.regs.rax = rb.regs.rax)
    (acceptedA : (Discv5.ENREndpoint.reference (inputFields a)).1 ≠ 0#64)
    (acceptedB : (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64) :
    ∃ ra' rb' ea eb events,
      Discv5.IPFits.X86_64.Completed (fitsCallState a ra) ra' ea ∧
      Discv5.IPFits.X86_64.Completed (fitsCallState b rb) rb' eb ∧
      Replay a.rip (continuation a) ra events ra' ∧ Replay b.rip (continuation b) rb events rb' ∧
      ra'.regs.rax = rb'.regs.rax := by
  obtain ⟨ra', ca, _, completedA, _⟩ := native_fits_completed entryA runA equalA findA bucketA acceptedA
  obtain ⟨rb', cb, _, completedB, _⟩ := native_fits_completed entryB runB equalB findB bucketB acceptedB
  have actualA := fits_completed_granted entryA runA equalA findA bucketA acceptedA completedA
  have actualB := fits_completed_granted entryB runB equalB findB bucketB acceptedB completedB
  have pub := public_fits_child entryA entryB same runA runB equalA equalB findA findB bucketA bucketB bucketEq
  have shared := X86_64.discv5_ip_fits.equal.disclosure (fitsAuthority ga) (fitsAuthority gb)
    _ _ _ _ _ _ (fits_entry entryA runA equalA findA bucketA acceptedA)
    (fits_entry entryB runB equalB findB bucketB acceptedB) pub completedA completedB
  have fullA := (fits_prelude entryA runA equalA findA bucketA).append actualA.1
  have fullB := (fits_prelude entryB runB equalB findB bucketB).append actualB.1
  have prelude : fitsPrelude a = fitsPrelude b := by simp only [fitsPrelude, same.pc, same.sp]
  refine ⟨ra', rb', ca, cb, _, completedA, completedB, fullA, ?_, shared.2.1⟩
  rw [prelude, shared.1]
  exact fullB

theorem finish_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨109, by decide⟩ s)
    (stack : s.regs.rsp = initial.regs.rsp - 88#64)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (link : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    ∃ finished, Replay initial.rip (continuation initial) s
      (event initial.rip ⟨109, by decide⟩ :: returnEvents initial) finished ∧
      finished.rip = continuation initial := by
  have release := release_frame entry cursor
  let adjusted := releaseFrame s (sitePC initial.rip ⟨110, by decide⟩)
  have sp : adjusted.regs.rsp = spillAddress initial 6 := by
    change s.regs.rsp + 40#64 = _
    rw [stack]
    change (initial.regs.rsp - 88#64) + 40#64 = initial.regs.rsp - 48#64
    bv_decide
  have zero : afterPop initial adjusted 0 = adjusted := by
    change {adjusted with regs := {adjusted.regs with rsp := spillAddress initial 6}} = _
    rw [← sp]
  have endPath := finish entry release.2.live release.2.image saved link
  change Replay initial.rip (continuation initial) (afterPop initial adjusted 0) _ (finishState initial adjusted) at endPath
  rw [zero] at endPath
  exact ⟨_, release.1.append endPath, rfl⟩

theorem admission_denied_tail_exact {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (inputFields initial)).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (denied : last.regs.rax = 0#64) :
    ∃ finished, Replay initial.rip (continuation initial) last
      ([event initial.rip ⟨52, by decide⟩, event initial.rip ⟨53, by decide⟩, event initial.rip ⟨109, by decide⟩] ++
        returnEvents initial) finished ∧ finished.rip = continuation initial := by
  have ⟨test, _, _⟩ := fits_result_test entry run equalDone done bucketDone accepted fitsDone
  have branch := fits_decision entry run equalDone done bucketDone accepted fitsDone
  simp only [denied, if_pos] at branch
  let s := (fitsResultTest initial last).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p := by
    intro p hp
    have away := above_disjoint entry hp
    exact fits_result_above entry run equalDone done bucketDone accepted fitsDone away.1 away.2.1 away.2.2
  have saved := saved_from_above entry run prior
  have sp : s.regs.rsp = initial.regs.rsp - 88#64 := (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.1
  obtain ⟨finished, execution, rip⟩ := finish_exact entry branch.2 sp saved.1 saved.2
  exact ⟨finished, (test.append branch.1).append execution, rip⟩

end Discv5.NodeAdd.X86_64
