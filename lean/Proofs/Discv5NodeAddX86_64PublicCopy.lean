import Proofs.Discv5NodeAddX86_64PublicRefresh

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

open Discv5.Bucket.X86_64 (offset_in) in
open Discv5.Copy.X86_64 in
theorem copy_concrete {g : Discv5.Copy.X86_64.Grants} {s t : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.Copy.X86_64.Entry g s) (done : Discv5.Copy.X86_64.Completed s t trace) :
    trace = Discv5.Copy.X86_64.callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat := by
  have offsets : ∀ offset ∈ Discv5.Copy.X86_64.offsets, offset < Discv5.Copy.Image.x86_64.length := by decide +kernel
  have expected : Discv5.Copy.X86_64.Completed s (afterCall s) (callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat) := by
    refine ⟨replay s entry.live entry.dfClear entry.loaded entry.canonicalReturn ?_ ?_ ?_ ?_, rfl⟩
    · intro offset member equal
      change Discv5.Copy.X86_64.continuation s = (code s).base + BitVec.ofNat 64 offset at equal
      exact entry.externalReturn (equal ▸ offset_in entry.codeValid (offsets offset member))
    · intro i hi j hj equal
      exact entry.separateCode _ (offset_in entry.codeValid hj)
        (equal.symm ▸ offset_in entry.destinationValid hi)
    · intro i hi j hj equal
      exact entry.separateStack _ (offset_in entry.stackValid hj)
        (equal.symm ▸ offset_in entry.destinationValid hi)
    · intro i hi j hj equal
      exact entry.separate _ (offset_in entry.sourceValid hj)
        (equal.symm ▸ offset_in entry.destinationValid hi)
  exact (done.1.unique expected.1 done.2 expected.2).2

def copyEvents (s : Cpu) (dst src : Val) (n : Nat) : List Access :=
  (Discv5.Copy.X86_64.callTrace (childPC s.rip .copy) dst src (s.regs.rsp - 96#64) n).map copyAccess

def callEvent (s : Cpu) (site : Site) : Access :=
  ⟨sitePC s.rip site, 5, none, some (s.regs.rsp - 96#64,8)⟩

private theorem copy2_prepare_exact {g : Grants} {initial out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨92, by decide⟩ out) :
    Replay initial.rip (continuation initial) out
      [event initial.rip ⟨92, by decide⟩, event initial.rip ⟨93, by decide⟩, event initial.rip ⟨94, by decide⟩] (copy2Arg3 initial out) ∧
      Cursor initial ⟨95, by decide⟩ (copy2Arg3 initial out) := by
  obtain ⟨a, ac⟩ := cursor.leaAt (j := ⟨93, by decide⟩) entry .rdi .r12 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨93, by decide⟩ (copy2Arg1 initial out) at ac
  obtain ⟨b, bc⟩ := ac.leaAt (j := ⟨94, by decide⟩) entry .rsi .rbx 32 4 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨94, by decide⟩ (copy2Arg2 initial out) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨95, by decide⟩) entry .rdx 33 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨95, by decide⟩ (copy2Arg3 initial out) at cc
  exact ⟨(a.append b).append c, cc⟩

private theorem copy3_prepare_exact {g : Grants} {initial out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨96, by decide⟩ out) :
    Replay initial.rip (continuation initial) out
      [event initial.rip ⟨96, by decide⟩, event initial.rip ⟨97, by decide⟩, event initial.rip ⟨98, by decide⟩] (copy3Arg3 initial out) ∧
      Cursor initial ⟨99, by decide⟩ (copy3Arg3 initial out) := by
  obtain ⟨a, ac⟩ := cursor.leaAt (j := ⟨97, by decide⟩) entry .rdi .r12 72 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨97, by decide⟩ (copy3Arg1 initial out) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨98, by decide⟩) entry .rsi .rsp 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨98, by decide⟩ (copy3Arg2 initial out) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨99, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨99, by decide⟩ (copy3Arg3 initial out) at cc
  exact ⟨(a.append b).append c, cc⟩

private theorem copy4_prepare_exact {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨105, by decide⟩ (fieldLoad3 initial ready s)) :
    Replay initial.rip (continuation initial) (fieldLoad3 initial ready s)
      [event initial.rip ⟨105, by decide⟩, event initial.rip ⟨106, by decide⟩] (copy4Arg initial ready s) ∧
      Cursor initial ⟨107, by decide⟩ (copy4Arg initial ready s) := by
  obtain ⟨a, ac⟩ := cursor.addRegistersAt (j := ⟨106, by decide⟩) entry .rsi .rbp (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨106, by decide⟩ (copy4Offset initial ready s) at ac
  obtain ⟨b, bc⟩ := ac.leaAt (j := ⟨107, by decide⟩) entry .rdi .r12 144 8 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨107, by decide⟩ (copy4Arg initial ready s) at bc
  exact ⟨a.append b, bc⟩

theorem copy2_return_exact {g : Grants} {initial ready prior final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready prior)
    (cursor : Cursor initial ⟨92, by decide⟩ prior)
    (complete : Discv5.Copy.X86_64.Completed (copy2Call initial prior) final trace) :
    Replay initial.rip (continuation initial) prior
      ([event initial.rip ⟨92, by decide⟩, event initial.rip ⟨93, by decide⟩, event initial.rip ⟨94, by decide⟩, callEvent initial ⟨95, by decide⟩]
      ++ copyEvents initial (ready.regs.r12 + 32#64) (enrBase initial + 32#64) 33) final := by
  have setup := copy2_prepare_exact entry cursor
  have call := native_copy2_call entry setup.2
  have regs := copy2_registers facts
  have access : observe (copy2Arg3 initial prior) (instructionAt ⟨95, by decide⟩) =
      callEvent initial ⟨95, by decide⟩ := by
    change (⟨(copy2Arg3 initial prior).rip,5,none,some ((copy2Call initial prior).regs.rsp,8)⟩ : Access) = _
    rw [setup.2.pc, regs.2.2.2.1]
    rfl
  rw [access] at call
  have path := (copy2_actual_granted entry zeroFacts facts complete).1
  have traceEq := copy_concrete (copy2_entry entry zeroFacts facts) complete
  rw [traceEq, regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1] at path
  exact (setup.1.append call).append path

theorem copy3_return_exact {g : Grants} {initial ready prior final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready prior)
    (cursor : Cursor initial ⟨96, by decide⟩ prior)
    (complete : Discv5.Copy.X86_64.Completed (copy3Call initial prior) final trace) :
    Replay initial.rip (continuation initial) prior
      ([event initial.rip ⟨96, by decide⟩, event initial.rip ⟨97, by decide⟩, event initial.rip ⟨98, by decide⟩, callEvent initial ⟨99, by decide⟩]
      ++ copyEvents initial (ready.regs.r12 + 72#64) (initial.regs.rsp - 88#64) 32) final := by
  have setup := copy3_prepare_exact entry cursor
  have call := native_copy3_call entry setup.2
  have regs := copy3_registers facts
  have access : observe (copy3Arg3 initial prior) (instructionAt ⟨99, by decide⟩) =
      callEvent initial ⟨99, by decide⟩ := by
    change (⟨(copy3Arg3 initial prior).rip,5,none,some ((copy3Call initial prior).regs.rsp,8)⟩ : Access) = _
    rw [setup.2.pc, regs.2.2.2.1]
    rfl
  rw [access] at call
  have path := (copy3_actual_granted entry zeroFacts facts complete).1
  have traceEq := copy_concrete (copy3_entry entry zeroFacts facts) complete
  rw [traceEq, regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1] at path
  exact (setup.1.append call).append path

def fieldEvents (s : Cpu) (slot : Val) : List Access :=
  [⟨sitePC s.rip ⟨100, by decide⟩,4,some (enrBase s + 72#64,8),none⟩,
   ⟨sitePC s.rip ⟨101, by decide⟩,5,none,some (slot + 112#64,8)⟩,
   ⟨sitePC s.rip ⟨102, by decide⟩,4,some (recordBase s + 16#64,8),none⟩,
   ⟨sitePC s.rip ⟨103, by decide⟩,8,none,some (slot + 136#64,8)⟩,
   ⟨sitePC s.rip ⟨104, by decide⟩,4,some (recordBase s + 8#64,8),none⟩]

theorem install_fields_exact {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) (cursor : Cursor initial ⟨100, by decide⟩ s)
    (slot : s.regs.r12 = ready.regs.r12) (source : s.regs.rbx = enrBase initial)
    (record : s.regs.rbp = recordBase initial) :
    Replay initial.rip (continuation initial) s (fieldEvents initial ready.regs.r12) (fieldLoad3 initial ready s) ∧
      Cursor initial ⟨105, by decide⟩ (fieldLoad3 initial ready s) := by
  obtain ⟨a, ac⟩ := cursor.loadAt (j := ⟨101, by decide⟩) entry .rax (relative .rbx 72) 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨101, by decide⟩ (fieldLoad1 initial s) at ac
  have addr1 : (relative .r12 112).addr (fieldLoad1 initial s) ((fieldLoad1 initial s).rip + 5#64) = ready.regs.r12 + 112#64 := by
    simp [relative, Ea.addr, Ea.offset, fieldLoad1, movePC, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q, slot]
  obtain ⟨b, bc⟩ := ac.wordStoreAt (j := ⟨102, by decide⟩) entry .rax (relative .r12 112) (ready.regs.r12 + 112#64) 5
    (by decide +kernel) rfl addr1 (by decide +kernel) (by simpa using slot_word_outside entry facts (off:=112) (by decide))
  change Cursor initial ⟨102, by decide⟩ (fieldStore1 initial ready s) at bc
  obtain ⟨c, cc⟩ := bc.loadAt (j := ⟨103, by decide⟩) entry .rdx (relative .rbp 16) 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨103, by decide⟩ (fieldLoad2 initial ready s) at cc
  have addr2 : (relative .r12 136).addr (fieldLoad2 initial ready s) ((fieldLoad2 initial ready s).rip + 8#64) = ready.regs.r12 + 136#64 := by
    simp [relative, Ea.addr, Ea.offset, fieldLoad2, fieldStore1, fieldLoad1, wordStore, movePC, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q, slot]
  obtain ⟨d, dc⟩ := cc.wordStoreAt (j := ⟨104, by decide⟩) entry .rdx (relative .r12 136) (ready.regs.r12 + 136#64) 8
    (by decide +kernel) rfl addr2 (by decide +kernel) (by simpa using slot_word_outside entry facts (off:=136) (by decide))
  change Cursor initial ⟨104, by decide⟩ (fieldStore2 initial ready s) at dc
  obtain ⟨e, ec⟩ := dc.loadAt (j := ⟨105, by decide⟩) entry .rsi (relative .rbp 8) 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨105, by decide⟩ (fieldLoad3 initial ready s) at ec
  have read1 : (relative .rbx 72).addr s (s.rip + 4#64) = enrBase initial + 72#64 := by
    simp [relative, Ea.addr, Ea.offset, Regs.get, source]
  have read2 : (relative .rbp 16).addr (fieldStore1 initial ready s)
      ((fieldStore1 initial ready s).rip + 4#64) = recordBase initial + 16#64 := by
    simp [relative, Ea.addr, Ea.offset, Regs.get, fieldStore1, fieldLoad1, wordStore, movePC,
      Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q, record]
  have read3 : (relative .rbp 8).addr (fieldStore2 initial ready s)
      ((fieldStore2 initial ready s).rip + 4#64) = recordBase initial + 8#64 := by
    simp [relative, Ea.addr, Ea.offset, Regs.get, fieldStore2, fieldLoad2, fieldStore1, fieldLoad1,
      wordStore, movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q, record]
  change Replay initial.rip (continuation initial) s
    [⟨sitePC initial.rip ⟨100, by decide⟩, 4, some ((relative .rbx 72).addr s (s.rip + 4#64),8),none⟩]
    (fieldLoad1 initial s) at a
  change Replay initial.rip (continuation initial) (fieldStore1 initial ready s)
    [⟨sitePC initial.rip ⟨102, by decide⟩, 4, some ((relative .rbp 16).addr (fieldStore1 initial ready s)
      ((fieldStore1 initial ready s).rip + 4#64),8), none⟩] (fieldLoad2 initial ready s) at c
  change Replay initial.rip (continuation initial) (fieldStore2 initial ready s)
    [⟨sitePC initial.rip ⟨104, by decide⟩, 4, some ((relative .rbp 8).addr (fieldStore2 initial ready s)
      ((fieldStore2 initial ready s).rip + 4#64),8), none⟩] (fieldLoad3 initial ready s) at e
  rw [read1] at a
  rw [read2] at c
  rw [read3] at e
  exact ⟨(((a.append b).append c).append d).append e, ec⟩

theorem copy4_return_exact {g : Grants} {initial ready prior final : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready prior)
    (cursor : Cursor initial ⟨100, by decide⟩ prior)
    (record : prior.regs.rbp = recordBase initial)
    (complete : Discv5.Copy.X86_64.Completed (copy4Call initial ready prior) final trace) :
    Replay initial.rip (continuation initial) prior
      (fieldEvents initial ready.regs.r12 ++
        [event initial.rip ⟨105, by decide⟩, event initial.rip ⟨106, by decide⟩, callEvent initial ⟨107, by decide⟩] ++
        copyEvents initial (ready.regs.r12 + 144#64) (payloadBase initial) (recordLength initial)) final := by
  have fields := install_fields_exact entry zeroFacts cursor facts.slot facts.source record
  have setup := copy4_prepare_exact entry fields.2
  have call := native_copy4_call entry setup.2
  have regs := copy4_registers entry zeroFacts facts record
  have access : observe (copy4Arg initial ready prior) (instructionAt ⟨107, by decide⟩) =
      callEvent initial ⟨107, by decide⟩ := by
    change (⟨(copy4Arg initial ready prior).rip,5,none,some ((copy4Call initial ready prior).regs.rsp,8)⟩ : Access) = _
    rw [setup.2.pc, regs.2.2.2.1]
    rfl
  rw [access] at call
  have path := (copy4_actual_granted entry zeroFacts facts record complete).1
  have traceEq := copy_concrete (copy4_entry entry zeroFacts facts record) complete
  rw [traceEq, regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1] at path
  simpa only [List.append_assoc] using (((fields.1.append setup.1).append call).append path)

theorem install_finish_exact {g : Grants} {initial result : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨108, by decide⟩ result)
    (stackEq : result.regs.rsp = initial.regs.rsp - 88#64)
    (saved : ∀ i < 6, result.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (link : result.mem.readSize .q initial.regs.rsp = continuation initial) :
    ∃ finished, Replay initial.rip (continuation initial) result
      ([event initial.rip ⟨108, by decide⟩, event initial.rip ⟨109, by decide⟩] ++ returnEvents initial) finished ∧
      finished.rip = continuation initial := by
  obtain ⟨move, mc⟩ := cursor.moveAt (j := ⟨109, by decide⟩) entry .rax .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨109, by decide⟩ (installReturn initial result) at mc
  have stack' : (installReturn initial result).regs.rsp = initial.regs.rsp - 88#64 := stackEq
  have saved' : ∀ i < 6, (installReturn initial result).mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i) := saved
  have link' : (installReturn initial result).mem.readSize .q initial.regs.rsp = continuation initial := link
  obtain ⟨finished, tail, rip⟩ := finish_exact entry mc stack' saved' link'
  exact ⟨finished, move.append tail, rip⟩

theorem refresh_enter_copy_exact {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (allowed : last.regs.rax ≠ 0#64) :
    Replay initial.rip (continuation initial) last
      (refreshDecisionEvents initial ++ [event initial.rip ⟨42, by decide⟩])
      ((refreshResultTest initial last).setRip (sitePC initial.rip ⟨88, by decide⟩)) ∧
      Cursor initial ⟨88, by decide⟩ ((refreshResultTest initial last).setRip (sitePC initial.rip ⟨88, by decide⟩)) := by
  have branch := refresh_result_decision_exact entry run equalDone done accepted fitsDone
  dsimp only at branch
  simp only [allowed, if_false] at branch
  obtain ⟨path, cursor⟩ := branch
  let s := (refreshResultTest initial last).setRip (sitePC initial.rip ⟨42, by decide⟩)
  have effect : step (instructionAt ⟨42, by decide⟩) s = s.setRip (sitePC initial.rip ⟨88, by decide⟩) := by
    change step ⟨.jmp (.rel 185), 5⟩ s = _
    have edge : s.rip + 5#64 + (185 : Address) = sitePC initial.rip ⟨88, by decide⟩ := by
      rw [cursor.pc, BitVec.add_assoc, site_add _ ⟨42, by decide⟩ ⟨88, by decide⟩ (5#64 + (185 : Address)) (by decide +kernel)]
    have live : s.ms = none := cursor.live
    have can : canonical (s.rip + 5#64 + (185 : Address)) = true := by
      rw [edge]; exact site_canonical entry _
    rw [step_jmp_rel 185 live can, edge]
    rfl
  have obs : observe s (instructionAt ⟨42, by decide⟩) = event initial.rip ⟨42, by decide⟩ := by
    change (⟨s.rip, 5, none, none⟩ : Access) = _
    unfold event
    rw [cursor.pc]
    rfl
  have jump := cursor.instruction entry effect obs
  have finish : Cursor initial ⟨88, by decide⟩ (s.setRip (sitePC initial.rip ⟨88, by decide⟩)) := ⟨rfl, cursor.live, cursor.image⟩
  exact ⟨path.append jump, finish⟩

theorem refresh_copy1_prepare_exact {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨88, by decide⟩ ready) :
    Replay initial.rip (continuation initial) ready
      [event initial.rip ⟨88, by decide⟩, event initial.rip ⟨89, by decide⟩, event initial.rip ⟨90, by decide⟩]
      (refreshCopy1Arg3 initial ready final) ∧
      Cursor initial ⟨91, by decide⟩ (refreshCopy1Arg3 initial ready final) := by
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨89, by decide⟩) entry .rdi .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨89, by decide⟩ (refreshCopy1Arg1 initial ready final) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨90, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨90, by decide⟩ (refreshCopy1Arg2 initial ready final) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨91, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨91, by decide⟩ (refreshCopy1Arg3 initial ready final) at cc
  exact ⟨(a.append b).append c, cc⟩

def refreshCopyEvents (s : Cpu) (slot : Val) : List Access :=
  refreshDecisionEvents s ++
    [event s.rip ⟨42, by decide⟩, event s.rip ⟨88, by decide⟩, event s.rip ⟨89, by decide⟩,
      event s.rip ⟨90, by decide⟩, callEvent s ⟨91, by decide⟩] ++
    copyEvents s slot (enrBase s) 32 ++
    [event s.rip ⟨92, by decide⟩, event s.rip ⟨93, by decide⟩, event s.rip ⟨94, by decide⟩, callEvent s ⟨95, by decide⟩] ++
    copyEvents s (slot + 32#64) (enrBase s + 32#64) 33 ++
    [event s.rip ⟨96, by decide⟩, event s.rip ⟨97, by decide⟩, event s.rip ⟨98, by decide⟩, callEvent s ⟨99, by decide⟩] ++
    copyEvents s (slot + 72#64) (s.regs.rsp - 88#64) 32 ++
    fieldEvents s slot ++
    [event s.rip ⟨105, by decide⟩, event s.rip ⟨106, by decide⟩, callEvent s ⟨107, by decide⟩] ++
    copyEvents s (slot + 144#64) (payloadBase s) (recordLength s) ++
    [event s.rip ⟨108, by decide⟩, event s.rip ⟨109, by decide⟩] ++ returnEvents s

theorem public_refresh_copy_events {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (slot : Val) : refreshCopyEvents a slot = refreshCopyEvents b slot := by
  simp only [refreshCopyEvents, refreshDecisionEvents, callEvent, copyEvents, fieldEvents, same.pc,
    same.sp, same.enrAddress, same.recordAddress, same.payloadAddress, same.payloadLength, public_return_events same]

theorem refresh_copy_exact {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (selected : findIndex initial enr = some i) (allowed : last.regs.rax ≠ 0#64) :
    ∃ finished, Replay initial.rip (continuation initial) last
      (refreshCopyEvents initial (slotAddress (view initial) i)) finished ∧
      finished.rip = continuation initial := by
  have zeroFacts := refresh_zero_ready entry run equalDone done accepted fitsDone selected
  have facts0 := refresh_copy1_facts entry run equalDone done accepted fitsDone selected
  obtain ⟨before, cursor0⟩ := refresh_enter_copy_exact entry run equalDone done accepted fitsDone allowed
  change Cursor initial ⟨88, by decide⟩ (refreshCopyReady initial last) at cursor0
  obtain ⟨setup1, callCursor⟩ := refresh_copy1_prepare_exact (final := final) entry cursor0
  have call := native_refresh_copy1_call entry callCursor
  obtain ⟨first, firstTrace, steps, firstDone, native, nativeLength, _, live1, _, _⟩ := refresh_copy1_completed entry zeroFacts facts0
  have firstRun := (refresh_copy1_actual_granted entry zeroFacts facts0 firstDone).1
  have traceEq := copy_concrete (refresh_copy1_entry entry zeroFacts facts0) firstDone
  have regs0 := refresh_copy1_registers facts0
  rw [traceEq, regs0.1, regs0.2.1, regs0.2.2.1, regs0.2.2.2.1, regs0.2.2.2.2.1] at firstRun
  have access : observe (refreshCopy1Arg3 initial (refreshCopyReady initial last) final) (instructionAt ⟨91, by decide⟩) =
      callEvent initial ⟨91, by decide⟩ := by
    change (⟨(refreshCopy1Arg3 initial (refreshCopyReady initial last) final).rip,5,none,some
      ((refreshCopy1Call initial (refreshCopyReady initial last) final).regs.rsp,8)⟩ : Access) = _
    rw [callCursor.pc, regs0.2.2.2.1]
    rfl
  rw [access] at call
  have cursor1 := refresh_copy1_return_cursor entry zeroFacts facts0 firstDone live1
  have facts1 := refresh_copy2_ready entry zeroFacts facts0 firstDone live1
  have regs := refresh_return_nonvolatile entry run equalDone done accepted fitsDone
  have record : (refreshCopyReady initial last).regs.rbp = recordBase initial := by
    simpa [refreshCopyReady, refreshResultTest, refreshResultSlot, refreshResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set] using regs.2.2.1
  have record1 := refresh_copy1_record entry zeroFacts facts0 firstDone record
  obtain ⟨second, secondTrace, steps2, done2, run2, copyLength2, _, live2, _, _⟩ := copy2_completed entry zeroFacts facts1
  have run2' := copy2_return_exact entry zeroFacts facts1 cursor1 done2
  have next2 := copy2_return_cursor entry zeroFacts facts1 done2 live2
  have facts2 := copy3_ready entry zeroFacts facts1 done2 live2
  have record2 := copy2_record entry zeroFacts facts1 done2 record1
  obtain ⟨third, thirdTrace, steps3, done3, run3, copyLength3, _, live3, _, _⟩ := copy3_completed entry zeroFacts facts2
  have run3' := copy3_return_exact entry zeroFacts facts2 next2 done3
  have next3 := copy3_return_cursor entry zeroFacts facts2 done3 live3
  have facts3 := copy4_ready entry zeroFacts facts2 done3 live3
  have record3 := copy3_record entry zeroFacts facts2 done3 record2
  obtain ⟨fourth, fourthTrace, steps4, done4, run4, copyLength4, _, live4, _, copiedPayload⟩ := copy4_completed entry zeroFacts facts3 record3
  have child4 := copy4_return_exact entry zeroFacts facts3 next3 record3 done4
  have next4 := copy4_return_cursor entry zeroFacts facts3 record3 done4 live4
  have saved := refresh_saved entry run zeroFacts facts0 facts1 facts2 facts3 record3 firstDone done2 done3 done4
    (fun p hp => refresh_ready_above entry run equalDone done accepted fitsDone hp)
  have sp := (copy4_registers entry zeroFacts facts3 record3).2.2.2.1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ (copy4_entry entry zeroFacts facts3 record3) done4
  have fourthStack : fourth.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, sp]; bv_decide
  obtain ⟨finished, exit, rip⟩ := install_finish_exact entry next4 fourthStack saved.1 saved.2
  have selectedAddress := (refresh_selected_bucket entry run equalDone done selected).1
  have slot : (refreshCopyReady initial last).regs.r12 = slotAddress (view initial) i := by
    simpa [refreshCopyReady, refreshResultTest, refreshResultSlot, refreshResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set, regs.1] using selectedAddress
  have path := (((((((before.append setup1).append call).append firstRun).append run2').append run3').append child4).append exit)
  refine ⟨finished, ?_, rip⟩
  simpa only [refreshCopyEvents, copyEvents, slot, List.append_assoc] using path

theorem public_known_phase {ga gb : Grants} {a b ua ub ta tb fa fb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (selectedA : findIndex a left = some i) (selectedB : findIndex b right = some i)
    (acceptedA : (Discv5.ENREndpoint.reference (inputFields a)).1 ≠ 0#64)
    (acceptedB : (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64) :
    ∃ ra rb events,
      Replay a.rip (continuation a) fa events ra ∧ Replay b.rip (continuation b) fb events rb ∧
      ra.rip = continuation a ∧ rb.rip = continuation b := by
  have range : i < 442 := find_in_range (table := view a) (record := decodedRecord a left) selectedA
  have presentA : fa.regs.rax ≠ 0#64 := by
    rw [(refresh_selected_bucket entryA runA equalA findA selectedA).1]
    exact find_slot_nonzero entryA range
  have presentB : fb.regs.rax ≠ 0#64 := by
    rw [(refresh_selected_bucket entryB runB equalB findB selectedB).1]
    exact find_slot_nonzero entryB range
  have sequence := public_known_sequence entryA entryB same runA runB equalA equalB findA findB selectedA selectedB
  by_cases staleA : (knownLoaded a fa).regs.rcx.toNat ≤
      ((knownLoaded a fa).mem.readSize .q ((knownLoaded a fa).regs.r12 + 112#64)).toNat
  · obtain ⟨ra, pathA, returnedA⟩ := known_retained_exact entryA runA equalA findA presentA selectedA staleA
    obtain ⟨rb, pathB, returnedB⟩ := known_retained_exact entryB runB equalB findB presentB selectedB (sequence.mp staleA)
    refine ⟨ra, rb, _, pathA, ?_, returnedA, returnedB⟩
    rw [public_known_compare_events same, public_return_events same, same.pc]
    exact pathB
  · have newerB : ¬ (knownLoaded b fb).regs.rcx.toNat ≤
        ((knownLoaded b fb).mem.readSize .q ((knownLoaded b fb).regs.r12 + 112#64)).toNat :=
      fun staleB => staleA (sequence.mpr staleB)
    obtain ⟨la, lb, ca, cb, prefixTrace, fitsA, fitsB, beforeA, beforeB, result⟩ :=
      public_refresh_fits_phase entryA entryB same runA runB equalA equalB findA findB selectedA selectedB
        presentA presentB staleA newerB acceptedA acceptedB
    by_cases denied : la.regs.rax = 0#64
    · obtain ⟨ra, tailA, returnedA⟩ := refresh_denied_exact entryA runA equalA findA acceptedA fitsA denied
      obtain ⟨rb, tailB, returnedB⟩ := refresh_denied_exact entryB runB equalB findB acceptedB fitsB (result.symm.trans denied)
      have fullB := beforeB.append tailB
      refine ⟨ra, rb, _, beforeA.append tailA, ?_, returnedA, returnedB⟩
      simpa only [refreshDecisionEvents, public_return_events same, same.pc] using fullB
    · have allowedB : lb.regs.rax ≠ 0#64 := fun zero => denied (result.trans zero)
      obtain ⟨ra, tailA, returnedA⟩ := refresh_copy_exact entryA runA equalA findA acceptedA fitsA selectedA denied
      obtain ⟨rb, tailB, returnedB⟩ := refresh_copy_exact entryB runB equalB findB acceptedB fitsB selectedB allowedB
      refine ⟨ra, rb, _, beforeA.append tailA, ?_, returnedA, returnedB⟩
      rw [public_slot_address same, public_refresh_copy_events same]
      exact beforeB.append tailB

end Discv5.NodeAdd.X86_64
