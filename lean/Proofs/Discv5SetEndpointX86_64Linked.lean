import Proofs.Discv5SetEndpointX86_64CallSetup

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_write_word)
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def linked (s : Cpu) (caller : Address) (site : Site) (target : Address) : Cpu :=
  let ret := sitePC caller site + 5#64
  {s with rip := target, regs := s.regs.set .rsp (s.regs.rsp - 8#64), mem := s.mem.writeN (s.regs.rsp - 8#64) ret 8}

theorem linked_return (s : Cpu) (base : Address) (i : Site) (target : Address) :
    (linked s base i target).mem.readSize .q (linked s base i target).regs.rsp = sitePC base i+5#64 := by
  simp only [linked, Regs.set, Mem.readSize, Size.bytes]
  exact read_write_word _ _ _

theorem entry_opcode (base : Address) {i : Site} (site : EntryCall i) :
    ∃ delta, instructionAt i = ⟨.call (.rel delta),5⟩ ∧
      sitePC base i+5#64+delta = entrySetTarget base := by
  rcases site with rfl | rfl | rfl
  · exact ⟨-703#64, call_sites.1, (entry_targets base).1⟩
  · exact ⟨-757#64, call_sites.2.1, (entry_targets base).2.1⟩
  · exact ⟨-835#64, call_sites.2.2.2, (entry_targets base).2.2⟩

theorem entry_call_step {g : Grants} {initial s : Cpu} {i : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (site : EntryCall i) :
    Replay g initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip i,5,none,some (s.regs.rsp-8#64,8)⟩]
      (linked s initial.rip i (entrySetTarget initial.rip)) := by
  obtain ⟨d,opcode,address⟩ := entry_opcode initial.rip site
  refine retire_at entry cursor ?_ ?_
  · have target : canonical (entrySetTarget initial.rip) = true := by
      have inside : (entryCode initial).Contains (entrySetTarget initial.rip) := by
        have bound := entry.textValid (entryCode initial) (by simp [codeRegions])
        have member := offset_in (r:=entryCode initial) bound (i:=0) (by change 0 < 285; decide)
        change (entryCode initial).Contains (entrySetTarget initial.rip+0#64) at member
        rwa [BitVec.add_zero] at member
      exact (entry.textGranted (entryCode initial) (by simp [codeRegions]) _ inside).2
    have near : canonical (s.rip+BitVec.ofNat 64 5+d) := by
      rw [cursor.pc]
      exact address.symm ▸ target
    rw [opcode, step_call_rel d cursor.live near, cursor.pc]
    simp only [linked, Regs.get, Mem.writeSize, Size.bytes]
    rw [address]
    rfl
  · rw [opcode]
    change (⟨s.rip,5,none,some (s.regs.rsp-8#64,8)⟩ : Access) = _
    rw [cursor.pc]

theorem store_call_step {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 43 s) :
    Replay g initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 43,5,none,some (s.regs.rsp-8#64,8)⟩]
      (linked s initial.rip 43 (storeBETarget initial.rip)) := by
  refine retire_at entry cursor ?_ ?_
  · have target : canonical (storeBETarget initial.rip) = true := by
      have inside : (storeCode initial).Contains (storeBETarget initial.rip) := by
        have bound := entry.textValid (storeCode initial) (by simp [codeRegions])
        have member := offset_in (r:=storeCode initial) bound (i:=0) (by change 0 < 31; decide)
        change (storeCode initial).Contains (storeBETarget initial.rip+0#64) at member
        rwa [BitVec.add_zero] at member
      exact (entry.textGranted (storeCode initial) (by simp [codeRegions]) _ inside).2
    have near : canonical (s.rip+BitVec.ofNat 64 5+(-5871#64)) := by
      rw [cursor.pc]
      exact (store_target initial.rip).symm ▸ target
    rw [call_sites.2.2.1, step_call_rel _ cursor.live near, cursor.pc]
    simp only [linked, Regs.get, Mem.writeSize, Size.bytes]
    rw [store_target initial.rip]
    rfl
  · rw [call_sites.2.2.1]
    change (⟨s.rip,5,none,some (s.regs.rsp-8#64,8)⟩ : Access) = _
    rw [cursor.pc]

/-- Invoke the checked table-update contract at the actual linked call site. -/
theorem call_entry {g : Grants} {initial s : Cpu} {i : Site}
    (checked : Equal Discv5.EntrySet.X86_64.requirements)
    (entry : Entry g initial) (cursor : Cursor initial.rip i s) (site : EntryCall i)
    (ready : Discv5.EntrySet.X86_64.Entry g (linked s initial.rip i (entrySetTarget initial.rip))) :
    ∃ (t : Cpu) (child : List Discv5.EntrySet.X86_64.Event), Replay g initial.rip (continuation initial) s
      (.caller ⟨sitePC initial.rip i,5,none,some (s.regs.rsp-8#64,8)⟩ :: child.map Event.entrySet) t ∧
      Discv5.EntrySet.X86_64.Result (linked s initial.rip i (entrySetTarget initial.rip)) t ∧
      t.rip = sitePC initial.rip i + 5#64 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
      child.length ≤ 6500 ∧
      Discv5.EntrySet.X86_64.Completed (linked s initial.rip i (entrySetTarget initial.rip)) t child := by
  let v := linked s initial.rip i (entrySetTarget initial.rip)
  obtain ⟨t,child,native,bound,_⟩ := checked.termination.1 g v ready
  have returns : Discv5.EntrySet.X86_64.continuation v = sitePC initial.rip i + 5#64 :=
    linked_return s initial.rip i (entrySetTarget initial.rip)
  have path : Replay g initial.rip (continuation initial) v (child.map Event.entrySet) t := by
    simpa only [List.append_nil] using Replay.entrySet i site rfl returns ready native (.done t)
  have abi := checked.abi g v t child ready native
  refine ⟨t,child,(entry_call_step entry cursor site).append path,
    checked.reference.1 g v t child ready native, abi.1.trans returns, abi.2.1, ?_, bound, native⟩
  have rsp := abi.2.2.1
  change t.regs.rsp = s.regs.rsp - 8#64 + 8#64 at rsp
  simpa only [BitVec.sub_add_cancel] using rsp

/-- Invoke the checked big-endian store contract at the real native call site. -/
theorem call_store {g : Grants} {initial s : Cpu}
    (checked : Equal Discv5.StoreBE.X86_64.requirements)
    (entry : Entry g initial) (cursor : Cursor initial.rip 43 s)
    (ready : Discv5.StoreBE.X86_64.Entry (storeBETarget initial.rip)
      (linked s initial.rip 43 (storeBETarget initial.rip))) :
    ∃ (t : Cpu) (child : List Discv5.StoreBE.X86_64.Observation), Replay g initial.rip (continuation initial) s
      (.caller ⟨sitePC initial.rip 43,5,none,some (s.regs.rsp-8#64,8)⟩ :: child.map Event.storeBE) t ∧
      Discv5.StoreBE.X86_64.outputBytes t.mem
        (Discv5.StoreBE.X86_64.output (linked s initial.rip 43 (storeBETarget initial.rip))) =
        Discv5.StoreBE.ethlibEncode s.regs.rsi s.regs.rdx.toNat ∧
      t.rip = sitePC initial.rip 43 + 5#64 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
      child.length ≤ 68 ∧
      Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
        (linked s initial.rip 43 (storeBETarget initial.rip)) t child := by
  let v := linked s initial.rip 43 (storeBETarget initial.rip)
  obtain ⟨t,child,native,_⟩ := (checked.termination (storeBETarget initial.rip) v ready).1
  have returns : v.mem.readSize .q v.regs.rsp = sitePC initial.rip 43 + 5#64 :=
    linked_return s initial.rip 43 (storeBETarget initial.rip)
  have path : Replay g initial.rip (continuation initial) v (child.map Event.storeBE) t := by
    simpa only [List.append_nil] using Replay.storeBE rfl returns ready native (.done t)
  have abi := checked.abi (storeBETarget initial.rip) v t child ready native
  have progress := (checked.termination (storeBETarget initial.rip) v ready).2 t child native
  refine ⟨t,child,(store_call_step entry cursor).append path, ?_, abi.2.2.2.trans returns,
    progress.2.2, ?_, progress.2.1, native⟩
  · simpa [v,linked] using checked.reference (storeBETarget initial.rip) v t child ready native
  · have rsp := abi.2.2.1
    change t.regs.rsp = s.regs.rsp - 8#64 + 8#64 at rsp
    simpa only [BitVec.sub_add_cancel] using rsp

end Discv5.SetEndpoint.X86_64
