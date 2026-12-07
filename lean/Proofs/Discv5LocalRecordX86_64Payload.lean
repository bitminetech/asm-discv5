import Proofs.Discv5LocalRecordX86_64Capacity
import Proofs.Discv5ActionX86_64Reserve

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less offset_in writeN_outside)
open Discv5.Action.X86_64 (region_subset)

set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

def writeAt (s : Cpu) (p value pc : Address) : Cpu :=
  {s with mem := s.mem.writeSize .q p value, rip := pc}

theorem frame_write {s : Cpu} {m : Mem} {p : Address}
    (frame : AuthorityFrame s m) (span : Span (stack s) p 8 ∨ Span (bufferLoan s) p 8)
    (value : Address) : AuthorityFrame s (m.writeSize .q p value) := by
  intro a noStack noBuffer
  unfold Mem.writeSize
  rw [writeN_outside, frame _ noStack noBuffer]
  intro i hi equal
  exact span.elim (fun own => noStack (equal ▸ own i hi)) (fun own => noBuffer (equal ▸ own i hi))

def offsetStored (s : Cpu) : Cpu := writeAt (successStart s) (bufferRoot s + 8#64) 24 (sitePC s.rip 17)
def countStored (s : Cpu) : Cpu := writeAt (offsetStored s) (bufferRoot s + 16#64) (lengthWord s) (sitePC s.rip 18)
def copyDst (s : Cpu) : Cpu := registerAt (countStored s) .rdi (payload s).base (sitePC s.rip 19)
def copySrc (s : Cpu) : Cpu := registerAt (copyDst s) .rsi (origin s).base (sitePC s.rip 20)
def copyArgs (s : Cpu) : Cpu := registerAt (copySrc s) .rdx (lengthWord s) (sitePC s.rip 21)

def copyEntryState (s : Cpu) : Cpu :=
  let u := copyArgs s
  {u with
    regs := u.regs.set .rsp (spillAddress s 8)
    mem := u.mem.writeSize .q (spillAddress s 8) (sitePC s.rip 22)
    rip := copyPC s.rip}

def payloadTrace (s : Cpu) : List Access :=
  [writeAccess s 16 (bufferRoot s + 8#64), writeAccess s 17 (bufferRoot s + 16#64),
    plain s 18, plain s 19, plain s 20, writeAccess s 21 (spillAddress s 8)]

theorem payload_frames {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    AuthorityFrame s (offsetStored s).mem ∧ AuthorityFrame s (countStored s).mem ∧
      AuthorityFrame s (copyEntryState s).mem := by
  have room : 24 + originSize s ≤ bufferSize s := fits
  have h := private_frame entry 6 (by decide)
  have a : AuthorityFrame s (offsetStored s).mem :=
    frame_write h (.inr (group_span entry.bufferValid (off := 8) (n := 8) (by change _ ≤ bufferSize s; omega))) _
  have b : AuthorityFrame s (countStored s).mem :=
    frame_write a (.inr (group_span entry.bufferValid (off := 16) (n := 8) (by change _ ≤ bufferSize s; omega))) _
  exact ⟨a, b, frame_write b (.inl (spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8))) _⟩

theorem lea_at {g : Grants} {s u : Cpu} (entry : Entry g s) (frame : AuthorityFrame s u.mem)
    (i j : Site) (live : u.ms = none) (pc : u.rip = sitePC s.rip i)
    (dst : GPR) (ea : Ea) (n : Nat) (op : instructions[i]! = ⟨.lea .q dst ea, n⟩)
    (next : offsets[i]! + n = offsets[j]!) (unlocked : ea.lock = false)
    (a : Address) (address : ea.offset u (sitePC s.rip j) = a) :
    Replay s.rip (continuation s) u [plain s i] (registerAt u dst a (sitePC s.rip j)) := by
  apply run_site entry frame i live pc
  · rw [op, step_lea (s := u) (len := n) .q dst ea live unlocked, pc, adjacent _ i j n next, address]
    simp [registerAt]
  · simp [plain, observe, Discv5.Action.X86_64.observe, op, pc]

theorem set_header {g : Grants} {s : Cpu} (entry : Entry g s) :
    Replay s.rip (continuation s) (successStart s) [writeAccess s 16 (bufferRoot s + 8#64)] (offsetStored s) := by
  apply run_site (u := successStart s) entry (private_frame entry 6 (by decide)) 16 entry.running rfl
  · let u := successStart s
    let target : Ea := {base := some .rbp, disp := 8}
    change step ⟨.mov .q (.mem target) (.imm 24), 8⟩ u = _
    have stopped : u.ms = none := entry.running
    have address : target.addr u (u.rip + 8#64) = bufferRoot s + 8#64 := by
      change bufferRoot s + 0#64 + 8#64 = _
      rw [BitVec.add_zero]
    simp only [step, Cpu.stopped, stopped, Option.isSome_none]
    change (u.writeMem .q (target.addr u (u.rip + 8#64)) 24).setRip (u.rip + 8#64) = _
    rw [address, show u.rip + 8#64 = sitePC s.rip 17 from adjacent _ 16 17 8 rfl]
    rfl
  · change (⟨sitePC s.rip 16, 8, none, some (bufferRoot s + 0#64 + 8#64, 8)⟩ : Access) = _
    rw [BitVec.add_zero]
    rfl

theorem set_count {g : Grants} {s : Cpu} (entry : Entry g s) (frame : AuthorityFrame s (offsetStored s).mem) :
    Replay s.rip (continuation s) (offsetStored s) [writeAccess s 17 (bufferRoot s + 16#64)] (countStored s) := by
  apply run_site (u := offsetStored s) entry frame 17 entry.running rfl
  · let u := offsetStored s
    let target : Ea := {base := some .rbp, disp := 16}
    change step ⟨.mov .q (.mem target) (.reg .r12), 4⟩ u = _
    rw [step_mov_mem_reg (s := u) (len := 4) .q target .r12 entry.running rfl]
    have address : target.addr u (u.rip + 4#64) = bufferRoot s + 16#64 := by
      change bufferRoot s + 0#64 + 16#64 = _
      rw [BitVec.add_zero]
    rw [address, show u.rip + 4#64 = sitePC s.rip 18 from adjacent _ 17 18 4 rfl]
    simp only [Cpu.getReg, Value.trunc_q]
    rfl
  · change (⟨sitePC s.rip 17, 4, none, some (bufferRoot s + 0#64 + 16#64, 8)⟩ : Access) = _
    rw [BitVec.add_zero]
    rfl

theorem enter_copy {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    Replay s.rip (continuation s) (successStart s) (payloadTrace s) (copyEntryState s) := by
  obtain ⟨a, b, _⟩ := payload_frames entry fits
  have d := lea_at (u := countStored s) entry b 18 19 entry.running rfl .rdi
    {base := some .rbp, disp := 24} 4 rfl rfl rfl (payload s).base (by
      change bufferRoot s + 0#64 + 24#64 = _
      rw [BitVec.add_zero]
      rfl)
  have p := lea_at (u := copyDst s) entry b 19 20 entry.running rfl .rsi
    {base := some .rbx, disp := 192} 7 rfl rfl rfl (origin s).base (by
      change stateRoot s + 0#64 + 192#64 = _
      rw [BitVec.add_zero]
      rfl)
  have n := register_move (u := copySrc s) entry b 20 21 entry.running rfl .rdx .r12 3 rfl rfl
  have canonicalCopy : canonical (copyPC s.rip) = true := by
    have h := offset_in (entry.codeValid (copyCode s) (by simp [textRegions])) (by decide : 0 < 9)
    have inside : (copyCode s).Contains (copyPC s.rip) := by
      change (copyCode s).Contains ((copyCode s).base + 0#64) at h
      simpa only [BitVec.add_zero] using h
    exact (entry.codeGrant (copyCode s) (by simp [textRegions]) _ inside).2
  have invoke : step instructions[21]! (copyArgs s) = copyEntryState s := by
    change step ⟨.call (.rel (-2606#64)), 5⟩ (copyArgs s) = _
    refine (step_call_rel (s := copyArgs s) (len := 5) (-2606#64) entry.running
      ((copy_target s.rip).symm ▸ canonicalCopy)).trans ?_
    change {copyArgs s with
      mem := (copyArgs s).mem.writeSize .q (spillAddress s 7 - 8#64) (sitePC s.rip 21 + 5#64),
      regs := (copyArgs s).regs.set .rsp (spillAddress s 7 - 8#64),
      rip := sitePC s.rip 21 + 5#64 + (-2606#64)} = _
    rw [copy_target, adjacent _ 21 22 5 rfl, spill_one_less]
    rfl
  have call := run_site (u := copyArgs s) entry b 21 entry.running rfl (writeAccess s 21 (spillAddress s 8)) invoke (by
    change (⟨sitePC s.rip 21, 5, none, some (spillAddress s 7 - 8#64, 8)⟩ : Access) = _
    rw [spill_one_less]
    rfl)
  exact (set_header entry).append ((set_count entry a).append (d.append (p.append (n.append call))))

end Discv5.LocalRecord.X86_64
