import Proofs.Discv5MsgFinishX86_64Prepare
import Proofs.Discv5RLPHeaderEthLib

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less call_effect read_write_word offset_in)

set_option maxRecDepth 4096

abbrev CheckedHeader := RLPHeader.X86_64.EqualStatement
abbrev CheckedCopy := Discv5.Baseline.Equal Copy.X86_64.requirements

def callEvent (s : Cpu) (i : Site) : Access :=
  ⟨sitePC s.rip i, 5, none, some (spillAddress s 8, 8)⟩

def enterChild (s : Cpu) (target resume : Address) : Cpu :=
  (s.push .q resume).setRip target

theorem child_stack {initial s : Cpu} {target resume : Address} (stack : s.regs.rsp = spillAddress initial 7) :
    (enterChild s target resume).regs.rsp = spillAddress initial 8 := by
  change s.regs.rsp - 8#64 = spillAddress initial 8
  rw [stack, spill_one_less]

theorem child_memory {initial s : Cpu} {target resume : Address} (stack : s.regs.rsp = spillAddress initial 7) :
    (enterChild s target resume).mem = s.mem.writeSize .q (spillAddress initial 8) resume := by
  change s.mem.writeSize .q (s.regs.rsp - 8#64) resume = _
  rw [stack, spill_one_less]

theorem child_link {initial s : Cpu} {target resume : Address} (stack : s.regs.rsp = spillAddress initial 7) :
    (enterChild s target resume).mem.readSize .q (enterChild s target resume).regs.rsp = resume := by
  rw [child_stack stack, child_memory stack, read_write_word]

theorem child_frame {auth : Authority} {initial s : Cpu} (entry : Entry auth initial)
    {target resume : Address} (frame : StackFrame initial s.mem) (stack : s.regs.rsp = spillAddress initial 7) :
    StackFrame initial (enterChild s target resume).mem :=
  (child_memory stack).symm ▸ frame.call entry resume

theorem child_stack_valid {auth : Authority} {initial : Cpu} (entry : Entry auth initial) :
    (Region.mk (spillAddress initial 8) 8).Valid := by
  change (spillAddress initial 8).toNat + 8 ≤ 2^64
  rw [slot_nat entry (by decide : 8 ≤ 8)]
  have lower := entry.stackLower
  have top := initial.regs.rsp.isLt
  omega

theorem child_stack_aligned {auth : Authority} {initial : Cpu} (entry : Entry auth initial) :
    (spillAddress initial 8).toNat % 16 = 8 := by
  rw [slot_nat entry (by decide : 8 ≤ 8)]
  have lower := entry.stackLower
  have alignment := entry.stackAligned
  omega

theorem child_rsp_back (s : Cpu) : spillAddress s 8 + 8#64 = spillAddress s 7 := by
  rw [← spill_one_less s 7, BitVec.sub_add_cancel]

theorem nested_inside {s : Cpu} {p : Address} (hit : (Region.mk (spillAddress s 8) 8).Contains p) :
    (stack s).Contains p := by
  change (spillAddress s 8).toNat ≤ p.toNat ∧ p.toNat < (spillAddress s 8).toNat + 8 at hit
  change (spillAddress s 8).toNat ≤ p.toNat ∧ p.toNat < (spillAddress s 8).toNat + 64
  omega

theorem direct_call {auth : Authority} {initial s : Cpu} {i j : Site} (entry : Entry auth initial)
    (cursor : Cursor initial i s) (stack : s.regs.rsp = spillAddress initial 7)
    (target delta : Address) (op : instructionAt i = ⟨.call (.rel delta), 5⟩)
    (jump : sitePC initial.rip i + 5#64 + delta = target)
    (resume : sitePC initial.rip i + 5#64 = sitePC initial.rip j)
    (canonicalTarget : canonical target = true) :
    Replay initial.rip (continuation initial) s [callEvent initial i] (enterChild s target (sitePC initial.rip j)) := by
  have good : canonical (s.rip + 5#64 + delta) = true := by rw [cursor.pc, jump, canonicalTarget]
  apply cursor.instruction entry
  · rw [op, call_effect s delta cursor.live good, cursor.pc, jump, resume]
    rfl
  · rw [op]
    change (⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [cursor.pc, stack, spill_one_less]
    rfl

theorem header_target_nat {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    (headerTarget s.rip).toNat = s.rip.toNat - 8928 := by
  unfold headerTarget
  have lower := entry.calleeBelow
  rw [BitVec.toNat_sub_of_le (by change 8928 ≤ s.rip.toNat; omega)]
  rfl

theorem copy_target_nat {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    (copyTarget s.rip).toNat = s.rip.toNat - 9136 := BitVec.toNat_sub_of_le entry.calleeBelow

theorem header_code_valid {auth : Authority} {s : Cpu} (entry : Entry auth s) : (headerCode s).Valid := by
  change (headerTarget s.rip).toNat + 70 ≤ 2^64
  rw [header_target_nat entry]
  have upper := s.rip.isLt
  omega

theorem copy_code_valid {auth : Authority} {s : Cpu} (entry : Entry auth s) : (copyCode s).Valid := by
  change (copyTarget s.rip).toNat + 9 ≤ 2^64
  rw [copy_target_nat entry]
  have upper := s.rip.isLt
  omega

theorem Frame.header {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s) (frame : Frame s m) :
    RLPHeader.X86_64.ImageLoaded (headerTarget s.rip) m := by
  unfold RLPHeader.X86_64.ImageLoaded
  refine Eq.trans ?_ entry.headerImage
  unfold RLPHeader.X86_64.memoryImage
  apply List.map_congr_left
  intro i listed
  have hit : (headerCode s).Contains _ := offset_in (header_code_valid entry) (List.mem_range.mp listed)
  exact congrArg UInt8.ofBitVec (frame (headerTarget s.rip + BitVec.ofNat 64 i)
    (entry.stackSeparate (headerCode s) (by simp [code]) _ hit)
    (entry.outputSeparate (headerCode s) (by simp [code]) _ hit))

theorem Frame.copy {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s) (frame : Frame s m) :
    Copy.X86_64.ImageLoaded (copyTarget s.rip) m := by
  unfold Copy.X86_64.ImageLoaded
  refine Eq.trans ?_ entry.copyImage
  unfold Copy.X86_64.memoryImage
  apply List.map_congr_left
  intro i listed
  have hit : (copyCode s).Contains _ := offset_in (copy_code_valid entry) (List.mem_range.mp listed)
  exact congrArg UInt8.ofBitVec (frame (copyTarget s.rip + BitVec.ofNat 64 i)
    (entry.stackSeparate (copyCode s) (by simp [code]) _ hit)
    (entry.outputSeparate (copyCode s) (by simp [code]) _ hit))

theorem offset_outside {r : Region} {a : Address} (valid : r.Valid) (out : ¬ r.Contains a) :
    ¬(a - r.base).toNat < r.size := by
  intro fit
  have here := offset_in valid fit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at here
  exact out here

theorem header_fetch {auth : Authority} {s u : Cpu} (entry : Entry auth s)
    (inside : (headerCode s).Contains u.rip) :
    fetch s.rip u = RLPHeader.X86_64.fetch (headerTarget s.rip) u := by
  have hi := inside.2
  change u.rip.toNat < (headerTarget s.rip).toNat + 70 at hi
  rw [header_target_nat entry] at hi
  have lo := entry.calleeBelow
  have out : ¬(callerCode s).Contains u.rip := by intro hit; exact (show ¬s.rip.toNat ≤ u.rip.toNat by omega) hit.1
  have away : ¬ (u.rip - s.rip).toNat < Image.x86_64.length := offset_outside entry.callerCodeValid out
  unfold fetch
  dsimp only
  rw [if_neg away]
  have rel : u.rip = (headerCode s).base + BitVec.ofNat 64 (u.rip.toNat - (headerCode s).base.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have sum : (headerCode s).base.toNat + (u.rip.toNat - (headerCode s).base.toNat) = u.rip.toNat := by
      have := inside.1
      omega
    have fits : u.rip.toNat - (headerCode s).base.toNat < 2^64 := by have := u.rip.isLt; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, sum, Nat.mod_eq_of_lt u.rip.isLt]
  split
  · rfl
  next notFits =>
    exact False.elim (notFits (by
      change (u.rip - (headerCode s).base).toNat < (headerCode s).size
      rw [rel, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := u.rip.isLt; omega)]
      have := inside.2
      have := inside.1
      omega))

theorem copy_fetch {auth : Authority} {s u : Cpu} (entry : Entry auth s)
    (inside : (copyCode s).Contains u.rip) :
    fetch s.rip u = Copy.X86_64.fetch (copyTarget s.rip) u := by
  have hi := inside.2
  change u.rip.toNat < (copyTarget s.rip).toNat + 9 at hi
  rw [copy_target_nat entry] at hi
  have lo := entry.calleeBelow
  have out : ¬(callerCode s).Contains u.rip := by intro hit; exact (show ¬s.rip.toNat ≤ u.rip.toNat by omega) hit.1
  have outHeader : ¬(headerCode s).Contains u.rip := by
    intro hit
    have left := hit.1
    change (headerTarget s.rip).toNat ≤ u.rip.toNat at left
    rw [header_target_nat entry] at left
    have bound := entry.calleeBelow
    omega
  have away : ¬ (u.rip - s.rip).toNat < Image.x86_64.length := offset_outside entry.callerCodeValid out
  have awayHeader : ¬ (u.rip - headerTarget s.rip).toNat < RLPHeader.X86_64.byteImage.length :=
    offset_outside (header_code_valid entry) outHeader
  unfold fetch
  dsimp only
  rw [if_neg away, if_neg awayHeader]

end Discv5.MsgFinish.X86_64
