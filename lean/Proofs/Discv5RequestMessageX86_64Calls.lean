import Proofs.Discv5RequestMessageX86_64Prepare
import Proofs.Discv5MsgFinishX86_64Calls
import Requirements.Discv5StoreBEX86_64
import Requirements.Discv5RLPUIntX86_64
import Requirements.Discv5MsgFinishX86_64

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less call_effect read_write_word offset_in)
open MsgFinish.X86_64 (child_stack child_memory child_link child_rsp_back offset_outside)

abbrev CheckedStore := Equal StoreBE.X86_64.requirements
abbrev CheckedUInt := Equal RLPUInt.X86_64.requirements
abbrev CheckedFinish := Equal MsgFinish.X86_64.requirements
abbrev enterChild := MsgFinish.X86_64.enterChild

def callEvent (s : Cpu) (i : Site) : Access :=
  ⟨sitePC s.rip i, 5, none, some (spillAddress s 8, 8)⟩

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

theorem bitDelta {auth : Authority} {s : Cpu} (entry : Entry auth s) (delta : Nat) (below : delta ≤ 10400) :
    (s.rip - BitVec.ofNat 64 delta).toNat = s.rip.toNat - delta := by
  have small : (BitVec.ofNat 64 delta).toNat = delta := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have enough := entry.calleesBelow
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 delta).toNat ≤ s.rip.toNat; rw [small]; omega), small]

theorem store_nat {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    (storeTarget s.rip).toNat = s.rip.toNat - 10224 :=
  bitDelta entry 10224 (by decide)

theorem uint_nat {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    (uintTarget s.rip).toNat = s.rip.toNat - 10000 :=
  bitDelta entry 10000 (by decide)

theorem finish_nat {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    (finishTarget s.rip).toNat = s.rip.toNat - 1264 :=
  bitDelta entry 1264 (by decide)

theorem store_valid {auth : Authority} {s : Cpu} (entry : Entry auth s) : (storeCode s).Valid := by
  change (storeTarget s.rip).toNat + 31 ≤ 2^64
  rw [store_nat entry]
  have := s.rip.isLt
  omega

theorem uint_valid {auth : Authority} {s : Cpu} (entry : Entry auth s) : (uintCode s).Valid := by
  change (uintTarget s.rip).toNat + 86 ≤ 2^64
  rw [uint_nat entry]
  have := s.rip.isLt
  omega

theorem finish_valid {auth : Authority} {s : Cpu} (entry : Entry auth s) : (finishCode s).Valid := by
  change (finishTarget s.rip).toNat + 135 ≤ 2^64
  rw [finish_nat entry]
  have := s.rip.isLt
  omega

theorem image_point {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s) (frame : Frame s m)
    {r : Region} (listed : r ∈ code s) (valid : r.Valid) {i : Nat} (within : i < r.size) :
    m.read (r.base + BitVec.ofNat 64 i) = s.mem.read (r.base + BitVec.ofNat 64 i) :=
  frame _ (stable_outside entry (List.mem_append_left _ listed) (offset_in valid within))

theorem Frame.store {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s) (frame : Frame s m) :
    StoreBE.X86_64.ImageLoaded (storeTarget s.rip) m := by
  unfold StoreBE.X86_64.ImageLoaded
  refine Eq.trans ?_ entry.storeImage
  unfold StoreBE.X86_64.memoryImage
  apply List.map_congr_left
  intro i listed
  exact congrArg UInt8.ofBitVec (image_point entry frame (r := storeCode s) (by simp [code])
    (store_valid entry) (List.mem_range.mp listed))

theorem Frame.uint {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s) (frame : Frame s m) :
    RLPUInt.X86_64.ImageLoaded (uintTarget s.rip) m := by
  unfold RLPUInt.X86_64.ImageLoaded
  refine Eq.trans ?_ entry.uintImage
  unfold RLPUInt.X86_64.memoryImage
  apply List.map_congr_left
  intro i listed
  exact congrArg UInt8.ofBitVec (image_point entry frame (r := uintCode s) (by simp [code])
    (uint_valid entry) (List.mem_range.mp listed))

theorem Frame.finish {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s) (frame : Frame s m) :
    MsgFinish.X86_64.ImageLoaded (finishTarget s.rip) m := by
  unfold MsgFinish.X86_64.ImageLoaded
  refine Eq.trans ?_ entry.finishImage
  unfold MsgFinish.X86_64.memoryImage
  apply List.map_congr_left
  intro i listed
  exact congrArg UInt8.ofBitVec (image_point entry frame (r := finishCode s) (by simp [code])
    (finish_valid entry) (List.mem_range.mp listed))

theorem offset_of_contains {r : Region} {p : Address} (inside : r.Contains p) :
    (p - r.base).toNat < r.size := by
  rw [BitVec.toNat_sub_of_le (show r.base.toNat ≤ p.toNat from inside.1)]
  have low := inside.1
  have high := inside.2
  omega

theorem store_outside {auth : Authority} {s u : Cpu} (entry : Entry auth s)
    (inside : (storeCode s).Contains u.rip) : ¬(callerCode s).Contains u.rip := by
  have hi := inside.2
  change u.rip.toNat < (storeTarget s.rip).toNat + 31 at hi
  rw [store_nat entry] at hi
  have enough := entry.calleesBelow
  intro same
  have low := same.1
  change s.rip.toNat ≤ u.rip.toNat at low
  omega

theorem store_fetch {auth : Authority} {s u : Cpu} (entry : Entry auth s)
    (inside : (storeCode s).Contains u.rip) : fetch s.rip u = StoreBE.X86_64.fetch (storeTarget s.rip) u := by
  have notCaller := store_outside entry inside
  have fit : (u.rip - storeTarget s.rip).toNat < StoreBE.X86_64.imageBytes.length := offset_of_contains inside
  have away : ¬(u.rip - s.rip).toNat < Image.x86_64.length := offset_outside entry.callerCodeValid notCaller
  unfold fetch
  rw [if_neg away, if_pos fit]

theorem uint_outside {auth : Authority} {s u : Cpu} (entry : Entry auth s)
    (inside : (uintCode s).Contains u.rip) : ¬(callerCode s).Contains u.rip := by
  have hi := inside.2
  change u.rip.toNat < (uintTarget s.rip).toNat + 86 at hi
  rw [uint_nat entry] at hi
  have enough := entry.calleesBelow
  intro same
  have low := same.1
  change s.rip.toNat ≤ u.rip.toNat at low
  omega

theorem uint_fetch {auth : Authority} {s u : Cpu} (entry : Entry auth s)
    (inside : (uintCode s).Contains u.rip) : fetch s.rip u = RLPUInt.X86_64.fetch (uintTarget s.rip) u := by
  have lo := inside.1
  change (uintTarget s.rip).toNat ≤ u.rip.toNat at lo
  rw [uint_nat entry] at lo
  have enough := entry.calleesBelow
  have notCaller := uint_outside entry inside
  have notStore : ¬(storeCode s).Contains u.rip := by
    intro same
    have high := same.2
    change u.rip.toNat < (storeTarget s.rip).toNat + 31 at high
    rw [store_nat entry] at high
    omega
  have caller : ¬(u.rip - s.rip).toNat < Image.x86_64.length := offset_outside entry.callerCodeValid notCaller
  have store : ¬(u.rip - storeTarget s.rip).toNat < StoreBE.X86_64.imageBytes.length :=
    offset_outside (store_valid entry) notStore
  have uint : (u.rip - uintTarget s.rip).toNat < RLPUInt.X86_64.byteImage.length := offset_of_contains inside
  unfold fetch
  rw [if_neg caller, if_neg store, if_pos uint]

end Discv5.RequestMessage.X86_64
