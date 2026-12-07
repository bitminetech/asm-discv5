import Proofs.Discv5MsgFinishARM64Step

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
open Discv5.Bucket.ARM64 (offset_in wordBytes write64_bytes)

set_option maxRecDepth 4096

def writeWord (s : State) (address value pc : Address) : State :=
  (s.setMem (s.mem.write64 address value)).setPC pc

theorem output_point {s : State} (entry : Entry s) (off width ix : Nat)
    (bound : off + width ≤ (output s).size) (inside : ix < width) :
    (output s).Contains (destination s + BitVec.ofNat 64 off + BitVec.ofNat 64 ix) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (output_valid entry) (by omega)

theorem Cursor.storeWordAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (src : Reg) (dst : BitVec 5) (off : Nat) (fit : off + 8 ≤ (output initial).size)
    (dstValue : s.readReg64 (.gpr dst) = destination initial)
    (code : instructions[i.val]! = .str .X64 src (.Offset (.gpr dst) (BitVec.ofNat 64 off)))
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let address := destination initial + BitVec.ofNat 64 off
    let t := writeWord s address (s.readReg64 src) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, some (address, 8)⟩] t ∧
    Cursor initial j t := by
  let address := destination initial + BitVec.ofNat 64 off
  let t := writeWord s address (s.readReg64 src) (sitePC initial.pc j)
  have writable : s.mem.canWrite (s.readReg64 (.gpr dst) + BitVec.ofNat 64 off) 8 = true := by
    rw [dstValue]
    exact output_grant entry cursor.mem off 8 fit
  have effect : (program initial.pc).evalInst instructions[i.val]! s = t := by
    rw [code]
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.str .X64 src (.Offset (.gpr dst) (BitVec.ofNat 64 off))) s = _
    have effect : (Discv5.Action.ARM64.program initial.pc).evalInst
        (.str .X64 src (.Offset (.gpr dst) (BitVec.ofNat 64 off))) s =
        (s.setMem (s.mem.write64 (s.readReg64 (.gpr dst) + BitVec.ofNat 64 off) (s.readReg64 src))).advancePC := by
      change (if !(s.mem.canWrite (s.readReg64 (.gpr dst) + BitVec.ofNat 64 off) 8) then _ else _) = _
      rw [writable]
      rfl
    rw [effect, dstValue]
    change writeWord s address _ (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ i j _ next]
  have shape : observe s instructions[i.val]! = ⟨sitePC initial.pc i, none, some (address, 8)⟩ := by
    rw [code]
    change (⟨s.pc, none, some (s.readReg64 (.gpr dst) + BitVec.ofNat 64 off, 8)⟩ : Access) = _
    rw [cursor.pc, dstValue]
  refine ⟨cursor.instruction entry effect shape, rfl, cursor.live, ?_, cursor.sp, ?_⟩
  · change MemFrame initial (s.mem.write64 address (s.readReg64 src))
    rw [write64_bytes]
    apply cursor.mem.writeBytes
    intro ix inside
    exact .inr (output_point entry off 8 ix fit (by simpa [wordBytes] using inside))
  · exact cursor.frame.trans ⟨rfl, fun _ _ => rfl⟩

def writeKind (s : State) (p kind pc : Address) : State :=
  writeAt (s.setMem (s.mem.write8 p (kind.truncate 8))) 0 (p + 1#64) pc

theorem Cursor.storeKindAt {initial s : State} (entry : Entry initial) (cursor : Cursor initial 20 s)
    (dst : s.readReg64 .x0 = destination initial + 24#64) :
    let address := destination initial + 24#64
    let t := writeKind s address (s.readReg64 (.gpr 19)) (sitePC initial.pc 21)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc 20, none, some (address, 1)⟩] t ∧
    Cursor initial 21 t := by
  let address := destination initial + 24#64
  let t := writeKind s address (s.readReg64 (.gpr 19)) (sitePC initial.pc 21)
  have fit : 24 + 1 ≤ (output initial).size := by
    change 25 ≤ 24 + 1 + _ + _
    omega
  have writable : s.mem.canWrite (s.readReg64 .x0) 1 = true := by
    rw [dst]
    exact output_grant entry cursor.mem 24 1 fit
  have st : (program initial.pc).evalInst instructions[20]! s =
      writeKind s (s.readReg64 .x0) (s.readReg64 (.gpr 19)) (s.pc + 4#64) := by
    change s.mem.canWrite (s.regs.read 0#5) 1 = true at writable
    change (program initial.pc).evalInst (.str .B8 (.gpr 19) (.PostIndex .x0 1)) s = _
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, writable, Memory.writeSized, State.readReg64, writeKind, writeAt, State.advancePC]
    rfl
  have effect : (program initial.pc).evalInst instructions[20]! s = t := by
    rw [st, dst, cursor.pc, site_add _ 20 21 _ rfl]
  have shape : observe s instructions[20]! = ⟨sitePC initial.pc 20, none, some (address, 1)⟩ := by
    change (⟨s.pc, none, some (s.readReg64 .x0, 1)⟩ : Access) = _
    rw [cursor.pc, dst]
  refine ⟨cursor.instruction entry effect shape, rfl, cursor.live, ?_, cursor.sp, ?_⟩
  · change MemFrame initial (s.mem.writeBytes address [(s.readReg64 (.gpr 19)).truncate 8])
    apply cursor.mem.writeBytes
    intro ix inside
    exact .inr (output_point entry 24 1 ix fit inside)
  · have before : CoreFrame s (s.setMem (s.mem.write8 address ((s.readReg64 (.gpr 19)).truncate 8))) :=
      ⟨rfl, fun _ _ => rfl⟩
    exact cursor.frame.trans (before.trans (core_write _ 0 _ _ (by decide)))

end Discv5.MsgFinish.ARM64
