import Proofs.Discv5NodeAddRISCV64WriteReturn
import Proofs.Discv5NodeAddRISCV64Metadata
import Proofs.Discv5NodeAddRISCV64ClearSlot

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def installedMetadata (clock : Address) (marker bucket : BitVec 8) (j : Nat) : UInt8 :=
  if j = 104 then UInt8.ofBitVec marker
  else if j = 105 then UInt8.ofBitVec bucket
  else if 120 ≤ j ∧ j < 128 then wordByte clock (j-120)
  else if 128 ≤ j ∧ j < 136 then wordByte clock (j-128)
  else 0

theorem install_prelude {p : Placement} {s t : Machine} {base marker bucket : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t) (row : i < 442)
    (pc : t.regs.get? .PC = some (base + 198#64)) (slot : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (markerReg : t.regs.get? .x21 = some marker) (bucketReg : t.regs.get? .x20 = some bucket) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 2250 ∧ Frame p s u ∧
      WritesWithin p t u (slotAddress (tableView p s) i) 448 ∧
      (∀ j < 448, slotByte p u (slotAddress (tableView p s) i) j =
        installedMetadata (now p s) (marker.setWidth 8) (bucket.setWidth 8) j) ∧
      u.regs.get? .PC = some (base + 228#64) ∧ u.regs.get? .x5 = some (now p s) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x26 → u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = clearSlotTrace base (slotAddress (tableView p s) i) ++
        installMetadataTrace base (slotAddress (tableView p s) i) (scratchBase s) := by
  obtain ⟨a,_,clear,clearLen,frame,loc,zero,cleared,kept,clearCert,clearExact⟩ := cleared_slot entry ready.frame row pc slot ready.stack
  obtain ⟨⟨_,⟨metadata,metaPeer⟩,metaLen,metaExact⟩,post,ret,clock,fixed⟩ := install_metadata entry frame row ((kept .x2 (by simp)).trans ready.stack) loc
    ((kept .x19 (by simp)).trans slot) ((kept .x21 (by simp)).trans markerReg)
    ((kept .x20 (by simp)).trans bucketReg) ((kept .x26 (by simp)).trans ready.context)
  let dst := slotAddress (tableView p s) i
  let b := storedByte p base (⟨79,by decide⟩ : SiteIndex) a (dst + 104#64) marker
  let c := storedByte p base (⟨80,by decide⟩ : SiteIndex) b (dst + 105#64) bucket
  let d := registerStep base (⟨81,by decide⟩ : SiteIndex) c (.Regidx 5) (now p s)
  let e := storedWord p base (⟨82,by decide⟩ : SiteIndex) d (dst + 120#64) (now p s)
  let u := storedWord p base (⟨83,by decide⟩ : SiteIndex) e (dst + 128#64) (now p s)
  have one : BytePatch p a b (dst + 104#64) 1 (fun _ => marker.setWidth 8) :=
    stored_byte_effect _ _ _ _ _ _
  have two : BytePatch p b c (dst + 105#64) 1 (fun _ => bucket.setWidth 8) :=
    stored_byte_effect _ _ _ _ _ _
  obtain ⟨span120,aligned120⟩ := slot_write_word entry row 120 (by decide) (by decide)
  obtain ⟨span128,aligned128⟩ := slot_write_word entry row 128 (by decide) (by decide)
  have three : BytePatch p d e (dst + 120#64) 8 (fun j => ((now p s) >>> (8*j)).setWidth 8) :=
    stored_word_effect entry _ _ span120 aligned120
  have four : BytePatch p e u (dst + 128#64) 8 (fun j => ((now p s) >>> (8*j)).setWidth 8) :=
    stored_word_effect entry _ _ span128 aligned128
  have dMemory : d.mem = c.mem := register_memory _ _ _ _ _
  have dView : view p d = view p c := by unfold view; rw [dMemory]
  have beforeClock : WritesWithin p c d dst 448 :=
    fun address _ => congrArg (fun m => m[address]?) dMemory
  refine ⟨u,_,clear.append metadata.replay,by rw [List.length_append,clearLen,metaLen],post,
    WritesWithin.trans (show WritesWithin p t a dst 448 from cleared) ((one.1.widen (off := 104) (by decide)).trans ((two.1.widen (off := 105) (by decide)).trans
      (beforeClock.trans ((three.1.widen (off := 120) (by decide)).trans (four.1.widen (off := 128) (by decide)))))),?_,ret,clock,?_,⟨clearCert.1.append metadata,clearCert.2.append metaPeer⟩,by rw [clearExact,metaExact]⟩
  · intro j hj
    unfold slotByte installedMetadata
    rw [four.slotRead (off := 128) entry row (by decide) hj,three.slotRead (off := 120) entry row (by decide) hj,
      dView,two.slotRead (off := 105) entry row (by decide) hj,one.slotRead (off := 104) entry row (by decide) hj,zero j hj]
    by_cases mark : j = 104
    · simp (disch := omega) only [if_pos,if_neg,mark,if_true]
    by_cases label : j = 105
    · simp (disch := omega) only [if_pos,if_neg,label,if_true]
    by_cases add : 120 ≤ j ∧ j < 128
    · simp (disch := omega) only [if_pos,if_neg,wordByte_eq]
    by_cases queried : 128 ≤ j ∧ j < 136
    · simp (disch := omega) only [if_pos,if_neg,wordByte_eq]
    simp (disch := omega) only [if_neg]
    rfl
  · intro r keep
    exact (fixed r keep).trans (kept r (by rcases keep with rfl | rfl | rfl | rfl | rfl <;> simp))

end Discv5.NodeAdd.RISCV64
