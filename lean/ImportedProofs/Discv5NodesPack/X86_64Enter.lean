import ImportedProofs.Discv5NodesPack.X86_64Inv

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

theorem Start.loaded (o : Start l i r flag code initial)
    (same : ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q)
    : ImageLoaded initial.rip s.mem := by
  unfold ImageLoaded
  have loaded := o.entry.ownImage
  unfold ImageLoaded at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro j fit
  exact congrArg UInt8.ofBitVec
    (same _ (o.image _ (Bucket.X86_64.offset_in o.entry.codeValid (List.mem_range.mp fit))))

theorem Here.cursor {idx count : Address} (o : Start l I R flag code initial)
    (w : Here l code initial flag r i idx count j s) :
    Cursor initial j s :=
  ⟨w.pc,w.regs.live,o.loaded (s := s) w.mem.text⟩

private theorem first_fixed (s : Cpu) : fixedRegs (first s) = fixedRegs s := by
  have move (t : Cpu) (d : GPR) (v pc : Address) : fixedRegs (movePC t d v pc) = fixedRegs t := rfl
  have zero (t : Cpu) (d : GPR) (pc : Address) : fixedRegs (Discv5.ChallengeFind.X86_64.zeroRegister t d pc) = fixedRegs t := rfl
  simp only [first,init,move,zero]
  rfl

theorem Start.enter (o : Start l i r flag code initial) :
    Here l code initial flag r i r.lo (num 0) 13 (first initial) := by
  have inputs := o.data.transfer (o.save.data o.space o.data.valid)
  have saved : SameBytes (byteView (frameState initial).mem) (byteView (frameState initial).mem) (spillsArea l) :=
    .refl _ (by
              rw [o.spills]
              have top := o.space.valid
              rw [o.parent] at top
              have low := o.entry.stackLower
              change (initial.regs.rsp-72#64).toNat + 80 ≤ 2^64 at top
              change (initial.regs.rsp-48#64).toNat + 56 ≤ 2^64
              rw [BitVec.toNat_sub_of_le (by change 48 ≤ initial.regs.rsp.toNat; omega)]
              rw [BitVec.toNat_sub_of_le low] at top
              change initial.regs.rsp.toNat - 72 + 80 ≤ 2^64 at top
              change initial.regs.rsp.toNat - 48 + 56 ≤ 2^64
              omega)
  have mem : Storage l code initial r i (first initial) :=
    ⟨inputs,o.save.text o.space,saved⟩
  have zero : r.lo = 0#64 := by rw [Request.lo,o.zero]
  refine ⟨rfl,?_,mem⟩
  rw [zero]
  exact ⟨o.work,rfl,o.count,o.mode,o.total,rfl,first_fixed _,(setup_cursor initial).2.1,o.entry.running,o.direction⟩

end Discv5.NodesPack.X86_64
