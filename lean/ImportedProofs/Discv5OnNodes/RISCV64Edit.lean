import ImportedProofs.Discv5OnNodes.RISCV64Known

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

open SendMessage (Within)
open Crypto.Baseline (Region)

theorem write_hold {u v : Arm64.Memory} {w : Word} (g : Bounds l code)
    (area : Within (Region.mk q n) l.stateArea)
    (write : Store l (reserve l code) u v q n w) :
    ∀ z, borrow l code z → v.read8 z = u.read8 z := by
  intro z hit
  apply write.outside z (g.held hit).1
  intro k hk eq
  subst z
  exact g.apart _ hit (.inl (area.2 _ (in_word area.1 hk)))

theorem edit1 (o : Start p base l i d code initial) (w : Word) (k : SiteIndex)
    (area : Within (Region.mk q 1) l.stateArea)
    {before : Address} (h : Pinned p base l code initial before s) :
    Store l (reserve l code) (ramView p s) (ramView p (stored8 p base k s q w)) q 1 w ∧
    Pinned p base l code initial (fallPC base k) (stored8 p base k s q w) := by
  have patch : Store l (reserve l code) (ramView p s) (ramView p (stored8 p base k s q w)) q 1 w :=
    RequestDispatch.RISCV64.store1 s q w
      (o.linear.mapped o.retire area (by decide) (Nat.mod_one _))
  have keep := write_hold o.envelope area patch
  refine ⟨patch,⟨read_put _ _ _,?_,?_,?_,?_,fun z hit => (keep z hit).trans (h.frame z hit)⟩⟩
  · unfold stored8
    rw [read_put_other _ _ _ _ (by decide)]
    change (put s .nextPC (fallPC base k)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide),h.sp]
  · unfold stored8
    rw [read_put_other _ _ _ _ (by decide)]
    change (put s .nextPC (fallPC base k)).regs.get? .x26 = _
    rw [read_put_other _ _ _ _ (by decide),h.work]
  · unfold stored8 fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change fixedRegs (put s .nextPC (fallPC base k)) = _
    unfold fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.fixed
  · unfold stored8
    exact ((h.live.putReg .nextPC (fallPC base k)).same rfl).putReg _ _


theorem edit8 (o : Start p base l i d code initial) (w : Word) (k : SiteIndex)
    (area : Within (Region.mk q 8) l.stateArea) (align : q.toNat % 8 = 0)
    {before : Address} (h : Pinned p base l code initial before s) :
    Store l (reserve l code) (ramView p s) (ramView p (storedWord p base k s q w)) q 8 w ∧
    Pinned p base l code initial (fallPC base k) (storedWord p base k s q w) := by
  have patch : Store l (reserve l code) (ramView p s) (ramView p (storedWord p base k s q w)) q 8 w :=
    RequestDispatch.RISCV64.store8 s q w
      (o.linear.mapped o.retire area (by decide) align)
  have keep := write_hold o.envelope area patch
  refine ⟨patch,⟨read_put _ _ _,?_,?_,?_,?_,fun z hit => (keep z hit).trans (h.frame z hit)⟩⟩
  · unfold storedWord
    rw [read_put_other _ _ _ _ (by decide)]
    change (put s .nextPC (fallPC base k)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide),h.sp]
  · unfold storedWord
    rw [read_put_other _ _ _ _ (by decide)]
    change (put s .nextPC (fallPC base k)).regs.get? .x26 = _
    rw [read_put_other _ _ _ _ (by decide),h.work]
  · unfold storedWord fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change fixedRegs (put s .nextPC (fallPC base k)) = _
    unfold fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.fixed
  · unfold storedWord
    exact ((h.live.putReg .nextPC (fallPC base k)).same rfl).putReg _ _


end Discv5.OnNodes.RISCV64
