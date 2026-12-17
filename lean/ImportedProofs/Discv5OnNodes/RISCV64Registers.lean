import ImportedProofs.Discv5OnNodes.RISCV64Invariant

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

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

open Crypto.RISCV64.SailPort (readGpr)

private def Agree (r : Register) (s t : Machine) : Prop := s.regs.get? r = t.regs.get? r

private theorem paired_put {r q : Register} {x : RegisterType q}
    (h : r ≠ q → Agree r s t) : Agree r (put s q x) (put t q x) := by
  unfold Agree
  by_cases eq : r = q
  · subst r
    rw [read_put,read_put]
  · rw [read_put_other _ _ _ _ eq,read_put_other _ _ _ _ eq]
    exact h eq

private theorem paired_advance {r q : Register} {x : RegisterType q} {pc : Address}
    (h : r ≠ .PC → r ≠ q → r ≠ .nextPC → Agree r s t) :
    Agree r (advanceData s pc q x) (advanceData t pc q x) :=
  paired_put fun hp => paired_put fun hq => paired_put (h hp hq)

private def IntegerSlot (r : Register) : Prop :=
  r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x8 ∨ r = .x9 ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 ∨ r = .x31

private theorem port (same : ∀ r, IntegerSlot r → Agree r s t)
    (k : BitVec 5) : readGpr s k = readGpr t k := by
  have slots : ∀ b : BitVec 5, b = 0#5 ∨ b = 1#5 ∨ b = 2#5 ∨ b = 3#5 ∨ b = 4#5 ∨ b = 5#5 ∨ b = 6#5 ∨ b = 7#5 ∨ b = 8#5 ∨ b = 9#5 ∨ b = 10#5 ∨ b = 11#5 ∨ b = 12#5 ∨ b = 13#5 ∨ b = 14#5 ∨ b = 15#5 ∨ b = 16#5 ∨ b = 17#5 ∨ b = 18#5 ∨ b = 19#5 ∨ b = 20#5 ∨ b = 21#5 ∨ b = 22#5 ∨ b = 23#5 ∨ b = 24#5 ∨ b = 25#5 ∨ b = 26#5 ∨ b = 27#5 ∨ b = 28#5 ∨ b = 29#5 ∨ b = 30#5 ∨ b = 31#5 := by decide +kernel
  rcases slots k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact congrArg (Option.map id) (same .x1 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x2 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x3 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x4 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x5 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x6 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x7 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x8 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x9 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x10 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x11 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x12 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x13 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x14 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x15 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x16 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x17 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x18 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x19 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x20 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x21 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x22 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x23 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x24 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x25 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x26 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x27 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x28 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x29 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x30 (by simp [IntegerSlot]))
  · exact congrArg (Option.map id) (same .x31 (by simp [IntegerSlot]))

theorem visit_registers
    (pre : Inv p base l i d code initial (.visit j x) s)
    (post : Inv p base l i d' code other (.visit j x) s')
    (fixed : fixedRegs initial = fixedRegs other) :
    ∀ k, readGpr (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j)
      (record l (indexOf i)).base (lookupAddr l i)) k =
      readGpr (nodes_recordCall s' base l.scratch.base (OnPong.location l i.query j)
        (record l (indexOf i)).base (lookupAddr l i)) k := by
  obtain ⟨left,_,a⟩ := pre
  obtain ⟨right,_,b⟩ := post
  have gh := left.fixed.trans (fixed.trans right.fixed.symm)
  apply port
  intro r integer
  unfold nodes_recordCall called
  iterate 3 (apply paired_put; intro)
  iterate 19 (apply paired_advance; intro _ _ _)
  rcases integer with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
  · exact left.sp.trans right.sp.symm
  · exact congrArg Prod.fst gh
  · exact congrArg Prod.snd gh
  · exact a.request.trans b.request.symm
  · exact a.index.trans b.index.symm
  · exact a.limit.trans b.limit.symm
  · exact a.origin.trans b.origin.symm
  · exact a.lookup.trans b.lookup.symm
  · exact a.item.trans b.item.symm
  · exact a.count.trans b.count.symm
  · exact left.work.trans right.work.symm

end Discv5.OnNodes.RISCV64
