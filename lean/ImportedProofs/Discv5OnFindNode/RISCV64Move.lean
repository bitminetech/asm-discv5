import ImportedProofs.Discv5OnFindNode.RISCV64Audit
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

variable {old next : Address} {k : Nat}

theorem Parsing.move (h : Parsing p base l i d code initial old j ds s)
    (pins : Pinned p base l code initial next t) (same : (ramView p t) = (ramView p s))
    (ix : t.regs.get? .x18 = some (num k))
    (limitReg : t.regs.get? .x19 = s.regs.get? .x19)
    (baseReg : t.regs.get? .x25 = s.regs.get? .x25)
    (nDist : t.regs.get? .x20 = s.regs.get? .x20) :
    Parsing p base l i d code initial next k ds t :=
  ⟨pins,by rw [same]; exact h.kept,h.valid,by rw [same]; exact h.cells,
    ix,limitReg.trans h.limitReg,baseReg.trans h.baseReg,nDist.trans h.nDist⟩

theorem Parsing.resume (o : Start p base l i d code initial) (h : Parsing p base l i d code initial old j ds s)
    (pins : Pinned p base l code initial next t) (same : Setup l code (ramView p s) (ramView p t)) (carry : ParseCarry s t) :
    Parsing p base l i d code initial next j ds t :=
  ⟨pins,h.kept.trans (unchanged_preserved same.same),h.valid,
    Distances.keep o.before.valid h.valid.size h.cells (unchanged_scratch same.same o.before.valid),
    carry.ix.trans h.ix,carry.limitReg.trans h.limitReg,carry.baseReg.trans h.baseReg,
    carry.nDist.trans h.nDist⟩

theorem Choosing.move (h : Choosing p base l i d code initial old ds n ys s)
    (pins : Pinned p base l code initial next t) (same : (ramView p t) = (ramView p s))
    (ix : t.regs.get? .x25 = some (num k))
    (nDist : t.regs.get? .x20 = s.regs.get? .x20)
    (outCount : t.regs.get? .x21 = s.regs.get? .x21) :
    Choosing p base l i d code initial next ds k ys t :=
  ⟨pins,by rw [same]; exact h.kept,h.valid,by rw [same]; exact h.cells,
    by rw [same]; exact h.picks,h.bound,nDist.trans h.nDist,outCount.trans h.outCount,ix⟩

theorem Choosing.pack (o : Start p base l i d code initial) (h : Choosing p base l i d code initial (sitePC base 111) ds n ys s)
    (ok : selected i = some ys) : Inv p base l i d code initial .measure s := by
  have data := o.before.keep h.kept
  exact ⟨h.toPinned,h.outCount.trans (congrArg some (request_count l i ok 0).symm),
    data.pack ys ok h.picks 0,h.kept,ys,ok,h.picks⟩

theorem Scanning.resume (o : Start p base l i d code initial) (h : Scanning p base l i d code initial old ds n ys dist j s)
    (pins : Pinned p base l code initial next t) (same : Setup l code (ramView p s) (ramView p t)) (carry : ScanCarry s t) :
    Scanning p base l i d code initial next ds n ys dist j t := by
  have v := o.before.valid
  have scratch := unchanged_scratch same.same v
  exact ⟨⟨pins,h.kept.trans (unchanged_preserved same.same),h.valid,
    Distances.keep v h.valid.size h.cells scratch,Choices.keep v h.bound h.picks scratch,h.bound,
    carry.nDist.trans h.nDist,carry.outCount.trans h.outCount,carry.baseReg.trans h.baseReg⟩,
    carry.value.trans h.value,h.small,h.fit,
    carry.peer.trans h.peer,carry.remaining.trans h.remaining⟩

theorem Scanning.move (h : Scanning p base l i d code initial old ds n ys dist j s)
    (pins : Pinned p base l code initial next t) (same : (ramView p t) = (ramView p s))
    (carry : ScanCarry s t) : Scanning p base l i d code initial next ds n ys dist j t := by
  exact ⟨h.toChoosing.move pins same (carry.baseReg.trans h.baseReg) carry.nDist carry.outCount,
    carry.value.trans h.value,h.small,h.fit,carry.peer.trans h.peer,carry.remaining.trans h.remaining⟩

end Discv5.OnFindNode.RISCV64
