import ImportedProofs.Discv5OnFindNode.X86_64Audit
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

variable {old next : Address} {k : Nat}

theorem Parsing.move (h : Parsing l i d code initial old j ds s)
    (pins : Pinned l code initial next t) (same : (byteView t.mem) = (byteView s.mem))
    (ix : t.regs.rbx = num k)
    (limitReg : t.regs.rbp = s.regs.rbp)
    (baseReg : t.regs.r14 = s.regs.r14)
    (nDist : t.regs.r12 = s.regs.r12) :
    Parsing l i d code initial next k ds t :=
  ⟨pins,by rw [same]; exact h.kept,h.valid,by rw [same]; exact h.cells,
    ix,limitReg.trans h.limitReg,baseReg.trans h.baseReg,nDist.trans h.nDist⟩

theorem Parsing.resume (o : Start l i d code initial) (h : Parsing l i d code initial old j ds s)
    (pins : Pinned l code initial next t) (same : Setup l code (byteView s.mem) (byteView t.mem)) (carry : ParseCarry s t) :
    Parsing l i d code initial next j ds t :=
  ⟨pins,h.kept.trans (unchanged_preserved same.same),h.valid,
    Distances.keep o.before.valid h.valid.size h.cells (unchanged_scratch same.same o.before.valid),
    carry.ix.trans h.ix,carry.limitReg.trans h.limitReg,carry.baseReg.trans h.baseReg,
    carry.nDist.trans h.nDist⟩

theorem Choosing.move (h : Choosing l i d code initial old ds n ys s)
    (pins : Pinned l code initial next t) (same : (byteView t.mem) = (byteView s.mem))
    (ix : t.regs.r14 = num k)
    (nDist : t.regs.r12 = s.regs.r12)
    (outCount : t.regs.r13 = s.regs.r13) :
    Choosing l i d code initial next ds k ys t :=
  ⟨pins,by rw [same]; exact h.kept,h.valid,by rw [same]; exact h.cells,
    by rw [same]; exact h.picks,h.bound,nDist.trans h.nDist,outCount.trans h.outCount,ix⟩

theorem Choosing.pack (o : Start l i d code initial) (h : Choosing l i d code initial (sitePC initial.rip 82) ds n ys s)
    (ok : selected i = some ys) : Inv l i d code initial .measure s := by
  have data := o.before.keep h.kept
  exact ⟨h.toPinned,h.outCount.trans (request_count l i ok 0).symm,
    data.pack ys ok h.picks 0,h.kept,ys,ok,h.picks⟩

theorem Scanning.resume (o : Start l i d code initial) (h : Scanning l i d code initial old ds n ys dist j s)
    (pins : Pinned l code initial next t) (same : Setup l code (byteView s.mem) (byteView t.mem)) (carry : ScanCarry s t) :
    Scanning l i d code initial next ds n ys dist j t := by
  have v := o.before.valid
  have scratch := unchanged_scratch same.same v
  exact ⟨⟨pins,h.kept.trans (unchanged_preserved same.same),h.valid,
    Distances.keep v h.valid.size h.cells scratch,Choices.keep v h.bound h.picks scratch,h.bound,
    carry.nDist.trans h.nDist,carry.outCount.trans h.outCount,carry.baseReg.trans h.baseReg⟩,
    (kept_distance o (fun q hit => same q (.inl hit))).trans h.value,h.small,h.fit,
    carry.peer.trans h.peer,carry.remaining.trans h.remaining⟩

theorem Scanning.move (h : Scanning l i d code initial old ds n ys dist j s)
    (pins : Pinned l code initial next t) (same : (byteView t.mem) = (byteView s.mem))
    (carry : ScanCarry s t) : Scanning l i d code initial next ds n ys dist j t := by
  have word : Wanted l t dist := by
    unfold Wanted
    rw [byteView_read64,same,← byteView_read64]
    exact h.value
  exact ⟨h.toChoosing.move pins same (carry.baseReg.trans h.baseReg) carry.nDist carry.outCount,
    word,h.small,h.fit,carry.peer.trans h.peer,carry.remaining.trans h.remaining⟩

end Discv5.OnFindNode.X86_64
