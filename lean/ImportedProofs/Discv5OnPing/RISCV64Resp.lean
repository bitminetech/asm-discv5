import ImportedProofs.Discv5OnPing.RISCV64Selection

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))} {other v v' : Machine} {e f : Trace}
variable (a : Interface base r d c initial) (b : Interface base r d c' other)
    (same : Comparable d c c' initial other)

include a b same
theorem response_trace {y u w t m z y' u' w' t' m' z' : Machine} {g h : Answer}
    (p1 : Route base r c initial y g u w t m z)
    (p2 : Route base r c' other y' h u' w' t' m' z') : g = h := by
  have eq0 : ReqidOut.RISCV64.PublicEq p (identifierCall y base l.scratch.base) (identifierCall y' base l.scratch.base) := by
    have left := (a.idStep p1.idAt).2.2.2.1
    have right := (b.idStep p2.idAt).2.2.2.1
    refine ⟨left.sp.trans right.sp.symm,left.work.trans right.work.symm,?_,
      BitVec.eq_of_toNat_eq (left.size.trans right.size.symm),left.bytes.trans right.bytes.symm⟩
    unfold link; rw [id_link,id_link]
  have tr0 := links.finish.publicTrace _ _ _ _ _ _ _ _
    p1.idEntry p2.idEntry eq0 p1.idCall p2.idCall
  have step0 : g.toId = h.toId := by
    rw [p1.toId,p2.toId]
  have eq1 : RLPUInt.RISCV64.SamePublic (sequenceCall base l.state r.sequence u) (sequenceCall base l.state r.sequence u') := by
    have left := (a.seqStep p1.seqAt).2.2.2.1
    have right := (b.seqStep p2.seqAt).2.2.2.1
    refine ⟨left.ptr.trans right.ptr.symm,left.valueEq.trans right.valueEq.symm,?_,?_⟩
    · unfold RLPUInt.RISCV64.link sequenceCall called
      rw [read_put_other _ _ _ _ (by decide),read_put,read_put_other _ _ _ _ (by decide),read_put]
    · rw [left.known,right.known,left.sp,right.sp]
  have tr1 := links.scalar.publicTrace _ _ _ _ _ _ _ _
    p1.seqEntry p2.seqEntry eq1 p1.seqCall p2.seqCall
  have step1 : g.toSeq = h.toSeq := by
    rw [p1.toSeq,p2.toSeq]
  have eq2 : RLPBytes.RISCV64.SamePublic (ReqidOut.RISCV64.layout p) (bytesCall base (sender l) r.family w) (bytesCall base (sender l) r.family w') := by
    have left := (a.ipStep p1.ipAt).2.2.2.1
    have right := (b.ipStep p2.ipAt).2.2.2.1
    refine ⟨left.ptr.trans right.ptr.symm,left.src.trans right.src.symm,
      BitVec.eq_of_toNat_eq (left.length.trans right.length.symm),left.bytes.trans right.bytes.symm,?_,?_⟩
    · unfold RLPBytes.RISCV64.link bytesCall called
      rw [read_put_other _ _ _ _ (by decide),read_put,read_put_other _ _ _ _ (by decide),read_put]
    · rw [left.known,right.known,left.sp,right.sp]
  have tr2 := links.bytes.publicTrace _ _ _ _ _ _ _ _
    p1.ipEntry p2.ipEntry eq2 p1.ipCall p2.ipCall
  have step2 : g.toIp = h.toIp := by
    rw [p1.toIp,p2.toIp]
  have eq3 : RLPUInt.RISCV64.SamePublic (portCall base r.portWord t) (portCall base r.portWord t') := by
    have left := (a.portStep p1.portAt).2.2.2.1
    have right := (b.portStep p2.portAt).2.2.2.1
    refine ⟨left.ptr.trans right.ptr.symm,left.valueEq.trans right.valueEq.symm,?_,?_⟩
    · unfold RLPUInt.RISCV64.link portCall called
      rw [read_put_other _ _ _ _ (by decide),read_put,read_put_other _ _ _ _ (by decide),read_put]
    · rw [left.known,right.known,left.sp,right.sp]
  have tr3 := links.scalar.publicTrace _ _ _ _ _ _ _ _
    p1.portEntry p2.portEntry eq3 p1.portCall p2.portCall
  have step3 : g.toPort = h.toPort := by
    rw [p1.toPort,p2.toPort]
  have eq4 : Reply.RISCV64.Comparable (response r) (response r) c c' (replyCall m base (atField l (response r).payload.length) l.scratch.base) (replyCall m' base (atField l (response r).payload.length) l.scratch.base) := by
    have left := (a.replyStep p1.replyAt).2.2.2.2.1
    have right := (b.replyStep p2.replyAt).2.2.2.2.1
    refine ⟨rfl,same.choices,same.bind,?_,?_⟩
    · rw [left.pc,right.pc]
    · unfold stackPointer; rw [left.sp,right.sp]
  have tr4 := links.send.publicTrace p (childPC base .reply) l i k (response r) (response r) (loan l code) c c' _ _
    p1.replyEntry p2.replyEntry eq4 _ _ _ _ p1.replyCall p2.replyCall
  have step4 : g.toReply = h.toReply := by
    rw [p1.toReply,p2.toReply]
  cases g
  cases h
  simp only [Answer.mk.injEq]
  exact ⟨step0,tr0,step1,tr1,step2,tr2,step3,tr3,step4,tr4⟩

end Discv5.OnPing.RISCV64
