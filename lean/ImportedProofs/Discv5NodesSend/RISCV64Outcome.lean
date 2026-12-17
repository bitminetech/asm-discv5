import ImportedProofs.Discv5NodesSend.RISCV64Return

noncomputable section

namespace Discv5.NodesSend.RISCV64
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

variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {v : Machine} {e : Trace}

structure Outcome (base : Address) (r : Request) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (initial : Machine) (e : Trace) (v : Machine) : Prop where
  walk : Walked p base l r initial e.opening e.rounds
  done : e.rounds.length = r.records.length
  branch : e.last = (selectTrace base)
  call : e.toReply = (replyEvents base)
  restore : e.restore = (exitTrace initial base)
  abi : Returned initial v
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  result : SendMessage.Functional l i (ramView p initial) (ramView p v)
  reply : ∃ m z, Selected p base r initial r.records.length m ∧
    Reply.RISCV64.Entry (childPC base .reply) (response r) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) ∧
    Reply.RISCV64.Execution (childPC base .reply) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) e.reply z ∧ v.mem = z.mem

theorem decompose (h : Interface base r c initial) (run : Execution base c initial e v) :
    Outcome base r c initial e v := by
  obtain ⟨s,y,b,z,walk,stop,seg,len,path,sz,body,leave,n⟩ := run
  have o := h.origin
  obtain ⟨cur,facts⟩ := h.walked walk
  have eq : e.rounds.length = r.records.length := by
    have := mt (cur.test o facts.bound).2 stop
    exact Nat.le_antisymm facts.bound (Nat.le_of_not_gt this)
  rw [eq] at cur
  have reach : Reached p base initial r.records.length s := ⟨_,_,walk,eq⟩
  obtain ⟨test,_⟩ := cur.select (h.testRead _ _ reach)
  obtain ⟨rfl,last⟩ := seg.segment_unique test len
  have here : Selected p base r initial r.records.length (tested base (index r r.records.length) r.hi s) := ⟨_,reach,rfl⟩
  obtain ⟨segment,width,host,_⟩ := h.replyStep here
  obtain ⟨rfl,events⟩ := path.segment_unique segment (sz.trans width.symm)
  obtain ⟨u,final,same,abi,out,text⟩ := h.restore here body
  obtain ⟨rfl,obs⟩ := leave.segment_unique final (n.trans (restore_size initial base).symm)
  exact ⟨facts,eq,last,events,obs,abi,text,out,_,_,here,host,body,same⟩

def Budget (base : Address) (r : Request) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) (n : Nat) : Prop :=
  ∃ m w ws, Selected p base r initial r.records.length m ∧
    MsgFinish.RISCV64.Completed (Reply.RISCV64.childPC (childPC base .reply) .finishMessage) (Reply.RISCV64.first p (childPC base .reply) (replyCall m base l.scratch.base (atField l (response r).payload.length)) l) w ws ∧
      n ≤ 36000 + (35 + 9200 + SendMessage.RISCV64.instructionBound c (Reply.RISCV64.sendCall w (childPC base .reply) l.scratch.base))

theorem run_bounded (h : Interface base r c initial) : ∃ e v, Execution base c initial e v ∧ Budget base r c initial e.steps := by
  obtain ⟨e,ds,s,walk,eq,first,rounds⟩ := h.walk (Nat.le_refl r.records.length)
  have cur := (h.walked walk).1
  rw [eq] at cur
  have o := h.origin
  have stop := mt (cur.test o (Nat.le_refl _)).1 (Nat.lt_irrefl _)
  have reach : Reached p base initial r.records.length s := ⟨_,_,walk,eq⟩
  obtain ⟨test,_⟩ := cur.select (h.testRead _ _ reach)
  let m := (tested base (index r r.records.length) r.hi s)
  have here : Selected p base r initial r.records.length m := ⟨_,reach,rfl⟩
  obtain ⟨segment,width,host,_⟩ := h.replyStep here
  have sub := links.send.termination p (childPC base .reply) l i (response r) (loan l code) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) host
  obtain ⟨ys,z,body⟩ := sub.1
  obtain ⟨_,j,js,finish,bound⟩ := sub
  obtain ⟨u,final,_⟩ := h.restore here body
  refine ⟨⟨e,ds,(selectTrace base),(replyEvents base),ys,(exitTrace initial base)⟩,u,
    ⟨s,m,_,z,walk,stop,test,rfl,segment,width,body,final,restore_size initial base⟩,
    m,j,js,here,finish,?_⟩
  have fits := o.source.range
  unfold Request.stop at fits
  have upper := bound _ _ body
  change e.steps + (ds.map Round.steps).sum + 1 + 4 + ys.steps + 15 ≤ _
  omega

end Discv5.NodesSend.RISCV64
