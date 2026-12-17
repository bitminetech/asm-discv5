import ImportedProofs.Discv5NodesSend.X86_64Return

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {v : Cpu} {e : Trace}

structure Outcome (auth : MsgFinish.X86_64.Authority) (r : Request) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (initial : Cpu) (e : Trace) (v : Cpu) : Prop where
  walk : Walked auth l r initial e.opening e.rounds
  done : e.rounds.length = r.records.length
  branch : e.last = (selectTrace initial.rip)
  call : e.toReply = (replyEvents initial.rip (stack initial).base)
  restore : e.restore = (finishTrace initial)
  abi : Returned initial v
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  result : SendMessage.Functional l i (byteView initial.mem) (byteView v.mem)
  reply : ∃ m z, Selected r initial r.records.length m ∧
    Reply.X86_64.Entry auth (response r) c (replyCall initial.rip m) ∧
    Reply.X86_64.Execution c (replyCall initial.rip m) e.reply z ∧ v.mem = z.mem

theorem decompose (h : Interface auth r c initial) (run : Execution c initial e v) :
    Outcome auth r c initial e v := by
  obtain ⟨s,y,b,z,walk,stop,seg,len,path,sz,body,leave,n⟩ := run
  have o := h.origin
  obtain ⟨cur,facts⟩ := h.walked walk
  have eq : e.rounds.length = r.records.length := by
    have := mt (cur.test o facts.bound).2 stop
    exact Nat.le_antisymm facts.bound (Nat.le_of_not_gt this)
  rw [eq] at cur
  have reach : Reached initial r.records.length s := ⟨_,_,walk,eq⟩
  obtain ⟨test,_⟩ := cur.select o
  obtain ⟨rfl,last⟩ := seg.segment_unique test len
  have here : Selected r initial r.records.length (tested initial.rip (index r r.records.length) r.hi s) := ⟨_,reach,rfl⟩
  obtain ⟨segment,width,host,_⟩ := h.replyStep here
  obtain ⟨rfl,events⟩ := path.segment_unique segment (sz.trans width.symm)
  obtain ⟨u,final,same,abi,out,text⟩ := h.restore here body
  obtain ⟨rfl,obs⟩ := leave.segment_unique final (n.trans (restore_size initial).symm)
  exact ⟨facts,eq,last,events,obs,abi,text,out,_,_,here,host,body,same⟩

def Budget (r : Request) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) (n : Nat) : Prop :=
  ∃ m w ws, Selected r initial r.records.length m ∧
    MsgFinish.X86_64.Completed (Reply.X86_64.first (replyCall initial.rip m)) w ws ∧
      n ≤ 36000 + (21 + 1400 + SendMessage.X86_64.instructionBound c (Reply.X86_64.sendCall (replyCall initial.rip m).rip w))

theorem run_bounded (h : Interface auth r c initial) : ∃ e v, Execution c initial e v ∧ Budget r c initial e.steps := by
  obtain ⟨e,ds,s,walk,eq,first,rounds⟩ := h.walk (Nat.le_refl r.records.length)
  have cur := (h.walked walk).1
  rw [eq] at cur
  have o := h.origin
  have stop := mt (cur.test o (Nat.le_refl _)).1 (Nat.lt_irrefl _)
  have reach : Reached initial r.records.length s := ⟨_,_,walk,eq⟩
  obtain ⟨test,_⟩ := cur.select o
  let m := (tested initial.rip (index r r.records.length) r.hi s)
  have here : Selected r initial r.records.length m := ⟨_,reach,rfl⟩
  obtain ⟨segment,width,host,_⟩ := h.replyStep here
  have sub := links.send.termination auth l i (response r) (loan l code) c (replyCall initial.rip m) host
  obtain ⟨ys,z,body⟩ := sub.1
  obtain ⟨_,j,js,finish,bound⟩ := sub
  obtain ⟨u,final,_⟩ := h.restore here body
  refine ⟨⟨e,ds,(selectTrace initial.rip),(replyEvents initial.rip (stack initial).base),ys,(finishTrace initial)⟩,u,
    ⟨s,m,_,z,walk,stop,test,rfl,segment,width,body,final,restore_size initial⟩,
    m,j,js,here,finish,?_⟩
  have fits := o.source.range
  unfold Request.stop at fits
  have upper := bound _ _ body
  change e.steps + (ds.map Round.steps).sum + 2 + 4 + ys.steps + 8 ≤ _
  omega

end Discv5.NodesSend.X86_64
