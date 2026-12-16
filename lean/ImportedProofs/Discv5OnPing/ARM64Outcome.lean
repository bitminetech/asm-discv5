import ImportedProofs.Discv5OnPing.ARM64Route

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {y u w k m z v : State}
variable {e : Trace} {a : Answer}

structure Outcome (r : Request) (d : Table) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (initial : State) (e : Trace) (v : State) : Prop where
  probe : ∃ s t y, ProbedPath l d initial e.probe s t y
  restore : e.restore = (finishTrace initial)
  abi : Returned initial v
  text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q
  result : match e.answer with
    | none => Table.status initial.mem l d = 0#64 ∧ Reply.Stable l initial.mem v.mem
    | some a => Table.status initial.mem l d ≠ 0#64 ∧
      SendMessage.Functional l i initial.mem v.mem ∧
      ∃ y u w k m z, Route r c initial y a u w k m z ∧ v.mem = z.mem

theorem decompose (h : Interface r d c initial) (run : Execution c initial e v) :
    Outcome r d c initial e v := by
  obtain ⟨t,y,z,probe,branch,ret,n⟩ := run
  obtain ⟨s,p⟩ := h.front.decompose probe
  have width := restore_size initial
  cases choice : e.answer with
  | none =>
    rw [choice] at branch
    obtain ⟨bad,rfl⟩ := branch
    obtain ⟨w,leave,eq,abi⟩ := p.drop h.front bad (h.drop _ _ _ probe bad)
    obtain ⟨rfl,post⟩ := ret.segment_unique leave (n.trans width.symm)
    obtain ⟨keep,text⟩ := p.unchanged h.front eq
    refine ⟨⟨_,_,_,p⟩,post,abi,text,?_⟩
    rw [choice]
    exact ⟨p.valid.symm.trans bad,keep⟩
  | some a =>
    rw [choice] at branch
    obtain ⟨good,body⟩ := branch
    obtain ⟨u,w,k,m,path⟩ := route h ⟨_,_,probe,good⟩ body
    obtain ⟨v',leave,eq,abi,data,text⟩ := h.restore path.replyAt path.replyCall
    obtain ⟨rfl,post⟩ := ret.segment_unique leave (n.trans width.symm)
    refine ⟨⟨_,_,_,p⟩,post,abi,text,?_⟩
    rw [choice]
    exact ⟨fun he => good (p.valid.trans he),data,_,_,_,_,_,_,path,eq⟩

end Discv5.OnPing.ARM64
