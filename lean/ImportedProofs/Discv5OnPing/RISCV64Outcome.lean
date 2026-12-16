import ImportedProofs.Discv5OnPing.RISCV64Route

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

variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {y u w k m z v : Machine}
variable {e : Trace} {a : Answer}

structure Outcome (base : Address) (r : Request) (d : Table) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (initial : Machine) (e : Trace) (v : Machine) : Prop where
  probe : ∃ s t y, ProbedPath p base l d initial e.probe s t y
  restore : e.restore = (exitTrace initial base)
  abi : Returned initial v
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  result : match e.answer with
    | none => Table.status (ramView p initial) l d = 0#64 ∧ Reply.Stable l (ramView p initial) (ramView p v)
    | some a => Table.status (ramView p initial) l d ≠ 0#64 ∧
      SendMessage.Functional l i (ramView p initial) (ramView p v) ∧
      ∃ y u w k m z, Route base r c initial y a u w k m z ∧ v.mem = z.mem

theorem decompose (h : Interface base r d c initial) (run : Execution base c initial e v) :
    Outcome base r d c initial e v := by
  obtain ⟨t,y,z,probe,branch,ret,n⟩ := run
  obtain ⟨s,p⟩ := h.front.decompose probe
  have width := restore_size initial base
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

end Discv5.OnPing.RISCV64
