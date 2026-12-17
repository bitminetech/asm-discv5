import ImportedProofs.Discv5OnPong.X86_64ChildStack
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {u : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {c : RequestEnd.X86_64.Driver l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u}

theorem end_entry (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .request_end) (sitePC initial.rip 80))
    (arg : EndArgs l j u)
    (h : Publication l i d (byteView initial.mem) (byteView s.mem)) (matchId : matched i = some j)
    (host : RequestEnd.X86_64.PongHost auth c) :
    RequestEnd.X86_64.Boundary auth c := by
  apply host.boundary
  obtain ⟨low,_,_⟩ := call.bounds o
  have apart : (RequestEnd.X86_64.stack u).Disjoint (RequestEnd.X86_64.callerCode u) := by
    intro q memberQ hit
    exact o.envelope.child.separate q (host.image q hit) (call.outer_inside o memberQ)
  have ready : RequestEnd.X86_64.SaveEntry u := {
    running := call.live
    ownImage := host.ownImage
    codeValid := host.codeValid
    stackLower := by omega
    stackSeparate := apart
    returnOutside := host.returnOutside }
  exact {
    entry := ready
    arch := o.arch
    sp := call.outer_base o
    work := arg.first
    image := host.image
    envelope := o.envelope.child
    req := arg.second
    ok := arg.third
    before := (h.keep o.before.valid call.setup.same).next o.before o.retire matchId
    direction := call.direction
    child := host.child
    valid := host.valid
    back := host.back }

theorem end_post {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .request_end) (sitePC initial.rip 80))
    (h : Publication l i d (byteView initial.mem) (byteView s.mem))
    (env : RequestEnd.X86_64.Boundary auth c)
    (run : RequestEnd.X86_64.Execution c ys t) :
    Pinned l code initial (sitePC initial.rip 80) t ∧
    Closed l i d j (byteView initial.mem) (byteView t.mem) := by
  have checked := X86_64.discv5_request_end.equal
  have result := (checked.reference
    l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u auth c env ys t run).1
  have ret := checked.abi
    l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u auth c env ys t run
  have save := (checked.concurrency
    l (ending l i (after i d) j) (fun _ => after i d) (after i d) (borrow l code) u auth c env ys t run).text
  exact ⟨call.resume ret save,⟨(byteView u.mem),h.keep o.before.valid call.setup.same,retired result⟩⟩

end Discv5.OnPong.X86_64
