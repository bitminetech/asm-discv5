import Proofs.Discv5ShellReceiveMacOSX86InitialFrame

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

open Discv5.ShellReceive.X86_64.Linux (EventImage)

variable {trace : Trace}

/-- Bind the actual body, schedule and returned machine to the requested
clock sample and to each native contract in causal order. -/
def Receipts (r : Response i c) (l : Loader) (trace : Trace)
    (body : List Access) (schedule : List Binding.Event) (v : Cpu) :=
  let s := i.s
  let exports := i.exports
  let api := i.api
  ∃ u ys events, Decision s exports c u ∧
    Physical s exports api l.binder c l.writes trace (guardTrace s) [] (changeBytes l.writes u) ∧
    Certified
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
      (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events v r.contracts ∧
    body = guardTrace s ++ ys ∧ schedule = events

def MemoryFrame (r : Response i c) (t : Cpu) :=
  ∀ a, OutsideFixed i a → r.clear a → t.mem.read a = i.s.mem.read a

def Framed (r : Response i c) (l : Loader) (tr : Trace) (event : Event) :=
  ∃ xs schedule t, AtBoundary r.watch i l c tr xs schedule t ∧
    Receipts r l tr xs schedule t ∧ ReturnABI i.s t ∧ MemoryFrame r t ∧ EventImage i.s t event ∧
    ∀ other ys v, Physical i.s i.exports i.api l.binder c l.writes other ys schedule v →
      ExternalPC i.s.rip v.rip →
      ReturnABI i.s v ∧ MemoryFrame r v ∧ EventImage i.s v event ∧
      other.entry.length + other.clock.length + ys.length ≤ 511

theorem Delivered.framed {r : Response i c} {event : Event}
    (done : Delivered r.watch r l trace event) (g : Loans i) (load : LoadGrants r.watch i l)
    {limit : Nat} {result : Cpu}
    (measured : Measured i.s i.exports i.api c trace result limit)
    (outside : ExternalPC i.s.rip (continuation i.s)) (front : trace.length ≤ 228) :
    Framed r l trace event := by
  obtain ⟨_,v,_,_,decision,pre,frame,img,bound,cert,path⟩ := done
  have last : ExternalPC i.s.rip v.rip := by rw [frame.pc];exact outside
  have safe := (protected_start g load measured).extend cert.readsWrites cert.effects
  have endState := at_boundary g load path last front bound safe
  have abi := return_abi frame g.entry.start.entry.forward endState.2.2.2.1
  have mem : MemoryFrame r v := by
    intro a h sep
    have seen : r.watch a := .inl ⟨h,sep⟩
    have keep := (loaded_frame_rules load seen).guarded cert
      (h.contracts g r sep)
    exact keep.trans (h.initial g load pre (safe a seen).before)
  refine ⟨_,_,v,endState,?_,abi,mem,img,?_⟩
  · exact ⟨_,_,_,decision,pre,cert.certificate,rfl,rfl⟩
  intro other ys u run final
  obtain ⟨first,second,rfl,rfl⟩ := endState.2.2.2.2.1.1 _ _ _ run final
  rw [← first,← second]
  exact ⟨abi,mem,img,endState.2.2.1⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
