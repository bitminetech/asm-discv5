import Proofs.Discv5ShellReceiveMacOSArm64InitialFrame

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

variable {trace : Trace}

/-- Bind the actual body, schedule and returned machine to the requested
clock sample and to each native contract in causal order. -/
def Receipts (r : Response i samples) (l : Loader) (trace : Trace)
    (body : List Observation) (schedule : List Binding.Event) (z : State) :=
  let s := i.s
  let exports := i.exports
  let api := i.api
  let c := context s exports i.process
  let k := l.advance c timebaseImport
  let xs := firstPath s (l.flags timebaseImport.pointerSlot)
  let events := l.events c timebaseImport
  let out := savedBase s + 216
  let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
  ∃ w dest j checks ys more,
    BeforeImport s exports api samples trace w ∧ GuardChoice c samples k j checks ∧
    dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
    Physical s exports api l.binder samples l.writes trace xs events dest ∧
    Physical s exports api l.binder samples l.writes trace xs
      (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
    Certified
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
      (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
      ys more z (r.contracts checks) ∧
    body = xs ++ ys ∧ schedule =
      (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more

def MemoryFrame (r : Response i samples) (t : State) :=
  ∀ a, OutsideFixed i a → r.clear a → t.mem.cells a = i.s.mem.cells a

def Framed (r : Response i samples) (l : Loader) (tr : Trace) (event : Event) :=
  ∃ xs schedule t, AtBoundary r.watch i l samples tr xs schedule t ∧
    Receipts r l tr xs schedule t ∧ ReturnABI i.s t ∧ MemoryFrame r t ∧ EventImage t.mem (i.s.readReg64 .x2) event ∧
    ∀ other ys v, Physical i.s i.exports i.api l.binder samples l.writes other ys schedule v →
      ExternalPC i.s.pc v.pc →
      ReturnABI i.s v ∧ MemoryFrame r v ∧ EventImage v.mem (i.s.readReg64 .x2) event ∧
      other.start.entry.length + other.start.clock.length + ys.length ≤ 744

theorem Delivered.framed {r : Response i samples} {event : Event}
    (done : Delivered r.watch r l trace event) (g : Grants i) (load : LoadGrants r.watch i l)
    {limit : Nat} {result : State}
    (measured : Measured i.s i.exports i.api samples trace result limit)
    (outside : ExternalPC i.s.pc (i.s.readReg64 .lr)) (front : trace.length ≤ 318) :
    Framed r l trace event := by
  obtain ⟨_,clockDest,_,_,v,_,_,pre,choice,frame,img,bound,pc,args,before,scaled,cert,path⟩ := done
  have last : ExternalPC i.s.pc v.pc := by rw [frame.pc];exact outside
  have safe := (protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects
  have endState := at_boundary g load path last front bound safe
  have abi := return_abi frame endState.2.2.2.1
  have mem : MemoryFrame r v := by
    intro a h sep
    have seen : r.watch a := .inl ⟨h,sep⟩
    have keep := (loaded_frame_rules load seen).guarded cert
      (h.contracts g (OutsideFixed.guard choice) r sep)
    exact keep.trans (h.initial load pre)
  refine ⟨_,_,v,endState,?_,abi,mem,img,?_⟩
  · exact ⟨_,clockDest,_,_,_,_,pre,choice,pc,args,before,scaled,cert.certificate,rfl,rfl⟩
  intro other ys u run final
  obtain ⟨first,second,rfl,rfl⟩ := endState.2.2.2.2.1.1 _ _ _ run final
  rw [← first,← second]
  exact ⟨abi,mem,img,endState.2.2.1⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
