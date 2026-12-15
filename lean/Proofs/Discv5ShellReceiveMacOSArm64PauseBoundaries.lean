import Proofs.Discv5ShellReceiveMacOSArm64LoadedReturn
import Proofs.Discv5ShellReceiveMacOSArm64PausedLoaded

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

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

def Reached (watch : Address → Prop) (i : Input) (l : Loader) (samples : ClockSamples) (tr : Trace) (op : NativeService) :=
  ∃ xs schedule t, AtBoundary watch i l samples tr xs schedule t ∧ t.pc = i.exports op.symbol

def PauseData.reached (watch : Address → Prop) (l : Loader) (tr : Trace) : Pause i samples → Prop
  | .single .. | .pair .. => Reached watch i l samples tr (.common .poll)
  | .singleSocket .. | .pairSocket .. | .selectedSocket .. => Reached watch i l samples tr (.common .receive)
  | .registration .. => Reached watch i l samples tr (.common .armQueue) ∧
      Reached watch i l samples tr (.common .cancellationState)
  | .selected .. => Reached watch i l samples tr (.common .select) ∧
      Reached watch i l samples tr (.common .cancellationState)

variable {trace : Trace}

theorem reached_export {op : NativeService} (g : Grants i) (load : LoadGrants watch i l)
    {ys events} (path : Physical i.s i.exports i.api l.binder samples l.writes trace ys events t)
    (pc : t.pc = i.exports op.symbol)
    (front : trace.length ≤ 318) (len : ys.length ≤ 426)
    (safe : ProtectedTrace watch i trace ys events) :
    Reached watch i l samples trace op :=
  ⟨ys,events,t,at_boundary g load path (by rw [pc];exact load.layout op) front len safe,pc⟩

theorem pause_boundaries (g : Grants i) (load : LoadGrants watch i l) (p : Pause i samples)
    {limit : Nat} {result : State}
    (measured : Measured i.s i.exports i.api samples trace result limit)
    (front : trace.length ≤ 318) (arrive : p.arrival watch l trace) :
    p.reached watch l trace := by
  cases p with
  | single =>
    obtain ⟨_,clockDest,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,cert,_,pc,_,_,path,reads,calls⟩ := arrive
    exact reached_export (op := (.common .poll)) g load path pc front (Nat.le_trans len (by decide))
      (((protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects).extend reads calls)
  | singleSocket =>
    obtain ⟨_,clockDest,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,cert,_,pc,_,_,path,reads,calls⟩ := arrive
    exact reached_export (op := (.common .receive)) g load path pc front (Nat.le_trans len (by decide))
      (((protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects).extend reads calls)
  | registration =>
    obtain ⟨wait,enable⟩ := arrive
    constructor
    · obtain ⟨_,clockDest,_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,cert,_,pc,_,_,_,path,reads,calls⟩ := wait
      exact reached_export (op := (.common .armQueue)) g load path pc front (Nat.le_trans len (by decide))
        (((protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects).extend reads calls)
    · obtain ⟨_,clockDest,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,cert,_,pc,_,_,path,reads,calls⟩ := enable
      exact reached_export (op := (.common .cancellationState)) g load path pc front (Nat.le_trans len (by decide))
        (((protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects).extend reads calls)
  | pair =>
    obtain ⟨_,clockDest,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,cert,_,pc,_,_,_,_,path,reads,calls⟩ := arrive
    exact reached_export (op := (.common .poll)) g load path pc front (Nat.le_trans len (by decide))
      (((protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects).extend reads calls)
  | pairSocket =>
    obtain ⟨_,clockDest,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cert,_,len,pc,_,_,path,reads,calls⟩ := arrive
    exact reached_export (op := (.common .receive)) g load path pc front (Nat.le_trans len (by decide))
      (((protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects).extend reads calls)
  | selected =>
    obtain ⟨wait,enable⟩ := arrive
    constructor
    · obtain ⟨_,clockDest,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,cert,_,pc,_,_,_,_,_,path,reads,calls⟩ := wait
      exact reached_export (op := (.common .select)) g load path pc front (Nat.le_trans len (by decide))
        (((protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects).extend reads calls)
    · obtain ⟨_,clockDest,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,cert,_,pc,_,_,_,_,_,path,reads,calls⟩ := enable
      exact reached_export (op := (.common .cancellationState)) g load path pc front (Nat.le_trans len (by decide))
        (((protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects).extend reads calls)
  | selectedSocket =>
    obtain ⟨_,clockDest,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cert,_,len,pc,_,_,path,reads,calls⟩ := arrive
    exact reached_export (op := (.common .receive)) g load path pc front (Nat.le_trans len (by decide))
      (((protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects).extend reads calls)

theorem restore_boundary (g : Grants i) (load : LoadGrants watch i l) {r : Response i samples}
    {limit : Nat} {result : State}
    (measured : Measured i.s i.exports i.api samples trace result limit)
    (front : trace.length ≤ 318) (arrive : RestoreArrival watch r l trace) :
    Reached watch i l samples trace (.common .cancellationState) := by
  obtain ⟨_,clockDest,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cert,_,_,len,path,pc,_,_,_,reads,calls⟩ := arrive
  exact reached_export g load path pc front len
    (((protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects).extend reads calls)

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
