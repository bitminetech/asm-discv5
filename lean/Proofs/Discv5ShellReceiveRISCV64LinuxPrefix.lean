import Proofs.Discv5ShellReceiveRISCV64LinuxDeterminism

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion pc sp link)

set_option maxRecDepth 15000

local notation "ClockObs" => Discv5.ShellNow.LinuxRISCV64.Observation
local notation "ClockPrefix" => Discv5.ShellNow.LinuxRISCV64.Replay
local notation "ClockEntry" => Discv5.ShellNow.LinuxRISCV64.Entry
local notation "EndpointPrefix" => Discv5.ShellEndpoint.LinuxRISCV64.Replay
local notation "EndpointEntry" => Discv5.ShellEndpoint.LinuxRISCV64.Entry

def clockInputs (c : ClockCompletion) (trace : List ClockObs) : List Effect :=
  if trace.any (fun event => event.call.isSome) then [.clock c] else []

inductive Prefix (place : Placement) (owner : Machine) : Machine → List Observation → List Effect → Prop where
  | caller {u events effects} (run : Replay place owner owner events effects u) :
    Prefix place owner u events effects
  | clock {entry u events effects before} (c : ClockCompletion)
      (run : Replay place owner owner events effects entry) (address : pc entry = clockBase (pc owner))
      (returns : clockLink owner entry) (stack : sp entry = wrapperStack owner)
      (checked : ClockEntry (clockPlacement place entry) entry)
      (inside : ClockPrefix (clockPlacement place entry) c (pc entry) (sp entry) (link entry) entry before u) :
    Prefix place owner u (events ++ before.map .clock) (effects ++ clockInputs c before)
  | endpoint {entry u events effects before}
      (run : Replay place owner owner events effects entry) (address : pc entry = endpointBase (pc owner))
      (returns : link entry = pc owner + BitVec.ofNat 64 (endpointCall + 4))
      (checked : EndpointEntry (endpointPlacement place entry) entry)
      (source : readLoan place owner (readGPR entry (r 10)) 24)
      (target : writeLoan place owner (readGPR entry (r 11)) 32)
      (inside : EndpointPrefix (pc entry) (link entry) entry before u) :
    Prefix place owner u (events ++ before.map .endpoint) effects

inductive Suffix (place : Placement) (owner : Machine) :
    Machine → List Observation → Machine → Prop where
  | caller {mid final trace effects}
      (rest : Replay place owner mid trace effects final) : Suffix place owner mid trace final
  | clock {entry mid returned final childTrace tail effects} (c : ClockCompletion)
      (rest : ClockPrefix (clockPlacement place entry) c (pc entry) (sp entry) (link entry) mid childTrace returned)
      (later : Replay place owner returned tail effects final) :
    Suffix place owner mid (childTrace.map .clock ++ tail) final
  | endpoint {entry mid returned final childTrace tail effects}
      (rest : EndpointPrefix (pc entry) (link entry) mid childTrace returned)
      (later : Replay place owner returned tail effects final) :
    Suffix place owner mid (childTrace.map .endpoint ++ tail) final

private theorem clockRelabel {place : Discv5.ShellNow.LinuxRISCV64.Placement}
    {base stack stop : Address} {c d : ClockCompletion} {s t : Machine} {trace : List ClockObs}
    (path : ClockPrefix place c base stack stop s trace t)
    (quiet : trace.any (fun event => event.call.isSome) = false) :
    ClockPrefix place d base stack stop s trace t := by
  induction path with
  | done => exact .done _
  | next i ordinary atPC live fetch decode retired _ ih =>
    have remaining := (Bool.or_eq_false_iff.mp quiet).2
    exact .next i ordinary atPC live fetch decode retired (ih remaining)
  | clock => contradiction

theorem clockCompatible {place : Discv5.ShellNow.LinuxRISCV64.Placement}
    {base stack stop : Address} {c d : ClockCompletion} {s t : Machine} {trace : List ClockObs}
    (path : ClockPrefix place c base stack stop s trace t)
    (same : trace.any (fun event => event.call.isSome) = true → c = d) :
    ClockPrefix place d base stack stop s trace t := by
  by_cases used : trace.any (fun event => event.call.isSome) = true
  · cases same used
    exact path
  · exact clockRelabel path (by cases h : trace.any (fun event => event.call.isSome) <;> simp_all)

def runTrace {place : Placement} {owner s t : Machine} {trace : List Observation} {effects : List Effect}
    (_ : Replay place owner s trace effects t) : List Observation := trace

def runEffects {place : Placement} {owner s t : Machine} {trace : List Observation} {effects : List Effect}
    (_ : Replay place owner s trace effects t) : List Effect := effects

theorem Prefix.extendTrace {place : Placement} {owner mid final : Machine}
    {before trace : List Observation} {effects actual : List Effect} {rest : List NativeInput}
    (pre : Prefix place owner mid before effects) (full : Finished place owner final trace actual)
    (receipt : actual.map Effect.input = effects.map Effect.input ++ rest)
    (outsideClock : link owner ≠ clockBase (pc owner))
    (outsideEndpoint : link owner ≠ endpointBase (pc owner)) :
    ∃ remainingTrace, trace = before ++ remainingTrace ∧ Suffix place owner mid remainingTrace final := by
  cases pre with
  | caller run =>
    obtain ⟨remainingTrace, _, eq, _, _, tail⟩ := run.extend full.1 receipt full.2
    exact ⟨remainingTrace, eq, .caller tail⟩
  | endpoint run address returns checked src dst path =>
    obtain ⟨_, _, eq, _, _, tail⟩ := run.extend full.1 receipt full.2
    cases tail with
    | done => exact (outsideEndpoint ((by simp [pc, full.2] : pc final = link owner).symm.trans address)).elim
    | ordinary _ fetched => exact (actualNotEndpoint fetched address).elim
    | clock _ _ _ atPC => exact (clockNotEndpoint _ (atPC.symm.trans address)).elim
    | poll _ fetched => exact (actualNotEndpoint fetched address).elim
    | receive _ fetched => exact (actualNotEndpoint fetched address).elim
    | endpoint childPlace linked atPC live ret checked src dst child later =>
      obtain ⟨remainingTrace, traceEq, follow⟩ := child.1.prefix child.2 path
      refine ⟨remainingTrace.map .endpoint ++ runTrace later, ?_, .endpoint (entry := _) follow later⟩
      rw [eq, traceEq, List.map_append]
      simp only [runTrace, List.append_assoc]
  | @clock entry u events effects before c run address ret stack checked path =>
    rw [List.map_append, List.append_assoc] at receipt
    obtain ⟨_, _, eq, _, tailReceipt, tail⟩ := run.extend full.1 receipt full.2
    cases tail with
    | done => exact (outsideClock ((by simp [pc, full.2] : pc final = link owner).symm.trans address)).elim
    | ordinary _ fetched => exact (actualNotClock fetched address).elim
    | endpoint _ _ atPC => exact (clockNotEndpoint _ (address.symm.trans atPC)).elim
    | poll _ fetched => exact (actualNotClock fetched address).elim
    | receive _ fetched => exact (actualNotClock fetched address).elim
    | clock eventual childPlace linked atPC live returns stack checked child later =>
      cases linked
      have agreeing : before.any (fun event => event.call.isSome) = true → c = eventual := by
        intro observed
        change (.clock eventual :: runEffects later).map Effect.input = (clockInputs c before).map Effect.input ++ rest at tailReceipt
        simp only [clockInputs, observed, if_true, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil, Effect.input, List.cons.injEq] at tailReceipt
        exact (NativeInput.clock.inj tailReceipt.1).symm
      obtain ⟨remainingTrace, traceEq, follow⟩ := child.1.prefix child.2 (clockCompatible path agreeing)
      refine ⟨remainingTrace.map .clock ++ runTrace later, ?_, .clock (entry := _) eventual follow later⟩
      rw [eq, traceEq, List.map_append]
      simp only [runTrace, List.append_assoc]

end Discv5.ShellReceive.RISCV64.Linux
