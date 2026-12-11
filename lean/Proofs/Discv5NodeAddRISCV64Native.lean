import Proofs.Discv5NodeAddRISCV64NativeDispatch

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.Bucket.RISCV64 (Access)
open Discv5.LogDistance.RISCV64 (Machine Encoding)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

structure Retired (s t : Machine) : Prop where
  actual : ∃ (encoding : Encoding) (instr : instruction),
    (fetch ()).run s = .ok encoding.fetchResult s ∧
    encoding.decode.run s = .ok instr s ∧
    (nativeRetireDecoded encoding.width instr).run s = .ok true t

private theorem Retired.leaf {s t : Machine} {encoding : Discv5.LoadBE.RISCV64.Encoding}
    {instr : instruction} (fetched : (fetch ()).run s = .ok encoding.fetchResult s)
    (decoded : encoding.decode.run s = .ok instr s)
    (retired : (nativeRetireDecoded encoding.width instr).run s = .ok true t) : Retired s t := by
  exact ⟨convertEncoding encoding,instr,by rw [converted_fetch]; exact fetched,
    by rw [converted_decode]; exact decoded,by rw [converted_width]; exact retired⟩

theorem Retired.deterministic {s t u : Machine} (left : Retired s t) (right : Retired s u) : t = u := by
  obtain ⟨a,i,af,ad,ar⟩ := left.actual
  obtain ⟨b,j,bf,bd,br⟩ := right.actual
  have encoded := (EStateM.Result.ok.inj (af.symm.trans bf)).1
  have same : a = b := by cases a <;> cases b <;> simp_all [Encoding.fetchResult]
  subst b
  have decoded := (EStateM.Result.ok.inj (ad.symm.trans bd)).1
  subst j
  exact (EStateM.Result.ok.inj (ar.symm.trans br)).2

theorem NativeStep.retired {s t : Machine} {base : Address} {event : Access}
    (step : NativeStep base s event t) : Retired s t := by
  cases step with
  | caller site member _ fetched decoded retired =>
    rw [caller_native_retire member] at retired
    exact ⟨site.encoding,site.instr,fetched,decoded,retired⟩
  | endpoint actual =>
    cases actual with
    | next site member _ _ fetched decoded retired rest =>
      cases rest
      rw [endpoint_native_retire member] at retired
      exact .leaf fetched decoded retired
  | sameId actual =>
    cases actual with
    | next site member _ fetched decoded retired rest =>
      cases rest
      rw [equal_native_retire member] at retired
      exact .leaf fetched decoded retired
  | find actual _ =>
    cases actual with
    | caller site member _ _ fetched decoded retired rest =>
      cases rest
      rw [find_native_retire member] at retired
      exact ⟨site.encoding,site.instr,fetched,decoded,retired⟩
    | callee site member _ _ fetched decoded retired rest =>
      cases rest
      rw [equal_native_retire member] at retired
      exact .leaf fetched decoded retired
  | fits _ actual =>
    cases actual with
    | next site member _ _ fetched decoded retired rest =>
      cases rest
      rw [fits_native_retire member] at retired
      exact ⟨site.encoding,site.instr,fetched,decoded,retired⟩
  | lan actual =>
    cases actual with
    | next site member _ _ fetched decoded retired rest =>
      cases rest
      rw [lan_native_retire member] at retired
      exact .leaf fetched decoded retired
  | «prefix» actual =>
    cases actual with
    | next site member _ fetched decoded retired rest =>
      cases rest
      rw [prefix_native_retire member] at retired
      exact .leaf fetched decoded retired
  | bucket actual =>
    cases actual with
    | next site member _ _ fetched decoded retired rest =>
      cases rest
      rw [bucket_native_retire member] at retired
      exact ⟨site.encoding,site.instr,fetched,decoded,retired⟩
  | distance actual =>
    cases actual with
    | next site member _ fetched decoded retired _ rest =>
      cases rest
      rw [distance_native_retire member] at retired
      exact ⟨site.encoding,site.instr,fetched,decoded,retired⟩
  | count actual =>
    cases actual with
    | next site member _ fetched decoded retired rest =>
      cases rest
      rw [count_native_retire member] at retired
      exact .leaf fetched decoded retired
  | zero actual =>
    cases actual with
    | next site member _ _ fetched decoded retired _ rest =>
      cases rest
      rw [zero_native_retire member] at retired
      exact .leaf fetched decoded retired
  | copy actual =>
    cases actual with
    | next site member _ fetched decoded retired _ rest =>
      cases rest
      rw [copy_native_retire member] at retired
      exact .leaf fetched decoded retired

theorem Replay.extend {base stop : Address} {s t u : Machine} {full pre : List Access}
    (run : Replay base stop s full t) (initial : Replay base stop s pre u)
    (finished : t.regs.get? .PC = some stop) :
    ∃ tail, Replay base stop u tail t ∧ pre.length + tail.length = full.length := by
  induction run generalizing pre u with
  | done =>
    cases initial with
    | done => exact ⟨[],.done _,rfl⟩
    | next running _ _ => exact (running finished).elim
  | next running step rest ih =>
    cases initial with
    | done => exact ⟨_,.next running step rest,by simp⟩
    | next _ other tail =>
      have eq := step.retired.deterministic other.retired
      cases eq
      obtain ⟨restTrace,remaining,length⟩ := ih tail finished
      exact ⟨restTrace,remaining,by simp only [List.length_cons]; omega⟩

theorem Replay.same_completion {base stop : Address} {s t u : Machine} {first second : List Access}
    (left : Replay base stop s first t) (right : Replay base stop s second u)
    (leftStop : t.regs.get? .PC = some stop) (rightStop : u.regs.get? .PC = some stop) :
    t = u ∧ first.length = second.length := by
  obtain ⟨tail,remainder,size⟩ := left.extend right leftStop
  cases remainder with
  | done => exact ⟨rfl,by simpa using size.symm⟩
  | next running _ _ => exact (running rightStop).elim

end Discv5.NodeAdd.RISCV64
