import Proofs.Discv5IPFitsRISCV64Replay
import Requirements.Discv5IPLANRISCV64
import Requirements.Discv5PrefixEqualRISCV64

namespace Discv5.IPFits.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Access)

inductive Event where
  | caller : Access → Event
  | lan : Discv5.IPLAN.RISCV64.Observation → Event
  | prefix : Discv5.Model.PrefixEqual.RISCV64.Observation → Event

/-- Caller instructions and actual checked leaf replays share one execution trace. -/
inductive Replay (base stop : Address) : Machine → List Event → Machine → Prop where
  | done (s : Machine) : Replay base stop s [] s
  | next {s t u : Machine} {tail : List Event} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
    Replay base stop s (.caller (observed s (base + BitVec.ofNat 64 site.offset) site) :: tail) u
  | lan {s t u : Machine} {trace : List Discv5.IPLAN.RISCV64.Observation} {tail : List Event}
      (pc : s.regs.get? .PC = some (lanTarget base)) (inside : lanTarget base ≠ stop)
      (call : Discv5.IPLAN.RISCV64.Completed s t trace)
      (resume : ∃ site ∈ sites, t.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (rest : Replay base stop t tail u) : Replay base stop s (trace.map Event.lan ++ tail) u
  | prefixCall {s t u : Machine} {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation} {tail : List Event}
      (pc : s.regs.get? .PC = some (prefixTarget base)) (inside : prefixTarget base ≠ stop)
      (call : Discv5.Requirements.PrefixEqual.RISCV64.Completed s t trace)
      (resume : ∃ site ∈ sites, t.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (rest : Replay base stop t tail u) : Replay base stop s (trace.map Event.prefix ++ tail) u

theorem BodyReplay.toReplay {base stop : Address} {s t : Machine} {trace : List Access}
    (run : BodyReplay base stop s trace t) : Replay base stop s (trace.map Event.caller) t := by
  induction run with
  | done => exact .done _
  | next site member pc inside fetched decoded retired rest ih =>
    exact .next site member pc inside fetched decoded retired ih

theorem Replay.append {base stop : Address} {s t u : Machine} {a b : List Event}
    (first : Replay base stop s a t) (second : Replay base stop t b u) : Replay base stop s (a ++ b) u := by
  induction first with
  | done => exact second
  | next site member pc inside fetched decoded retired rest ih =>
    exact .next site member pc inside fetched decoded retired (ih second)
  | lan pc inside call resume rest ih =>
    simpa only [List.append_assoc] using Replay.lan pc inside call resume (ih second)
  | prefixCall pc inside call resume rest ih =>
    simpa only [List.append_assoc] using Replay.prefixCall pc inside call resume (ih second)

end Discv5.IPFits.RISCV64
