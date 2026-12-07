import Models.Discv5CandidateFindRISCV64Boundary

noncomputable section

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .STORE (imm, _, .Regidx 2, _) | .LOAD (imm, .Regidx 2, _, _, _) =>
    stackPointer s + imm.signExtend 64
  | .LOAD (imm, .Regidx 9, _, _, _) => (s.regs.get? .x9).getD 0 + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  observe pc site (effectiveAddress s site)

inductive Event where
  | caller : Access → Event
  | child : Discv5.Model.ByteEqual.RISCV64.Observation → Event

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

  | compare {s t u : Machine} {trace : List Discv5.Model.ByteEqual.RISCV64.Observation} {tail : List Event}
      (pc : s.regs.get? .PC = some (target base)) (inside : target base ≠ stop)
      (call : Discv5.Requirements.ByteEqual.RISCV64.Completed s t trace)
      (resumed : t.regs.get? .PC = some (resume base))
      (rest : Replay base stop t tail u) :
    Replay base stop s (trace.map Event.child ++ tail) u

end Discv5.CandidateFind.RISCV64
