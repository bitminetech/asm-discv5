import Models.Discv5IPFitsRISCV64Boundary
import Proofs.Discv5IPFitsRISCV64
import Proofs.Discv5BucketRISCV64Execute

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Access observe)

def datum (s : Machine) : regidx → Address
  | .Regidx 2 => (s.regs.get? .x2).getD 0
  | .Regidx 9 => (s.regs.get? .x9).getD 0
  | .Regidx 17 => (s.regs.get? .x17).getD 0
  | .Regidx 20 => (s.regs.get? .x20).getD 0
  | .Regidx 26 => (s.regs.get? .x26).getD 0
  | _ => 0

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .STORE (imm, _, reg, _) | .LOAD (imm, reg, _, _, _) => datum s reg + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  observe pc site (effectiveAddress s site)

inductive BodyReplay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : BodyReplay base stop s [] s
  | next {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : BodyReplay base stop t tail u) :
    BodyReplay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u

theorem BodyReplay.append {base stop : Address} {s t u : Machine} {head tail : List Access}
    (a : BodyReplay base stop s head t) (b : BodyReplay base stop t tail u) :
    BodyReplay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next site member pc inside fetched decoded retired _ ih =>
    exact .next site member pc inside fetched decoded retired (ih b)

end Discv5.IPFits.RISCV64
