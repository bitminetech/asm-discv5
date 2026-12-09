import Models.Discv5CandidateInsertRISCV64Boundary
import Requirements.Discv5CandidateFindRISCV64
import Requirements.Discv5CopyRISCV64
import Requirements.Discv5CloserRISCV64

noncomputable section

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link granulesAt)

structure Access where
  pc : Address
  fetches : List (Address × Nat)
  read : Option (Address × Nat)
  write : Option (Address × Nat)

def baseRegister (s : Machine) : regidx → Address
  | .Regidx 2 => (s.regs.get? .x2).getD 0
  | .Regidx 9 => (s.regs.get? .x9).getD 0
  | .Regidx 21 => (s.regs.get? .x21).getD 0
  | .Regidx 26 => (s.regs.get? .x26).getD 0
  | _ => 0

def observe (s : Machine) (pc : Address) (site : Site) : Access :=
  ⟨pc, granulesAt pc site.encoding,
    match site.scalar with
    | .LOAD (offset, src, _, _, width) => some (baseRegister s src + offset.signExtend 64, width.toNat)
    | _ => none,
    match site.scalar with
    | .STORE (offset, _, dest, width) => some (baseRegister s dest + offset.signExtend 64, width.toNat)
    | _ => none⟩

def byteRead (a : Address) : Address × Nat := (a, 1)

def equalAccess (e : Discv5.Model.ByteEqual.RISCV64.Observation) : Access :=
  ⟨e.pc, e.fetches, e.data.map byteRead, none⟩

def findAccess : Discv5.CandidateFind.RISCV64.Event → Access
  | .caller e => ⟨e.pc, e.granules, e.read, e.write⟩
  | .child e => equalAccess e

def closerAccess (e : Discv5.Model.Closer.RISCV64.Observation) : Access :=
  ⟨e.pc, e.fetches, e.data.map byteRead, none⟩

def copyAccess (e : Discv5.Copy.RISCV64.Access) : Access :=
  ⟨e.pc, e.granules, e.read.map byteRead, e.write.map byteRead⟩

/-- Each nested execution still consists of fetched and retired instructions
in the callee model. These cases have no reference results or frame facts. -/
inductive ChildRun (base : Address) : Callee → Machine → List Access → Machine → Prop where
  | equal {s t : Machine} {trace : List Discv5.Model.ByteEqual.RISCV64.Observation}
      (run : Discv5.Requirements.ByteEqual.RISCV64.Completed s t trace) :
    ChildRun base .equal s (trace.map equalAccess) t
  | find {s t : Machine} {trace : List Discv5.CandidateFind.RISCV64.Event}
      (run : Discv5.CandidateFind.RISCV64.Completed (childPC base .find) s t trace) :
    ChildRun base .find s (trace.map findAccess) t
  | closer {s t : Machine} {trace : List Discv5.Model.Closer.RISCV64.Observation}
      (run : Discv5.Requirements.Closer.RISCV64.Completed s t trace) :
    ChildRun base .closer s (trace.map closerAccess) t
  | copy {s t : Machine} {trace : List Discv5.Copy.RISCV64.Access}
      (run : Discv5.Copy.RISCV64.Call (childPC base .copy) s t trace) :
    ChildRun base .copy s (trace.map copyAccess) t

def resumePC (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 (offset + 4)

inductive Replay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Replay base stop s [] s
  | next {s t u : Machine} {tail : List Access} (i : SiteIndex)
      (pc : s.regs.get? .PC = some (sitePC base i))
      (inside : sitePC base i ≠ stop)
      (fetched : (fetch ()).run s = .ok (siteAt i).encoding.fetchResult s)
      (decoded : (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s)
      (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
    Replay base stop s (observe s (sitePC base i) (siteAt i) :: tail) u
  | child {s t u : Machine} {trace tail : List Access} (callee : Callee) (offset : Nat)
      (linked : (offset, callee) ∈ calls)
      (calleeEntry : s.regs.get? .PC = some (childPC base callee))
      (inside : childPC base callee ≠ stop)
      (callerLink : s.regs.get? .x1 = some (resumePC base offset))
      (executed : ChildRun base callee s trace t)
      (returned : t.regs.get? .PC = some (resumePC base offset))
      (rest : Replay base stop t tail u) :
    Replay base stop s (trace ++ tail) u

end Discv5.CandidateInsert.RISCV64
