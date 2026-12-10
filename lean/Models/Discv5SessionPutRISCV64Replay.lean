import Models.Discv5SessionFindRISCV64Boundary
import Models.Discv5SessionPutRISCV64
import Models.Discv5CopyRISCV64Replay

noncomputable section

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement)

private def dataRegister (s : Machine) : BitVec 5 → Address
  | 2 => (s.regs.get? .x2).getD 0
  | 19 => (s.regs.get? .x19).getD 0
  | 20 => (s.regs.get? .x20).getD 0
  | 21 => (s.regs.get? .x21).getD 0
  | 23 => (s.regs.get? .x23).getD 0
  | 26 => (s.regs.get? .x26).getD 0
  | _ => 0

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .STORE (imm, _, .Regidx register, _) | .LOAD (imm, .Regidx register, _, _, _) =>
    dataRegister s register + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  observe pc site (effectiveAddress s site)

def copyAccess (e : Discv5.Copy.RISCV64.Access) : Access :=
  ⟨e.pc, e.granules, e.read.map (·, 1), e.write.map (·, 1)⟩

/-- Each transition records exactly one instruction, including instructions in the
lookup, its comparison calls, and both copy calls. -/
inductive NativeStep (base : Address) : Machine → Access → Machine → Prop where
  | parent {s t : Machine} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t) :
      NativeStep base s (observed s (base + BitVec.ofNat 64 site.offset) site) t
  | find {s t : Machine} {e : Access}
      (actual : Discv5.SessionFind.RISCV64.Replay (findTarget base) (findResume base) s [e] t) :
      NativeStep base s e t
  | copy {s t : Machine} {e : Discv5.Copy.RISCV64.Access}
      (actual : Discv5.Copy.RISCV64.Retires (copyTarget base) s [e] t) :
      NativeStep base s (copyAccess e) t

inductive Replay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Replay base stop s [] s
  | next {s t u : Machine} {e : Access} {tail : List Access}
      (running : s.regs.get? .PC ≠ some stop) (step : NativeStep base s e t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (e :: tail) u

def Completed (base : Address) (s t : Machine) (trace : List Access) : Prop :=
  Replay base (link s) s trace t ∧ t.regs.get? .PC = some (link s)

def copyPlacement (place : Placement) : Discv5.Copy.RISCV64.Placement :=
  ⟨place.physical, place.executable, place.writable, place.readable, place.ordinary⟩

end Discv5.SessionPut.RISCV64
