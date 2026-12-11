import Models.Discv5NodeAddRISCV64Boundary
import Models.Discv5NodeFindRISCV64Boundary
import Models.Discv5IPLANRISCV64Replay
import Models.Discv5PrefixEqualRISCV64Replay
import Proofs.Discv5IPFitsRISCV64Replay

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Access observe)

def dataRegister (s : Machine) : regidx → Address
  | .Regidx 2 => stackPointer s
  | .Regidx 6 => (s.regs.get? .x6).getD 0
  | .Regidx 9 => (s.regs.get? .x9).getD 0
  | .Regidx 18 => (s.regs.get? .x18).getD 0
  | .Regidx 19 => (s.regs.get? .x19).getD 0
  | .Regidx 26 => (s.regs.get? .x26).getD 0
  | _ => 0

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .LOAD (imm, address, _, _, _) | .STORE (imm, _, address, _) =>
    dataRegister s address + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  observe pc site (effectiveAddress s site)

theorem observed_same_registers {s t : Machine} (same : s.regs = t.regs)
    (pc : Address) (site : Site) : observed s pc site = observed t pc site := by
  have reg (r : regidx) : dataRegister s r = dataRegister t r := by
    unfold dataRegister
    split <;> simp only [stackPointer, same]
  unfold observed effectiveAddress
  split <;> simp only [reg]

def endpointAccess (e : Discv5.ENREndpoint.RISCV64.Observation) : Access :=
  ⟨e.pc, e.fetches, e.read, e.write⟩

def findAccess (e : Discv5.NodeFind.RISCV64.Access) : Access :=
  ⟨e.pc, e.granules, e.read, e.write⟩

def countAccess (e : Discv5.Model.NodeCount.RISCV64.Observation) : Access :=
  ⟨e.pc, e.fetches, e.data, none⟩

def zeroAccess (e : Discv5.Zero.RISCV64.Access) : Access :=
  ⟨e.pc, e.granules, none, e.write.map (·, 1)⟩

def copyAccess (e : Discv5.Copy.RISCV64.Access) : Access :=
  ⟨e.pc, e.granules, e.read.map (·, 1), e.write.map (·, 1)⟩

def distanceAccess (e : Discv5.LogDistance.RISCV64.Access) : Access :=
  ⟨e.pc, e.granules, e.data.map (·, 1), none⟩

def lanAccess (e : Discv5.IPLAN.RISCV64.Observation) : Access :=
  ⟨e.pc, e.fetches, e.read, none⟩

def prefixAccess (e : Discv5.Model.PrefixEqual.RISCV64.Observation) : Access :=
  ⟨e.pc, e.fetches, e.data.map (·, 1), none⟩

def resumePC (base : Address) (callOffset : Nat) : Address :=
  base + BitVec.ofNat 64 (callOffset + 4)

/-- Each transition retires one fetched Sail instruction. Nested calls have
their own transitions so a prefix can stop within any linked callee. -/
inductive NativeStep (base : Address) : Machine → Access → Machine → Prop where
  | caller {s t : Machine} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t) :
      NativeStep base s (observed s (base + BitVec.ofNat 64 site.offset) site) t
  | endpoint {s t : Machine} {e : Discv5.ENREndpoint.RISCV64.Observation}
      (actual : Discv5.ENREndpoint.RISCV64.Replay (childPC base .endpoint) (resumePC base 38) s [e] t) :
      NativeStep base s (endpointAccess e) t
  | sameId {s t : Machine} {e : Discv5.Model.ByteEqual.RISCV64.Observation}
      (actual : Discv5.Model.ByteEqual.RISCV64.Replay (childPC base .equal) s [e] t) :
      NativeStep base s (findAccess (Discv5.NodeFind.RISCV64.childAccess e)) t
  | find {s t : Machine} {e : Discv5.NodeFind.RISCV64.Access}
      (actual : Discv5.NodeFind.RISCV64.Replay (childPC base .find) (resumePC base 76) s [e] t)
      (caller : (childCode base .find).Contains e.pc) :
      NativeStep base s (findAccess e) t
  | fits {s t : Machine} {e : Access} {offset : Nat} (call : childAtOffset offset = some .fits)
      (actual : Discv5.IPFits.RISCV64.BodyReplay (childPC base .fits) (resumePC base offset) s [e] t) :
      NativeStep base s e t
  | lan {s t : Machine} {e : Discv5.IPLAN.RISCV64.Observation} {stop : Address}
      (actual : Discv5.IPLAN.RISCV64.Replay (lanCode base).base stop s [e] t) :
      NativeStep base s (lanAccess e) t
  | prefix {s t : Machine} {e : Discv5.Model.PrefixEqual.RISCV64.Observation}
      (actual : Discv5.Model.PrefixEqual.RISCV64.Replay (prefixCode base).base s [e] t) :
      NativeStep base s (prefixAccess e) t
  | bucket {s t : Machine} {e : Access}
      (actual : Discv5.Bucket.RISCV64.BodyReplay (childPC base .bucket) (resumePC base 128) s [e] t) :
      NativeStep base s e t
  | distance {s t : Machine} {e : Discv5.LogDistance.RISCV64.Access}
      (actual : Discv5.LogDistance.RISCV64.Retires (logCode base).base s [e] t) :
      NativeStep base s (distanceAccess e) t
  | count {s t : Machine} {e : Discv5.Model.NodeCount.RISCV64.Observation}
      (actual : Discv5.Model.NodeCount.RISCV64.Replay (childPC base .count) s [e] t) :
      NativeStep base s (countAccess e) t
  | zero {s t : Machine} {e : Discv5.Zero.RISCV64.Access}
      (actual : Discv5.Zero.RISCV64.Retires (childPC base .zero) (resumePC base 204) s [e] t) :
      NativeStep base s (zeroAccess e) t
  | copy {s t : Machine} {e : Discv5.Copy.RISCV64.Access}
      (actual : Discv5.Copy.RISCV64.Retires (childPC base .copy) s [e] t) :
      NativeStep base s (copyAccess e) t

inductive Replay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Replay base stop s [] s
  | next {s t u : Machine} {e : Access} {tail : List Access}
      (running : s.regs.get? .PC ≠ some stop) (step : NativeStep base s e t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (e :: tail) u

def Completed (base : Address) (s t : Machine) (trace : List Access) : Prop :=
  Replay base (continuation s) s trace t ∧ t.regs.get? .PC = some (continuation s)

theorem Replay.append {base stop : Address} {s t u : Machine} {head tail : List Access}
    (first : Replay base stop s head t) (second : Replay base stop t tail u) :
    Replay base stop s (head ++ tail) u := by
  induction first with
  | done => exact second
  | next running step _ ih => exact .next running step (ih second)

end Discv5.NodeAdd.RISCV64
