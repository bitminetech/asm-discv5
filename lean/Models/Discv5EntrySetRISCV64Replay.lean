import Models.Discv5EntrySetRISCV64Boundary
import Models.Discv5CopyRISCV64Replay

noncomputable section
namespace Discv5.EntrySet.RISCV64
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
  | .Regidx 6 => (s.regs.get? .x6).getD 0
  | .Regidx 9 => (s.regs.get? .x9).getD 0
  | .Regidx 24 => (s.regs.get? .x24).getD 0
  | .Regidx 30 => (s.regs.get? .x30).getD 0
  | .Regidx 31 => (s.regs.get? .x31).getD 0
  | _ => 0

def observe (s : Machine) (pc : Address) (site : Site) : Access :=
  ⟨pc,granulesAt pc site.encoding,
    match site.scalar with
    | .LOAD (offset,src,_,_,width) => some (baseRegister s src + offset.signExtend 64,width.toNat)
    | _ => none,
    match site.scalar with
    | .STORE (offset,_,dest,width) => some (baseRegister s dest + offset.signExtend 64,width.toNat)
    | _ => none⟩

def copyAccess (e : Discv5.Copy.RISCV64.Access) : Access :=
  ⟨e.pc,e.granules,e.read.map (fun a => (a,1)),e.write.map (fun a => (a,1))⟩

def callOffsets : List Nat := [158,202,214]
def resumePC (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 (offset+4)

/-- The caller and callee cases each retain native fetch, decode and retirement. -/
inductive Replay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Replay base stop s [] s
  | next {s t u : Machine} {tail : List Access} (i : SiteIndex)
      (pc : s.regs.get? .PC = some (sitePC base i)) (inside : sitePC base i ≠ stop)
      (fetched : (fetch ()).run s = .ok (siteAt i).encoding.fetchResult s)
      (decoded : (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s)
      (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
    Replay base stop s (observe s (sitePC base i) (siteAt i) :: tail) u
  | copy {s t u : Machine} {trace : List Discv5.Copy.RISCV64.Access} {tail : List Access} (offset : Nat)
      (linked : offset ∈ callOffsets) (calleeEntry : s.regs.get? .PC = some (copyPC base))
      (inside : copyPC base ≠ stop) (callerLink : s.regs.get? .x1 = some (resumePC base offset))
      (executed : Discv5.Copy.RISCV64.Call (copyPC base) s t trace)
      (returned : t.regs.get? .PC = some (resumePC base offset))
      (rest : Replay base stop t tail u) :
    Replay base stop s (trace.map copyAccess ++ tail) u

def Completed (base : Address) (s t : Machine) (trace : List Access) : Prop :=
  Replay base (link s) s trace t ∧ t.regs.get? .PC = some (link s)

end Discv5.EntrySet.RISCV64
