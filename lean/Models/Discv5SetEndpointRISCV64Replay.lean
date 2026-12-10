import Models.Discv5SetEndpointRISCV64Boundary

noncomputable section
namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link granulesAt)
open Discv5.Bucket.RISCV64 (Placement)

structure Access where
  pc : Address
  fetches : List (Address × Nat)
  read : Option (Address × Nat)
  write : Option (Address × Nat)

def baseRegister (s : Machine) : regidx → Address
  | .Regidx 2 => (s.regs.get? .x2).getD 0
  | .Regidx 18 => (s.regs.get? .x18).getD 0
  | _ => 0

def observe (s : Machine) (pc : Address) (site : Site) : Access :=
  ⟨pc,granulesAt pc site.encoding,
    match site.scalar with
    | .LOAD (offset,src,_,_,width) => some (baseRegister s src + offset.signExtend 64,width.toNat)
    | _ => none,
    match site.scalar with
    | .STORE (offset,_,dst,width) => some (baseRegister s dst + offset.signExtend 64,width.toNat)
    | _ => none⟩

inductive Event where
  | caller (access : Access)
  | entrySet (access : Discv5.EntrySet.RISCV64.Access)
  | storeBE (access : Discv5.StoreBE.RISCV64.Access)

def entryCallOffsets : List Nat := [62,106,164]
def resumePC (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 (offset+4)
def storePlacement (p : Placement) : Discv5.StoreBE.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.writable,p.ordinary⟩

/-- A replay carries the actual fetched Sail instruction at each caller site
and genuine completed executions of both linked children. -/
inductive Replay (p : Placement) (base stop : Address) : Machine → List Event → Machine → Prop where
  | done (s : Machine) : Replay p base stop s [] s
  | next {s t u : Machine} {tail : List Event} (i : SiteIndex)
      (pc : s.regs.get? .PC = some (sitePC base i)) (inside : sitePC base i ≠ stop)
      (fetched : (fetch ()).run s = .ok (siteAt i).encoding.fetchResult s)
      (decoded : (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s)
      (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t)
      (rest : Replay p base stop t tail u) :
      Replay p base stop s (.caller (observe s (sitePC base i) (siteAt i)) :: tail) u
  | entrySet {s t u : Machine} {trace : List Discv5.EntrySet.RISCV64.Access} {tail : List Event}
      (offset : Nat) (call : offset ∈ entryCallOffsets)
      (pc : s.regs.get? .PC = some (entrySetPC base)) (inside : entrySetPC base ≠ stop)
      (returnLink : s.regs.get? .x1 = some (resumePC base offset))
      (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
      (executed : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) s t trace)
      (returned : t.regs.get? .PC = some (resumePC base offset))
      (rest : Replay p base stop t tail u) :
      Replay p base stop s (trace.map Event.entrySet ++ tail) u
  | storeBE {s t u : Machine} {trace : List Discv5.StoreBE.RISCV64.Access} {tail : List Event}
      (pc : s.regs.get? .PC = some (storeBEPC base)) (inside : storeBEPC base ≠ stop)
      (returnLink : s.regs.get? .x1 = some (resumePC base 150))
      (ready : Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) s)
      (executed : Discv5.StoreBE.RISCV64.Call (storeBEPC base) s t trace)
      (returned : t.regs.get? .PC = some (resumePC base 150))
      (rest : Replay p base stop t tail u) :
      Replay p base stop s (trace.map Event.storeBE ++ tail) u

def Completed (p : Placement) (base : Address) (s t : Machine) (trace : List Event) : Prop :=
  Replay p base (link s) s trace t ∧ t.regs.get? .PC = some (link s)

end Discv5.SetEndpoint.RISCV64
