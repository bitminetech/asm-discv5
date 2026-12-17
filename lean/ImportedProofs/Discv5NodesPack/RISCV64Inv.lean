import ImportedProofs.Discv5NodesPack.RISCV64Exit

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

structure Carried (s : Machine) : Prop where
  x8 : ∃ v, s.regs.get? .x8 = some v
  x24 : ∃ v, s.regs.get? .x24 = some v
  x25 : ∃ v, s.regs.get? .x25 = some v
  x27 : ∃ v, s.regs.get? .x27 = some v

structure Storage (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine)
    (r : Request) (i : Input) (s : Machine) : Prop where
  inputs : InputAt l r i (ramView p s)
  text : ∀ q, code q → (ramView p s).read8 q = (ramView p initial).read8 q
  saved : SameBytes (ramView p (pushState p initial base 13)) (ramView p s) (outer l)

structure Registers (l : Layout) (initial : Machine) (flag : Word) (r : Request)
    (index packets : Address) (s : Machine) : Prop where
  work : s.regs.get? .x26 = some (l.scratch.base)
  idx : s.regs.get? .x20 = some (index)
  limit : s.regs.get? .x9 = some (r.hi)
  mode : s.regs.get? .x18 = some (flag)
  total : s.regs.get? .x19 = some (r.total)
  packets : s.regs.get? .x21 = some (packets)
  fixed : fixedRegs s = fixedRegs initial
  sp : s.regs.get? .x2 = some (level l)
  carried : Carried s

structure Here (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine) (flag : Word)
    (r : Request) (i : Input) (index packets : Address) (j : SiteIndex) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base j)
  regs : Registers l initial flag r index packets s
  mem : Storage p base l code initial r i s

structure Group (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine) (flag : Word)
    (r : Request) (i : Input) (k n : Nat) (j : SiteIndex) (s : Machine) : Prop where
  here : Here p base l code initial flag r i (ix r k) (num n) j s
  start : s.regs.get? .x22 = some (r.lo)
  used : s.regs.get? .x23 = some (bytes r k)

structure Result (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine)
    (n : Nat) (v : Machine) : Prop where
  abi : Returned initial v
  packets : v.regs.get? .x10 = some (num n)
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  data : ∃ r i, InputAt l r i (ramView p v)

def Inv (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine) (flag : Word) : Phase → Machine → Prop
  | .entry, s => s = initial
  | .head n r i, s => Here p base l code initial flag r i r.lo (num n) 20 s
  | .scan n r i k, s => Group p base l code initial flag r i k n 22 s
  | .count n r i, s => Group p base l code initial flag r i (width r) n 37 s
  | .send n r i, s => Group p base l code initial flag r i (width r) (n+1) 39 s
  | .repeat n r i, s => Here p base l code initial flag r i (ix r (width r)) (num (n+1)) 45 s
  | .leave n r i, s => Here p base l code initial flag r i (ix r (width r)) (num n) 46 s
  | .done n, s => Result p base l code initial n s

end Discv5.NodesPack.RISCV64
