import ImportedProofs.Discv5NodesPack.ARM64Exit

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

structure Storage (l : Layout) (code : Address → Prop) (initial : State)
    (r : Request) (i : Input) (s : State) : Prop where
  inputs : InputAt l r i s.mem
  text : ∀ q, code q → s.mem.read8 q = initial.mem.read8 q
  saved : SameBytes (pushed initial 6).mem s.mem (outer l)

structure Registers (l : Layout) (initial : State) (flag : Word) (r : Request)
    (index packets : Address) (s : State) : Prop where
  work : s.readReg64 (.gpr 28) = l.scratch.base
  idx : s.readReg64 (.gpr 22) = index
  limit : s.readReg64 (.gpr 19) = r.hi
  mode : s.readReg64 (.gpr 20) = flag
  total : s.readReg64 (.gpr 21) = r.total
  packets : s.readReg64 (.gpr 23) = packets
  fixed : fixedRegs s = fixedRegs initial
  sp : s.sp = level l
  live : s.status = .Running

structure Here (l : Layout) (code : Address → Prop) (initial : State) (flag : Word)
    (r : Request) (i : Input) (index packets : Address) (j : Site) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc j
  regs : Registers l initial flag r index packets s
  mem : Storage l code initial r i s

structure Group (l : Layout) (code : Address → Prop) (initial : State) (flag : Word)
    (r : Request) (i : Input) (k n : Nat) (j : Site) (s : State) : Prop where
  here : Here l code initial flag r i (ix r k) (num n) j s
  start : s.readReg64 (.gpr 24) = r.lo
  used : s.readReg64 (.gpr 25) = bytes r k

structure Result (l : Layout) (code : Address → Prop) (initial : State)
    (n : Nat) (v : State) : Prop where
  abi : Returned initial v
  packets : v.readReg64 (.gpr 0) = num n
  text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q
  data : ∃ r i, InputAt l r i v.mem

def Inv (l : Layout) (code : Address → Prop) (initial : State) (flag : Word) : Phase → State → Prop
  | .entry, s => s = initial
  | .head n r i, s => Here l code initial flag r i r.lo (num n) 13 s
  | .scan n r i k, s => Group l code initial flag r i k n 15 s
  | .count n r i, s => Group l code initial flag r i (width r) n 28 s
  | .send n r i, s => Group l code initial flag r i (width r) (n+1) 30 s
  | .repeat n r i, s => Here l code initial flag r i (ix r (width r)) (num (n+1)) 36 s
  | .leave n r i, s => Here l code initial flag r i (ix r (width r)) (num n) 38 s
  | .done n, s => Result l code initial n s

end Discv5.NodesPack.ARM64
