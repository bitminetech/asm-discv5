import ImportedProofs.Discv5NodesPack.X86_64Exit

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

structure Storage (l : Layout) (code : Address → Prop) (initial : Cpu)
    (r : Request) (i : Input) (s : Cpu) : Prop where
  inputs : InputAt l r i (byteView s.mem)
  text : ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q
  saved : SameBytes (byteView (frameState initial).mem) (byteView s.mem) (spillsArea l)

structure Registers (l : Layout) (initial : Cpu) (flag : Word) (r : Request)
    (index packets : Address) (s : Cpu) : Prop where
  work : s.regs.r15 = l.scratch.base
  idx : s.regs.r13 = index
  limit : s.regs.rbx = r.hi
  mode : s.regs.rbp = flag
  total : s.regs.r12 = r.total
  packets : s.regs.r14 = packets
  fixed : fixedRegs s = fixedRegs initial
  sp : s.regs.rsp = (stack initial).base
  live : s.ms = none
  df : s.flags.df = false

structure Here (l : Layout) (code : Address → Prop) (initial : Cpu) (flag : Word)
    (r : Request) (i : Input) (index packets : Address) (j : Site) (s : Cpu) : Prop where
  pc : s.rip = sitePC initial.rip j
  regs : Registers l initial flag r index packets s
  mem : Storage l code initial r i s

structure Group (l : Layout) (code : Address → Prop) (initial : Cpu) (flag : Word)
    (r : Request) (i : Input) (k n : Nat) (j : Site) (s : Cpu) : Prop where
  here : Here l code initial flag r i (ix r k) (num n) j s
  start : s.mem.readSize .q (s.regs.rsp+0) = r.lo
  used : s.mem.readSize .q (s.regs.rsp+8) = bytes r k

structure Result (l : Layout) (code : Address → Prop) (initial : Cpu)
    (n : Nat) (v : Cpu) : Prop where
  abi : Returned initial v
  packets : v.regs.rax = num n
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  data : ∃ r i, InputAt l r i (byteView v.mem)

def Inv (l : Layout) (code : Address → Prop) (initial : Cpu) (flag : Word) : Phase → Cpu → Prop
  | .entry, s => s = initial
  | .head n r i, s => Here l code initial flag r i r.lo (num n) 13 s
  | .scan n r i k, s => Group l code initial flag r i k n 15 s
  | .count n r i, s => Group l code initial flag r i (width r) n 26 s
  | .send n r i, s => Group l code initial flag r i (width r) (n+1) 29 s
  | .repeat n r i, s => Here l code initial flag r i (ix r (width r)) (num (n+1)) 35 s
  | .leave n r i, s => Here l code initial flag r i (ix r (width r)) (num n) 37 s
  | .done n, s => Result l code initial n s

end Discv5.NodesPack.X86_64
