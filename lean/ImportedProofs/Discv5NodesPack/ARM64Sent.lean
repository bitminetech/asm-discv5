import ImportedProofs.Discv5NodesPack.ARM64PackHost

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

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

def emitCall (base : Address) (s : State) :=
  sendCall base s

structure Sent (l : Layout) (code : Address → Prop) (initial : State) (flag : Word)
    (r : Request) (i : Input) (n : Nat) (s u : State) : Prop where
  args : AtChild l u
  target : u.pc = childPC initial.pc .send
  back : continuation u = sitePC initial.pc 36
  work : u.readReg64 .x0 = l.scratch.base
  lo : u.readReg64 (.gpr 1) = (packet r).lo
  hi : u.readReg64 (.gpr 2) = (packet r).hi
  total : u.readReg64 (.gpr 3) = (packet r).total
  size : u.readReg64 (.gpr 4) = (packet r).size
  regs : Registers l initial flag r (ix r (width r)) (num (n+1)) u
  mem : Storage l code initial r i u
  same : Unchanged l s.mem u.mem

theorem Group.emit (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) (n+1) 30 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) :
    Replay initial.pc (continuation initial) s (emitTrace initial) (emitCall initial.pc s) ∧
    Sent l code initial flag r i n s (emitCall initial.pc s) := by
  have h := w.here.regs
  have path := send_call o.entry (w.here.cursor o g)
  exact ⟨path,⟨o.arch,h.sp,h.live⟩,rfl,rfl,h.work,w.start,h.idx,h.total,w.used.trans (bytes_final r),
    ⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    h.sp,
    h.live⟩,w.here.mem.copy rfl,fun _ _ => rfl⟩

end Discv5.NodesPack.ARM64
