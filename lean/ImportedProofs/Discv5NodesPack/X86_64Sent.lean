import ImportedProofs.Discv5NodesPack.X86_64PackHost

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

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

def emitCall (base : Address) (s : Cpu) :=
  sendCall base (sendSetup base s)

structure Sent (l : Layout) (code : Address → Prop) (initial : Cpu) (flag : Word)
    (r : Request) (i : Input) (n : Nat) (s u : Cpu) : Prop where
  args : AtChild l u
  target : u.rip = childPC initial.rip .send
  back : continuation u = sitePC initial.rip 35
  work : u.regs.rdi = l.scratch.base
  lo : u.regs.rsi = (packet r).lo
  hi : u.regs.rdx = (packet r).hi
  total : u.regs.rcx = (packet r).total
  size : u.regs.r8 = (packet r).size
  regs : Registers l initial flag r (ix r (width r)) (num (n+1)) (resident initial u)
  mem : Storage l code initial r i u
  same : Unchanged l (byteView s.mem) (byteView u.mem)

theorem Group.emit (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) (n+1) 29 s) :
    Replay initial.rip (continuation initial) s (emitTrace initial) (emitCall initial.rip s) ∧
    Sent l code initial flag r i n s (emitCall initial.rip s) := by
  have h := w.here.regs
  obtain ⟨setup,c⟩ := sendSetup_run o.entry (w.here.cursor o)
  have path := send_call o.entry c (o.child .send)
  have top : (sendSetup initial.rip s).regs.rsp = (stack initial).base := h.sp
  rw [top] at path
  rw [h.sp] at setup
  let u := emitCall initial.rip s
  have stacked := (congrArg (fun z => z-8#64) h.sp).trans o.sp
  obtain ⟨memory,stable,_⟩ := w.here.mem.push (t := u) o (s.regs.rsp-8) (sitePC initial.rip 35) stacked rfl
  exact ⟨setup.append path,⟨o.arch,stacked,h.live,h.df⟩,rfl,Bucket.X86_64.read_write_word _ _ _,
    h.work,w.start,h.idx,h.total,w.used.trans (bytes_final r),
    ⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    rfl,
    h.live,
    h.df⟩,memory,stable⟩

end Discv5.NodesPack.X86_64
