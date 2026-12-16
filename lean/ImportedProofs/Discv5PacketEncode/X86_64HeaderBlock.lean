import ImportedProofs.Discv5PacketEncode.X86_64CallAmbient
import ImportedProofs.Discv5PacketEncode.Walk
import ImportedProofs.Discv5PacketEncode.X86_64ClearField
import ImportedProofs.Discv5PacketEncode.X86_64SeqRun
import ImportedProofs.Discv5PacketEncode.X86_64Tail

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


def headerSite : HeaderPoint → Site
  | .iv => 41
  | .protocol => 45
  | .version => 49
  | .nonce => 52
  | .width => 56
  | .identity => 64
  | .sender => 66
  | .afterSender => 69
  | .authWidths => 71
  | .signature => 73
  | .ephemeral => 77
  | .record => 81
  | .skip => 86
  | .idNonce => 87
  | .sequence => 90
  | .publish => 94

/-- Only a live pointer is constrained. Once the branch reaches the
    descriptor stores, the output cursor is no longer an operand. -/
def headerPointer (l : Layout) (s : Cpu) : HeaderPoint → Prop
  | .iv => True
  | .protocol => s.regs.rax = l.head + 568#64
  | .version => s.regs.rax = l.head + 574#64
  | .nonce => s.regs.rax = l.head + 574#64
  | .width => s.regs.rax = l.head + 589#64
  | .identity => s.regs.rdi = l.head + 591#64
  | .sender => s.regs.rdi = l.head + 591#64
  | .afterSender => s.regs.rax = l.head + 623#64
  | .authWidths => s.regs.rax = l.head + 623#64
  | .signature => s.regs.rax = l.head + 623#64
  | .ephemeral => s.regs.rax = l.head + 689#64
  | .record => s.regs.rax = l.head + 722#64
  | .skip => True
  | .idNonce => s.regs.rdi = l.head + 591#64
  | .sequence => s.regs.rax = l.head + 607#64
  | .publish => True

structure HeaderAt (base : Address) (calls : CallWords) (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (j : HeaderPoint) (xs : List UInt8) (s : Cpu) : Prop where
  pc : Cursor base calls (headerSite j) s
  regs : BodyRegisters s l i
  sp : s.regs.rsp = f.workingSP
  lengths : Lengths s i a
  ptr : headerPointer l s j
  bytes : ClearPrefix (byteView s.mem) l i xs

abbrev LocalTrace := List (Cpu × Instr)

inductive BlockTrace where
  | straight (ops : LocalTrace)
  | copy (ops : LocalTrace) (child : Cpu) (trace : List Copy.X86_64.Observation)
  | sequence (ops : LocalTrace) (child : Cpu) (trace : List StoreBE.X86_64.Observation)

inductive BlockReplay (base : Address) (p : Children) (g : Grants) :
    Cpu → BlockTrace → Cpu → Prop where
  | straight {s ops t} (path : Path base s ops t) :
      BlockReplay base p g s (.straight ops) t
  | copy {s ops u trace t} (path : Path base s ops u)
      (effect : CopyEffect g u t trace) :
      BlockReplay base p g s (.copy ops u trace) t
  | sequence {s ops u trace t} (path : Path base s ops u)
      (effect : SequenceEffect p.storeBE u t trace) :
      BlockReplay base p g s (.sequence ops u trace) t

structure HeaderBlock (base : Address) (p : Children) (calls : CallWords) (g : Grants) (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (j : HeaderPoint) (s : Cpu) (event : BlockTrace) (t : Cpu) : Prop where
  start : ∃ xs, HeaderAt base calls l f i a j xs s
  replay : BlockReplay base p g s event t
  kept : Preserved s t
  ambient : Ambient s t
  frame : BodyFrame l f text (byteView s.mem) (byteView t.mem)
  stack : t.regs.rsp = s.regs.rsp

variable {j next : HeaderPoint} {xs ys : List UInt8} {event : BlockTrace} {t : Cpu}

theorem HeaderAt.advance (start : HeaderAt base calls l f i a j xs s)
    (arch : f.isa = .x86_64)
    (replay : BlockReplay base p g s event t)
    (pc : Cursor base calls (headerSite next) t)
    (stack : t.regs.rsp = s.regs.rsp) (kept : Preserved s t)
    (ambient : Ambient s t)
    (frame : BodyFrame l f text (byteView s.mem) (byteView t.mem))
    (ptr : headerPointer l t next) (bytes : ClearPrefix (byteView t.mem) l i ys) :
    HeaderBlock base p calls g l f i a text j s event t ∧
    HeaderAt base calls l f i a next ys t :=
  ⟨⟨⟨xs,start⟩,replay,kept,ambient,frame,stack⟩,
    pc,start.regs.transport kept,stack.trans start.sp,
    start.lengths.transport frame arch start.sp (stack.trans start.sp),
    ptr,bytes⟩

end Discv5.PacketEncode.X86_64
