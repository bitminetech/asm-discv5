import ImportedProofs.Discv5PacketEncode.RISCV64CallAmbient
import ImportedProofs.Discv5PacketEncode.Walk
import ImportedProofs.Discv5PacketEncode.RISCV64ClearField
import ImportedProofs.Discv5PacketEncode.RISCV64SeqRun

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}


variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (Site)

def headerSite : HeaderPoint → SiteIndex
  | .iv => 48
  | .protocol => 52
  | .version => 56
  | .nonce => 60
  | .width => 64
  | .identity => 69
  | .sender => 71
  | .afterSender => 74
  | .authWidths => 76
  | .signature => 80
  | .ephemeral => 84
  | .record => 87
  | .skip => 92
  | .idNonce => 93
  | .sequence => 96
  | .publish => 99

/-- Only a live pointer is constrained. Once the branch reaches the
    descriptor stores, the output cursor is no longer an operand. -/
def headerPointer (l : Layout) (s : Machine) : HeaderPoint → Prop
  | .iv => True
  | .protocol => s.regs.get? .x10 = some (l.head + 568#64)
  | .version => s.regs.get? .x10 = some (l.head + 574#64)
  | .nonce => s.regs.get? .x10 = some (l.head + 574#64)
  | .width => s.regs.get? .x10 = some (l.head + 589#64)
  | .identity => s.regs.get? .x10 = some (l.head + 591#64)
  | .sender => s.regs.get? .x10 = some (l.head + 591#64)
  | .afterSender => s.regs.get? .x10 = some (l.head + 623#64)
  | .authWidths => s.regs.get? .x10 = some (l.head + 623#64)
  | .signature => s.regs.get? .x10 = some (l.head + 623#64)
  | .ephemeral => s.regs.get? .x10 = some (l.head + 689#64)
  | .record => s.regs.get? .x10 = some (l.head + 722#64)
  | .skip => True
  | .idNonce => s.regs.get? .x10 = some (l.head + 591#64)
  | .sequence => s.regs.get? .x10 = some (l.head + 607#64)
  | .publish => True

structure HeaderAt (linked : LinkedImage) (p : Placement) (base : Address) (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (j : HeaderPoint) (xs : List UInt8) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC linked base (headerSite j)) ∧
    ImageMapped (view p s) base (image linked)
  regs : BodyRegisters s l i a
  sp : s.regs.get? .x2 = some f.workingSP
  ptr : headerPointer l s j
  bytes : ClearPrefix (ramView p s) l i xs

abbrev LocalTrace := List (Machine × Site)

inductive BlockTrace where
  | straight (ops : LocalTrace)
  | copy (ops : LocalTrace) (child : Machine) (trace : List Copy.RISCV64.Access)
  | sequence (ops : LocalTrace) (child : Machine) (trace : List StoreBE.RISCV64.Access)

inductive BlockReplay (linked : LinkedImage) (p : Placement) (base stop : Address) :
    Machine → BlockTrace → Machine → Prop where
  | straight {s ops t} (path : BodyReplay linked base stop s ops t) :
      BlockReplay linked p base stop s (.straight ops) t
  | copy {s ops u trace t} (path : BodyReplay linked base stop s ops u)
      (effect : CopyEffect (copyPlacement p) (copyPC base) u t trace) :
      BlockReplay linked p base stop s (.copy ops u trace) t
  | sequence {s ops u trace t} (path : BodyReplay linked base stop s ops u)
      (effect : SequenceEffect (seqPlacement p) (sequencePC base) u t trace) :
      BlockReplay linked p base stop s (.sequence ops u trace) t

structure HeaderBlock (linked : LinkedImage) (p : Placement) (base stop : Address) (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (j : HeaderPoint) (s : Machine) (event : BlockTrace) (t : Machine) : Prop where
  start : ∃ xs, HeaderAt linked p base l f i a j xs s
  replay : BlockReplay linked p base stop s event t
  kept : Preserved s t
  ambient : Ambient p s t
  frame : BodyFrame l f text (ramView p s) (ramView p t)
  stack : t.regs.get? .x2 = s.regs.get? .x2

variable {j next : HeaderPoint} {xs ys : List UInt8} {event : BlockTrace} {t : Machine}

theorem HeaderAt.advance (start : HeaderAt linked p base l f i a j xs s)
    (replay : BlockReplay linked p base stop s event t)
    (pc : t.regs.get? .PC = some (sitePC linked base (headerSite next)) ∧
    ImageMapped (view p t) base (image linked))
    (stack : t.regs.get? .x2 = s.regs.get? .x2) (kept : Preserved s t)
    (ambient : Ambient p s t)
    (frame : BodyFrame l f text (ramView p s) (ramView p t))
    (ptr : headerPointer l t next) (bytes : ClearPrefix (ramView p t) l i ys) :
    HeaderBlock linked p base stop l f i a text j s event t ∧
    HeaderAt linked p base l f i a next ys t :=
  ⟨⟨⟨xs,start⟩,replay,kept,ambient,frame,stack⟩,
    pc,start.regs.transport kept,stack.trans start.sp,
    ptr,bytes⟩

end Discv5.PacketEncode.RISCV64
