import ImportedProofs.Discv5PacketEncode.HeaderCopy
import ImportedProofs.Discv5PacketEncode.ARM64ClearExtras
import ImportedProofs.Discv5PacketEncode.ARM64ClearWidth
import Proofs.Discv5PacketEncodeARM64Fork
import Proofs.Discv5PacketEncodeARM64Jump
import ImportedProofs.Discv5PacketEncode.ARM64CallAmbient
import ImportedProofs.Discv5PacketEncode.Walk
import ImportedProofs.Discv5PacketEncode.ARM64ClearField
import ImportedProofs.Discv5PacketEncode.ARM64SeqRun

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}


variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


def headerSite : HeaderPoint → Site
  | .iv => 43
  | .protocol => 48
  | .version => 51
  | .nonce => 56
  | .width => 59
  | .identity => 63
  | .sender => 65
  | .afterSender => 68
  | .authWidths => 70
  | .signature => 74
  | .ephemeral => 77
  | .record => 80
  | .skip => 85
  | .idNonce => 86
  | .sequence => 89
  | .publish => 92

/-- Only a live pointer is constrained. Once the branch reaches the
    descriptor stores, the output cursor is no longer an operand. -/
def headerPointer (l : Layout) (s : State) : HeaderPoint → Prop
  | .iv => True
  | .protocol => s.readReg64 .x0 = l.head + 568#64
  | .version => s.readReg64 .x0 = l.head + 574#64
  | .nonce => s.readReg64 .x0 = l.head + 577#64
  | .width => s.readReg64 .x0 = l.head + 589#64
  | .identity => s.readReg64 .x0 = l.head + 591#64
  | .sender => s.readReg64 .x0 = l.head + 591#64
  | .afterSender => s.readReg64 .x0 = l.head + 623#64
  | .authWidths => s.readReg64 .x0 = l.head + 623#64
  | .signature => s.readReg64 .x0 = l.head + 625#64
  | .ephemeral => s.readReg64 .x0 = l.head + 689#64
  | .record => s.readReg64 .x0 = l.head + 722#64
  | .skip => True
  | .idNonce => s.readReg64 .x0 = l.head + 591#64
  | .sequence => s.readReg64 .x0 = l.head + 607#64
  | .publish => True

structure HeaderAt (base : Address) (calls : CallWords) (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (j : HeaderPoint) (xs : List UInt8) (s : State) : Prop where
  pc : Cursor base calls (headerSite j) s
  regs : BodyRegisters s l i a
  sp : s.sp = f.workingSP
  ptr : headerPointer l s j
  bytes : ClearPrefix s.mem l i xs

abbrev LocalTrace := List (State × Instr)

inductive BlockTrace where
  | straight (ops : LocalTrace)
  | copy (ops : LocalTrace) (child : State) (trace : List Copy.ARM64.Observation)
  | sequence (ops : LocalTrace) (child : State) (trace : List StoreBE.ARM64.Observation)

inductive BlockReplay (base : Address) (p : Children) (calls : CallWords) :
    State → BlockTrace → State → Prop where
  | straight {s ops t} (path : Path base calls s ops t) :
      BlockReplay base p calls s (.straight ops) t
  | copy {s ops u trace t} (path : Path base calls s ops u)
      (effect : CopyEffect u t trace) :
      BlockReplay base p calls s (.copy ops u trace) t
  | sequence {s ops u trace t} (path : Path base calls s ops u)
      (effect : SequenceEffect p.storeBE u t trace) :
      BlockReplay base p calls s (.sequence ops u trace) t

/-- Each header event retains the exact local instructions, call-site
    register setup and child entry state used to obtain its replay. -/
inductive HeaderPlan (base : Address) (p : Children) (l : Layout) (i : Input) (s : State) :
    HeaderPoint → BlockTrace → Prop where
  | field {k j next} (edge : HeaderCopy k j next) (trace : List Copy.ARM64.Observation) :
        HeaderPlan base p l i s j (
        let q := setupField s k
        let u := copyStart base p (fieldTransfer k) q
        (.copy (fieldSetupTrace s k ++ [(q,.bl ((fieldTransfer k).disp base p))]) u trace))
  | protocol (trace : List Copy.ARM64.Observation) :
        HeaderPlan base p l i s .protocol (
        let q := protocolArgs s base
        let u := copyStart base p Transfer.copyProtocol q
        (.copy (protocolTrace s base ++ [(q,.bl (Transfer.copyProtocol.disp base p))]) u trace))
  | record (trace : List Copy.ARM64.Observation) :
        HeaderPlan base p l i s .record (
        let q := recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
        let u := copyStart base p Transfer.copyRecord q
        (.copy (recordTrace s l.head (BitVec.ofNat 64 l.recordOffset) ++ [(q,.bl (Transfer.copyRecord.disp base p))]) u trace))
  | sequence (trace : List StoreBE.ARM64.Observation) :
        HeaderPlan base p l i s .sequence (
        let q := sequenceArgs s i.sequence.toBitVec
        let u := sequenceStart base p q
        (.sequence ([(s,.ldr .W64 .X64 false .x1 (.Offset (.gpr 19) 88)),
            (sequenceRead s i.sequence.toBitVec,.moveWide .W64 .MOVZ .x2 8 0)] ++ [(q,.bl (Transfer.storeSequence.disp base p))]) u trace))
  | version : HeaderPlan base p l i s .version (.straight (versionTrace s))
  | authWidths : HeaderPlan base p l i s .authWidths (.straight (authWidthsTrace s))
  | identity : HeaderPlan base p l i s .identity (.straight (compareTrace s 24 1 .EQ 88))
  | afterSender : HeaderPlan base p l i s .afterSender (.straight (compareTrace s 24 2 .NE 92))
  | skip : HeaderPlan base p l i s .skip (.straight [(s,.b 28)])
  | width :
        HeaderPlan base p l i s .width
          (.straight (widthTrace s ++ sizeBytesTrace (widthReady s)))

structure HeaderBlock (base : Address) (p : Children) (calls : CallWords) (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (j : HeaderPoint) (s : State) (event : BlockTrace) (t : State) : Prop where
  start : ∃ xs, HeaderAt base calls l f i a j xs s
  replay : BlockReplay base p calls s event t
  plan : HeaderPlan base p l i s j event
  kept : Preserved s t
  ambient : Ambient s t
  frame : BodyFrame l f text s.mem t.mem
  stack : t.sp = s.sp

variable {j next : HeaderPoint} {xs ys : List UInt8} {event : BlockTrace} {t : State}

theorem HeaderAt.advance (start : HeaderAt base calls l f i a j xs s)
    (replay : BlockReplay base p calls s event t)
    (pc : Cursor base calls (headerSite next) t)
    (stack : t.sp = s.sp) (kept : Preserved s t)
    (ambient : Ambient s t)
    (frame : BodyFrame l f text s.mem t.mem)
    (ptr : headerPointer l t next) (bytes : ClearPrefix t.mem l i ys)
    (plan : HeaderPlan base p l i s j event) :
    HeaderBlock base p calls l f i a text j s event t ∧
    HeaderAt base calls l f i a next ys t :=
  ⟨⟨⟨xs,start⟩,replay,plan,kept,ambient,frame,stack⟩,
    pc,start.regs.transport kept,stack.trans start.sp,
    ptr,bytes⟩

end Discv5.PacketEncode.ARM64
