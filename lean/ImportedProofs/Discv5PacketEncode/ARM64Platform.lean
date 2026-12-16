import ImportedProofs.Discv5PacketEncode.ARM64MaskStage
import ImportedProofs.Discv5PacketEncode.ARM64SealStage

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

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


def fixedRegs (s : State) :=
  (s.vregs,s.fpsr,s.tpidrEl0,s.readReg64 (.gpr 18))

theorem platform_of_kept {t : State}
    (machine : Discv5.NodeFind.ARM64.keptMachine t = Discv5.NodeFind.ARM64.keptMachine s)
    (reserved : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)) :
    fixedRegs t = fixedRegs s := by
  unfold fixedRegs
  have vectors := congrArg State.vregs machine
  have fpsr := congrArg State.fpsr machine
  have tp := congrArg State.tpidrEl0 machine
  exact Prod.ext vectors (Prod.ext fpsr (Prod.ext tp reserved))

theorem Ambient.fixed {t : State} (h : Ambient s t) : fixedRegs t = fixedRegs s :=
  platform_of_kept h.platform h.reserved

variable {peer : Peer (packetScope l f text)} {tick : Nat} {out : State}

theorem MaskExecution.fixed {events}
    (run : MaskExecution base p calls l f i a text peer tick s events out) :
    fixedRegs out = fixedRegs s := by
  obtain ⟨_,_,_,_,_,_,_,_,ret⟩ := run
  exact Prod.ext ret.reserved.vectors (Prod.ext ret.reserved.fpsr
    (Prod.ext ret.reserved.threadPointer (ret.reserved.regs 18 (by decide))))

theorem SealExecution.fixed {events}
    (run : SealExecution base p calls l f i a text peer tick s events out) :
    fixedRegs out = fixedRegs s := by
  obtain ⟨_,_,_,_,_,_,_,_,ret⟩ := run
  exact Prod.ext ret.reserved.vectors (Prod.ext ret.reserved.fpsr
    (Prod.ext ret.reserved.threadPointer (ret.reserved.regs 18 (by decide))))

end Discv5.PacketEncode.ARM64
