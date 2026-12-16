import ImportedProofs.Discv5PacketEncode.X86_64MaskStage
import ImportedProofs.Discv5PacketEncode.X86_64SealStage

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

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


def fixedRegs (s : Cpu) := Crypto.X86_64.platformState s

theorem platform_of_kept {t : Cpu}
    (machine : Discv5.NodeAdd.X86_64.platformState t = Discv5.NodeAdd.X86_64.platformState s) :
    fixedRegs t = fixedRegs s := by
  simp only [Discv5.NodeAdd.X86_64.platformState,Prod.mk.injEq] at machine
  obtain ⟨fs,gs,df,_,xmm,mmx,csr⟩ := machine
  simp only [fixedRegs,Crypto.X86_64.platformState,fs,gs,df,xmm,mmx,csr]

theorem Ambient.fixed {t : Cpu} (h : Ambient s t) : fixedRegs t = fixedRegs s :=
  platform_of_kept h

variable {peer : Peer (packetScope l f text)} {tick : Nat} {out : Cpu}

theorem MaskExecution.fixed {events}
    (run : MaskExecution base p auth l f i a text peer tick s events out) :
    fixedRegs out = fixedRegs s := by
  obtain ⟨_,_,_,_,_,_,_,ret⟩ := run
  exact ret.reserved

theorem SealExecution.fixed {events}
    (run : SealExecution base p auth l f i a text peer tick s events out) :
    fixedRegs out = fixedRegs s := by
  obtain ⟨_,_,_,_,_,_,_,ret⟩ := run
  exact ret.reserved

end Discv5.PacketEncode.X86_64
