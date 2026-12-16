import ImportedProofs.Discv5PacketEncode.RISCV64MaskStage
import ImportedProofs.Discv5PacketEncode.RISCV64SealStage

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

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)


open Crypto.RISCV64.SailPort (readGpr)

def fixedRegs (s : Machine) := (s.regs.get? .x3,s.regs.get? .x4)

theorem Frame.fixed {t : Machine} (h : Frame p s t) : fixedRegs t = fixedRegs s :=
  Prod.ext (h.stable.1.registers .x3 (by decide)) (h.stable.1.registers .x4 (by decide))

theorem Routing.fixed {t : Machine} (h : Routing s t) : fixedRegs t = fixedRegs s :=
  Prod.ext (h.keeps .x3 (by decide)) (h.keeps .x4 (by decide))

private theorem gp (m : Machine) : readGpr m 3#5 = m.regs.get? .x3 := by
  change Option.map id (m.regs.get? .x3) = _
  simp

private theorem tp (m : Machine) : readGpr m 4#5 = m.regs.get? .x4 := by
  change Option.map id (m.regs.get? .x4) = _
  simp

theorem Ambient.fixed {t : Machine} (h : Ambient p s t) : fixedRegs t = fixedRegs s :=
  Prod.ext h.gp h.tp

variable {peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick : Nat} {out : Machine}

theorem MaskExecution.fixed {events}
    (run : MaskExecution linked p base stop l f i a text peer tick s events out) :
    fixedRegs out = fixedRegs s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ret⟩ := run
  have one := ret.gp
  have two := ret.tp
  simp [gp,tp,dispatchTo,ctrArgs,ctr3,ctr2,ctr1,advanceData,read_put_other] at one two
  exact Prod.ext one two

theorem SealExecution.fixed {events}
    (run : SealExecution linked p base stop l f i a text peer tick s events out) :
    fixedRegs out = fixedRegs s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ret⟩ := run
  have one := ret.gp
  have two := ret.tp
  simp [gp,tp,dispatchTo,gcmArgs,gcm4,gcm3,gcm2,gcm1,advanceData,read_put_other] at one two
  exact Prod.ext one two

end Discv5.PacketEncode.RISCV64
