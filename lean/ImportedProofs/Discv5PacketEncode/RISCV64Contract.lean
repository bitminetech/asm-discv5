import ImportedProofs.Discv5PacketEncode.RISCV64SuccessRun
import ImportedProofs.Discv5PacketEncode.Result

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

structure Entry (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (s : Machine) : Prop where
  w : Workspace l f i text
  arch : f.isa = .riscv64
  ptr : f.sp = stackPointer s
  entry : SaveEntry linked p s base (link s)
  region : ∀ t, Frame p s t → RouteReady linked p t base (link s)
  data : GuardInputs p s l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)
  input : Arguments (ramView p s) l i
  host : (l.statusChoice i).status = 0 → BodyHost linked p base (link s) l f i text (checkedState linked p base l s i)
  cipher : (l.statusChoice i).status = 0 → CipherHost linked p base l f text (checkedState linked p base l s i)
  restore : (l.statusChoice i).status = 0 → ∀ t, CipherState p text (checkedState linked p base l s i) t →
      ∀ u, Routing t u → RestorePlatform linked p s u base
  unique : UniqueBacking p l f text
  rejection : ∀ u, Routing (initialArgs p base l s i) u → RestorePlatform linked p s u base

inductive History where
  | failed (ops : LocalTrace)
  | written (tr : SuccessTrace)

def Execution (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat)
    (s : Machine) (history : History) (out : Machine) : Prop :=
  match history with
  | .failed ops => (l.statusChoice i).status ≠ 0 ∧
      ops = rejectionOps linked base s (checkedState linked p base l s i) (l.statusChoice i) ∧
      BodyReplay linked base (link s) s (checkTrace linked p base l s i ++ ops) out
  | .written tr => ∃ a, prepare i = .ok a ∧
      l.statusChoice i = .write (clear i a).size (resultBytes i a).size ∧
      SuccessRun linked p base l f i a text peer tick s tr out

def Restored (s out : Machine) : Prop :=
  out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ k < 13, savedGpr out k = savedGpr s k) ∧
    fixedRegs out = fixedRegs s

def Outcome (p : Placement) (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (text : Address → Prop)
    (s out : Machine) : Prop :=
  ∃ status, out.regs.get? .x10 = some status ∧
    Result l f i text (ramView p s) (ramView p out) status

end Discv5.PacketEncode.RISCV64
