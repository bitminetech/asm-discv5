import ImportedProofs.Discv5PacketEncode.RISCV64CallKey
import ImportedProofs.Discv5PacketEncode.RISCV64BodyHost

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


inductive Supply where
  | plain | iv | masked | sealedBody
  deriving DecidableEq

def Supply.site : Supply → SiteIndex
  | .plain => 99
  | .iv => 126
  | .masked => 133
  | .sealedBody => 151

def Supply.count : Supply → Nat
  | .plain => 22
  | .iv => 7
  | .masked => 3
  | .sealedBody => 5

def supplyKey (linked : LinkedImage) (base : Address) (l : Layout)
    (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata) (j : Supply) : ChildKey :=
  let part (k : Segment) := copyKey linked base f (segmentTransfer k)
    (k.dst l f i a) (k.src l f) (k.count i a)
  match j with
  | .plain => part .plain
  | .iv => copyKey linked base f (fieldTransfer .wireIV)
      (Field.wireIV.dst l) (Field.wireIV.src l) Field.wireIV.count
  | .masked => part .masked
  | .sealedBody => part .sealedBody

noncomputable def supplyOps (linked : LinkedImage) (p : Placement) (base : Address) (l : Layout)
    (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata) (s : Machine) :
    Supply → LocalTrace
  | .plain =>
    let t := aadListState linked p s base l.head (BitVec.ofNat 64 (clear i a).size)
    let u := plainListState linked p t base f.workingSP (BitVec.ofNat 64 (clear i a).size)
    let v := maskListState linked p u base f.workingSP
    let q := toMaskArgs v base f.workingSP l.head (BitVec.ofNat 64 (clear i a).size - 16#64)
    (aadListTrace linked p s base l.head (BitVec.ofNat 64 (clear i a).size) ++
       plainListTrace linked p t base f.workingSP (BitVec.ofNat 64 (clear i a).size) ++
       maskListTrace linked p u base f.workingSP) ++
      ((toMaskTrace linked v base f.workingSP l.head) ++ [(q,siteAt linked (segmentTransfer Segment.plain).site)])
  | .iv =>
    let u := wireListState linked p s base l.packet.base (BitVec.ofNat 64 (resultBytes i a).size)
    let q := setupField l base u Field.wireIV
    (wireListTrace linked p s base l.packet.base) ++
      (fieldSetupTrace linked l base u Field.wireIV ++ [(q,siteAt linked (fieldTransfer Field.wireIV).site)])
  | .masked =>
    let q := fromMaskArgs s base f.workingSP (BitVec.ofNat 64 (clear i a).size)
    (fromMaskTrace linked s base f.workingSP) ++ [(q,siteAt linked (segmentTransfer Segment.masked).site)]
  | .sealedBody =>
    let q := sealedArgs s base (Segment.sealedBody.dst l f i a) f.workingSP (Segment.sealedBody.count i a)
    (sealedTrace linked s base (Segment.sealedBody.dst l f i a) f.workingSP) ++ [(q,siteAt linked (segmentTransfer Segment.sealedBody).site)]

structure SupplyBlock (linked : LinkedImage) (p : Placement) (base stop : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (j : Supply) (s : Machine) (e : BlockTrace) (t : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC linked base j.site)
  regs : BodyRegisters s l i a
  stack : s.regs.get? .x2 = some f.workingSP
  replay : BlockReplay linked p base stop s e t
  ops : e.localOps = supplyOps linked p base l f i a s j
  key : e.childKey = supplyKey linked base l f i a j

theorem SupplyBlock.steps {j e} {t : Machine}
    (run : SupplyBlock linked p base stop l f i a j s e t) :
    e.steps = j.count + (supplyKey linked base l f i a j).steps := by
  rw [run.replay.steps,run.ops,run.key]
  cases j <;> rfl

end Discv5.PacketEncode.RISCV64
