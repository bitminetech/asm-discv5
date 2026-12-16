import ImportedProofs.Discv5PacketEncode.ARM64CallKey
import ImportedProofs.Discv5PacketEncode.ARM64BodyHost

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


inductive Supply where
  | plain | iv | masked | sealedBody
  deriving DecidableEq

def Supply.site : Supply → Site
  | .plain => 92
  | .iv => 117
  | .masked => 124
  | .sealedBody => 142

def Supply.count : Supply → Nat
  | .plain => 20
  | .iv => 7
  | .masked => 3
  | .sealedBody => 5

def supplyKey (base : Address) (p : Children) (l : Layout)
    (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata) (j : Supply) : ChildKey :=
  let part (k : Segment) := copyKey base p f (segmentTransfer k)
    (k.dst l f i a) (k.src l f) (k.count i a)
  match j with
  | .plain => part .plain
  | .iv => copyKey base p f (fieldTransfer .wireIV)
      (Field.wireIV.dst l) (Field.wireIV.src l) Field.wireIV.count
  | .masked => part .masked
  | .sealedBody => part .sealedBody

noncomputable def supplyOps (base : Address) (p : Children) (i : Input) (a : Authdata) (s : State) :
    Supply → LocalTrace
  | .plain =>
    let t := aadListState s
    let u := plainListState t
    let v := maskListState u
    let q := toMaskArgs v
    (aadListTrace s ++
       plainListTrace t ++
       maskListTrace u) ++
      ((toMaskTrace v) ++ [(q,.bl ((segmentTransfer Segment.plain).disp base p))])
  | .iv =>
    let u := wireListState s
    let q := setupField u Field.wireIV
    (wireListTrace s) ++
      (fieldSetupTrace u Field.wireIV ++ [(q,.bl ((fieldTransfer Field.wireIV).disp base p))])
  | .masked =>
    let q := fromMaskArgs s
    (fromMaskTrace s) ++ [(q,.bl ((segmentTransfer Segment.masked).disp base p))]
  | .sealedBody =>
    let q := sealedArgs s (Segment.sealedBody.count i a)
    (sealedTrace s) ++ [(q,.bl ((segmentTransfer Segment.sealedBody).disp base p))]

structure SupplyBlock (base : Address) (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (j : Supply) (s : State) (e : BlockTrace) (t : State) : Prop where
  pc : Cursor base calls j.site s
  regs : BodyRegisters s l i a
  stack : s.sp = f.workingSP
  replay : BlockReplay base p calls s e t
  ops : e.localOps = supplyOps base p i a s j
  key : e.childKey = supplyKey base p l f i a j

theorem SupplyBlock.steps {j e} {t : State}
    (run : SupplyBlock base p calls l f i a j s e t) :
    e.steps = j.count + (supplyKey base p l f i a j).steps := by
  rw [run.replay.steps,run.ops,run.key]
  cases j <;> rfl

end Discv5.PacketEncode.ARM64
