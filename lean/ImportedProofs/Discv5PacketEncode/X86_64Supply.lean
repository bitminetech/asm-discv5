import ImportedProofs.Discv5PacketEncode.X86_64CallKey
import ImportedProofs.Discv5PacketEncode.X86_64BodyHost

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


inductive Supply where
  | plain | iv | masked | sealedBody
  deriving DecidableEq

def Supply.site : Supply → Site
  | .plain => 94
  | .iv => 115
  | .masked => 122
  | .sealedBody => 140

def Supply.count : Supply → Nat
  | .plain => 16
  | .iv => 7
  | .masked => 5
  | .sealedBody => 4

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

noncomputable def supplyOps (base : Address) (p : Children) (s : Cpu) :
    Supply → LocalTrace
  | .plain =>
    let t := aadListState base s
    let u := plainListState base t
    let v := maskListState base u
    let q := toMaskArgs v
    (aadListTrace base s ++
       plainListTrace base t ++
       maskListTrace base u) ++
      ((toMaskTrace v) ++ [(q,⟨.call (.rel ((segmentTransfer Segment.plain).disp base p)),5⟩)])
  | .iv =>
    let u := wireListState base s
    let q := setupField u Field.wireIV
    (wireListTrace base s) ++
      (fieldSetupTrace u Field.wireIV ++ [(q,⟨.call (.rel ((fieldTransfer Field.wireIV).disp base p)),5⟩)])
  | .masked =>
    let q := fromMaskState s
    (fromMaskTrace s) ++ [(q,⟨.call (.rel ((segmentTransfer Segment.masked).disp base p)),5⟩)]
  | .sealedBody =>
    let q := sealedState s
    (sealedTrace s) ++ [(q,⟨.call (.rel ((segmentTransfer Segment.sealedBody).disp base p)),5⟩)]

structure SupplyBlock (base : Address) (p : Children) (calls : CallWords) (g : Grants)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (j : Supply) (s : Cpu) (e : BlockTrace) (t : Cpu) : Prop where
  pc : Cursor base calls j.site s
  regs : BodyRegisters s l i
  stack : s.regs.rsp = f.workingSP
  replay : BlockReplay base p g s e t
  ops : e.localOps = supplyOps base p s j
  key : e.childKey = supplyKey base p l f i a j

theorem SupplyBlock.steps {j e} {t : Cpu}
    (run : SupplyBlock base p calls g l f i a j s e t) :
    e.steps = j.count + (supplyKey base p l f i a j).steps := by
  rw [run.replay.steps,run.ops,run.key]
  cases j <;> rfl

end Discv5.PacketEncode.X86_64
