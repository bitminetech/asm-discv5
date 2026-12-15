import ImportedProofs.Discv5ENRDecode.RISCV64.ScanHost

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000



open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}


variable {value key : Record} {site n : Nat} {t : CPU}

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}

variable {placement : CopyLayout} {slot i j : Nat} {mask : Addr} {a : Action}

def actionScript (linked : LinkedImage) (s : CPU) (input : ByteList) (value : Record) :
    Action → List Segment
  | .ignore | .reject => []
  | .identity => [.parent (plan492 linked)]
  | .ipv4 => [.parent (plan512 linked +++ jalPlan linked 520),
    .move (payloadStart s input value) (fieldPtr s 80) 4, .parent (plan524 linked s)]
  | .ipv6 => [.parent (plan634 linked +++ jalPlan linked 642),
    .move (payloadStart s input value) (fieldPtr s 96) 16, .parent (plan646 linked s)]
  | .port slot _ => if slot = 88 then
      [.parent (plan594 linked +++ jalPlan linked 598),
       .load (payloadStart s input value) value.length, .parent (plan602 linked s)]
    else [.parent (plan726 linked +++ jalPlan linked 730),
      .load (payloadStart s input value) value.length, .parent (plan734 linked s)]
  | .secp => [.parent (plan796 linked +++ jalPlan linked 806),
    .move (payloadStart s input value) (fieldPtr s 32) 33, .parent (plan810 linked)]

def Action.valid (input : ByteList) (value : Record) : Action → Prop
  | .ignore | .reject | .identity => True
  | .ipv4 => value.kind = .bytes ∧ value.length = 4
  | .ipv6 => value.kind = .bytes ∧ value.length = 16
  | .port slot mask => value.kind = .bytes ∧ canonicalPort input.bytes value ∧
    ((slot = 88 ∧ mask = 2) ∨ (slot = 112 ∧ mask = 8))
  | .secp => value.kind = .bytes ∧ value.length = 33

theorem action_valid (input : ByteList) (key value : Record) :
    Action.valid input value (action input key value) := by
  unfold action byteAction
  split_ifs <;> simp_all only [Action.valid, and_self, true_or, or_true]

theorem action_bound (s : CPU) (linked : LinkedImage) (input : ByteList) (value : Record)
    (ok : Action.valid input value a) : ticks (actionScript linked s input value a) ≤ 238 := by
  cases a with
  | port slot mask =>
    have small := ok.2.1.1
    simp only [actionScript]
    split <;> change 3 + (7 * value.length + 4 + (5 + 0)) ≤ 238 <;> omega
  | _ =>
    simp only [actionScript, ticks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Segment.steps, Plan.join, jalPlan, plan492, plan512, plan524, plan634, plan646, plan796, plan810]
    decide

def portNumber (input : ByteList) (value : Record) :=
  Discv5.LoadBE.reference (rowBytes input.bytes value)

def actionMemory (s : CPU) (input : ByteList) (value : Record) (m : Memory) : Action → Memory
  | .ignore | .reject | .identity => m
  | .ipv4 => setFlag s (moved m (payloadStart s input value) (fieldPtr s 80) 4) 1
  | .ipv6 => setFlag s (moved m (payloadStart s input value) (fieldPtr s 96) 16) 4
  | .port slot mask => setPort s m slot mask (BitVec.ofNat 64 (portNumber input value))
  | .secp => moved m (payloadStart s input value) (fieldPtr s 32) 33

def actionMask (x : Addr) : Action → Addr
  | .identity => x ||| 1
  | .secp => x ||| 2
  | _ => x

def afterAction (linked : LinkedImage) (a : Action) :=
  if a = .reject then linkedAddress linked + 1004#64 else linkedAddress linked + 814#64

structure Applied (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record)
    (u v : CPU) (value : Record) (a : Action) : Prop where
  reading : Reading linked s input rows v
  reads : Readable v.mem (outputBuffer s)
  outside : WritesOutput s u v
  indices : Indices u v
  pc : v.pc = afterAction linked a
  fields : v.reg 26#5 = actionMask (u.reg 26#5) a
  mem : v.mem = actionMemory s input value u.mem a

end Discv5.ENRDecode.RISCV64
