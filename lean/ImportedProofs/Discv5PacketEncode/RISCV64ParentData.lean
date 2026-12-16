import ImportedProofs.Discv5PacketEncode.RISCV64CheckGuard
import ImportedProofs.Discv5PacketEncode.RISCV64PublicationData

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


def History.operands (initial : LocalTrace) : History → List Touch
  | .failed ops => localData initial ++ localData ops
  | .written tr => localData initial ++
      (headerOperands tr.clear ++ localData tr.plain.localOps ++
        PublicationTrace.operands tr.wire) ++ localData tr.exit

def bodyOperands (l : Layout) (f : Discv5.PacketEncode.Frame) (flag : UInt64) :=
  (headerOrder flag).flatMap (headerData l) ++
    supplyData l f .plain ++ publicationData l f flag

def parentOperands (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) :=
  checkOperands l f i ++
    (if (l.statusChoice i).status = 0 then bodyOperands l f i.flag else []) ++
    returnOperands f

variable {peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick : Nat} {tr : History} {out : Machine}

theorem Execution.operands (entry : Entry linked p base l f i text s)
    (run : Execution linked p base l f i text peer tick s tr out) :
    tr.operands (checkTrace linked p base l s i) = parentOperands l f i := by
  cases tr with
  | failed ops =>
    obtain ⟨bad,shape,_⟩ := run
    rw [History.operands,check_data entry,shape,rejection_data entry,
      parentOperands,if_neg bad,List.append_nil]
  | written tr =>
    obtain ⟨_,_,ok,_,_,_,_,header,plain,wire,exit⟩ := run
    have zero : (l.statusChoice i).status = 0 := by rw [ok]; rfl
    rw [History.operands,check_data entry,header_operands header,plain.data,
      wire.operands,exit.data entry,parentOperands,if_pos zero,bodyOperands]

theorem Execution.parent_safe (entry : Entry linked p base l f i text s)
    (run : Execution linked p base l f i text peer tick s tr out) :
    Touch.Covered l f text (tr.operands (checkTrace linked p base l s i)) := by
  rw [run.operands entry,parentOperands]
  refine .append (.append (check_safe entry.w entry.arch) ?_) (return_safe entry.w entry.arch)
  split
  · rename_i ok
    have bound := entry.w.valid.check
    cases choice : l.statusChoice i <;> rw [choice] at bound ok
    · exact False.elim ((by decide : (6 : Address) ≠ 0) ok)
    · exact False.elim ((by decide : (1 : Address) ≠ 0) ok)
    · obtain ⟨auth,accepted,_⟩ := bound
      have sizes := buffer_sizes entry.w.valid accepted
      unfold bodyOperands
      refine .append (.append ?_ (supply_safe entry.w entry.arch sizes .plain))
        (publication_safe entry.w entry.arch sizes)
      intro e mem
      obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp mem
      exact header_safe entry.w j e hit
  · exact .nil

theorem Execution.parent_paired {u v : Machine} {i' : Input}
    {peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick' : Nat} {tr' : History}
    (entry : Entry linked p base l f i text s) (entry' : Entry linked p base l f i' text u)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution linked p base l f i text peer tick s tr out)
    (right : Execution linked p base l f i' text peer' tick' u tr' v) :
    tr.operands (checkTrace linked p base l s i) = tr'.operands (checkTrace linked p base l u i') := by
  rw [left.operands entry,right.operands entry',parentOperands,parentOperands,
    checkOperands,checkOperands,Layout.statusChoice,Layout.statusChoice,flag,message]

end Discv5.PacketEncode.RISCV64
