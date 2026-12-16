import ImportedProofs.Discv5PacketEncode.X86_64CheckGuard
import ImportedProofs.Discv5PacketEncode.X86_64PublicationData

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


def History.operands (f : Discv5.PacketEncode.Frame) (initial : LocalTrace) : History → List Touch
  | .failed ops => localData initial ++ localData ops
  | .written tr => localData initial ++
      (headerOperands tr.clear ++ localData tr.plain.localOps ++
        PublicationTrace.operands f tr.wire) ++ localData tr.exit

def bodyOperands (l : Layout) (f : Discv5.PacketEncode.Frame) (flag : UInt64) :=
  (headerOrder flag).flatMap (headerData l f) ++
    supplyData l f .plain ++ publicationData l f flag

def parentOperands (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) :=
  checkOperands l f i ++
    (if (l.statusChoice i).status = 0 then bodyOperands l f i.flag else []) ++
    returnOperands f

variable {peer : Peer (packetScope l f text)} {tick : Nat} {tr : History} {out : Cpu}

theorem Execution.operands (entry : Entry p calls g auth l f i text s)
    (run : Execution p calls g auth l f i text peer tick s tr out) :
    tr.operands f (checkTrace l s i) = parentOperands l f i := by
  cases tr with
  | failed ops =>
    obtain ⟨bad,shape,_⟩ := run
    rw [History.operands,check_data entry,shape,rejection_data entry,
      parentOperands,if_neg bad,List.append_nil]
  | written tr =>
    obtain ⟨_,_,ok,_,_,_,_,header,plain,wire,exit⟩ := run
    have zero : (l.statusChoice i).status = 0 := by rw [ok]; rfl
    rw [History.operands,check_data entry,header_operands entry.entry.relocations header,plain.data,
      wire.operands,exit.data entry,parentOperands,if_pos zero,bodyOperands]

theorem Execution.parent_safe (entry : Entry p calls g auth l f i text s)
    (run : Execution p calls g auth l f i text peer tick s tr out) :
    Touch.Covered l f text (tr.operands f (checkTrace l s i)) := by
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
      exact header_safe entry.w entry.arch j e hit
  · exact .nil

theorem Execution.parent_paired {u v : Cpu} {i' : Input}
    {peer' : Peer (packetScope l f text)} {tick' : Nat} {tr' : History}
    (entry : Entry p calls g auth l f i text s) (entry' : Entry p calls g auth l f i' text u)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution p calls g auth l f i text peer tick s tr out)
    (right : Execution p calls g auth l f i' text peer' tick' u tr' v) :
    tr.operands f (checkTrace l s i) = tr'.operands f (checkTrace l u i') := by
  rw [left.operands entry,right.operands entry',parentOperands,parentOperands,
    checkOperands,checkOperands,Layout.statusChoice,Layout.statusChoice,flag,message]

end Discv5.PacketEncode.X86_64
