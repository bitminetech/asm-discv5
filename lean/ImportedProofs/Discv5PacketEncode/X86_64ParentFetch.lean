import ImportedProofs.Discv5PacketEncode.X86_64SupplyFetch
import ImportedProofs.Discv5PacketEncode.X86_64RejectFetch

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


/-- The two crypto setup paths have separate fetch projections in
    MaskExecution and SealExecution. Here we compare all remaining
    instructions, keeping the public call boundaries. -/
def PublicationTrace.SameFetches (x y : PublicationTrace) : Prop :=
  fetches x.iv.localOps = fetches y.iv.localOps ∧
  fetches x.header.localOps = fetches y.header.localOps ∧
  fetches x.branch = fetches y.branch ∧
  x.body.map (fun pair => fetches pair.2.localOps) =
    y.body.map (fun pair => fetches pair.2.localOps)

def History.SameFetches : History → History → Prop
  | .failed xs,.failed ys => fetches xs = fetches ys
  | .written x,.written y =>
      x.clear.map (fun b => fetches b.localOps) = y.clear.map (fun b => fetches b.localOps) ∧
      fetches x.plain.localOps = fetches y.plain.localOps ∧ x.wire.SameFetches y.wire ∧
      fetches x.exit = fetches y.exit
  | _,_ => False

variable {peer peer' : Peer (packetScope l f text)} {tick tick' : Nat}
    {t u v : Cpu} {i' : Input} {a' : Authdata}

theorem PublicationRun.fetches_eq {tr tr' : PublicationTrace}
    (flag : i.flag = i'.flag)
    (left : PublicationRun base p calls g auth l f i a text peer tick s tr t)
    (right : PublicationRun base p calls g auth l f i' a' text peer' tick' u tr' v) :
    tr.SameFetches tr' := by
  obtain ⟨_,_,_,_,_,iv,h,branch,rest⟩ := left
  obtain ⟨_,_,_,_,_,iv',h',branch',rest'⟩ := right
  refine ⟨iv.fetches_eq iv',h.fetches_eq h',branch.fetches_eq flag branch',?_⟩
  rcases rest with ⟨who,empty,_⟩ | ⟨non,_,_,_,body,_,last⟩ <;>
    rcases rest' with ⟨who',empty',_⟩ | ⟨non',_,_,_,body',_,last'⟩
  · rw [empty,empty']
  · exact False.elim (non' (flag.symm.trans who))
  · exact False.elim (non (flag.trans who'))
  · rw [body,body']
    exact congrArg some (last.fetches_eq last')

theorem Execution.fetches_eq {tr tr' : History}
    (entry : Entry p calls g auth l f i text s) (entry' : Entry p calls g auth l f i' text u)
    (place : s.rip = u.rip)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution p calls g auth l f i text peer tick s tr t)
    (right : Execution p calls g auth l f i' text peer' tick' u tr' v) :
    fetches (checkTrace l s i) = fetches (checkTrace l u i') ∧
      tr.SameFetches tr' := by
  refine ⟨check_fetches entry entry' place flag message,?_⟩
  have choice : l.statusChoice i = l.statusChoice i' := by
    rw [Layout.statusChoice,Layout.statusChoice,flag,message]
  cases tr <;> cases tr'
  · obtain ⟨_,shape,_⟩ := left
    obtain ⟨_,shape',_⟩ := right
    rw [History.SameFetches,shape,shape']
    exact rejection_fetches entry entry' place choice
  · obtain ⟨bad,_⟩ := left
    obtain ⟨_,_,ok,_⟩ := right
    rw [choice,ok] at bad
    exact False.elim (bad rfl)
  · obtain ⟨_,_,ok,_⟩ := left
    obtain ⟨bad,_⟩ := right
    rw [← choice,ok] at bad
    exact False.elim (bad rfl)
  · obtain ⟨_,_,_,_,_,_,_,header,plain,wire,exit⟩ := left
    obtain ⟨_,_,_,_,_,_,_,header',plain',wire',exit'⟩ := right
    rw [← place] at header' plain' wire'
    rw [← flag] at header'
    exact ⟨header_fetches header header',plain.fetches_eq plain',
      wire.fetches_eq flag wire',exit.fetches_eq place exit'⟩

end Discv5.PacketEncode.X86_64
