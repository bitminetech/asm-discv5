import ImportedProofs.Discv5PacketEncode.X86_64Contract
import ImportedProofs.Discv5PacketEncode.X86_64DecisionData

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


def dispatchData (f : Discv5.PacketEncode.Frame) : List Touch := [.data true f.childSP 8]

variable {peer : Peer (packetScope l f text)} {tick : Nat}

theorem MaskExecution.operands {events} {out : Cpu}
    (run : MaskExecution base p auth l f i a text peer tick s events out) :
    let t := ctrArgs s
    localData (ctrTrace s ++ [(t,⟨.call (.rel (Transfer.ctr.disp base p)),5⟩)]) = dispatchData f := by
  obtain ⟨_,_,site,_⟩ := run
  change [Touch.data true (s.regs.rsp - 8#64) 8] = [Touch.data true f.childSP 8]
  have stack : s.regs.rsp - 8#64 = f.childSP := site.stack
  rw [stack]

theorem SealExecution.operands {events} {out : Cpu}
    (run : SealExecution base p auth l f i a text peer tick s events out) :
    let t := gcmArgs s
    localData (gcmTrace s ++ [(t,⟨.call (.rel (Transfer.gcm.disp base p)),5⟩)]) = dispatchData f := by
  obtain ⟨_,_,site,_⟩ := run
  change [Touch.data true (s.regs.rsp - 8#64) 8] = [Touch.data true f.childSP 8]
  have stack : s.regs.rsp - 8#64 = f.childSP := site.stack
  rw [stack]

def PublicationTrace.operands (f : Discv5.PacketEncode.Frame) (tr : PublicationTrace) : List Touch :=
  dispatchData f ++ localData tr.iv.localOps ++ localData tr.header.localOps ++ localData tr.branch ++
    match tr.body with
    | none => []
    | some (_,block) => dispatchData f ++ localData block.localOps

def publicationData (l : Layout) (f : Discv5.PacketEncode.Frame) (flag : UInt64) :=
  dispatchData f ++ supplyData l f .iv ++ supplyData l f .masked ++ decisionData f flag ++
    if flag = 1 then [] else dispatchData f ++ supplyData l f .sealedBody

theorem PublicationRun.operands {tr} {t : Cpu}
    (run : PublicationRun base p calls g auth l f i a text peer tick s tr t) :
    PublicationTrace.operands f tr = publicationData l f i.flag := by
  obtain ⟨_,_,_,_,_,iv,h,branch,rest⟩ := run
  rw [PublicationTrace.operands,publicationData,iv.data,h.data,branch.data]
  rcases rest with ⟨who,empty,_⟩ | ⟨non,_,_,_,someBody,_,last⟩
  · rw [if_pos who,empty]
  · rw [if_neg non,someBody]
    dsimp only
    rw [last.data]

theorem publication_safe (w : Workspace l f i text) (arch : f.isa = .x86_64) (sizes : Buffers l i a) :
    Touch.Covered l f text (publicationData l f i.flag) := by
  have jump : Touch.Covered l f text (dispatchData f) := by
    unfold dispatchData Frame.childSP
    rw [Frame.linkSize,arch]
    exact .cons (.calleeLink w arch) .nil
  unfold publicationData
  refine .append (((jump.append (supply_safe w arch sizes .iv)).append
    (supply_safe w arch sizes .masked)).append (decision_safe w arch i.flag)) ?_
  split
  · exact .nil
  · exact jump.append (supply_safe w arch sizes .sealedBody)

end Discv5.PacketEncode.X86_64
