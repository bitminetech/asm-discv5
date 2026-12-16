import ImportedProofs.Discv5PacketEncode.X86_64GuardPlatform
import ImportedProofs.Discv5PacketEncode.X86_64CipherHost
import ImportedProofs.Discv5PacketEncode.X86_64MaskStage
import ImportedProofs.Discv5PacketEncode.X86_64SealStage
import ImportedProofs.Discv5PacketEncode.X86_64BetweenCiphers

namespace Discv5.PacketEncode.X86_64
open EthLibPacket.Networking.Discv5
open Crypto.Baseline (CallAccess DataRace)
open Crypto.X86_64.Linked (LinkedSchedule)
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView savedReg)
open Crypto.ChaCha20 (atByte)
open Crypto.AES128CTR.X86_64

open Crypto.Poly1305.X86_64 (Readable Writable)

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

variable {base : BitVec 64} {l : Layout} {i : Input} {a : Authdata}
  {f : Discv5.PacketEncode.Frame} {text : BitVec 64 → Prop}

structure PublicationTrace where
  mask : List wrapperSpecification.Event
  iv : BlockTrace
  header : BlockTrace
  branch : LocalTrace
  body : Option (List Crypto.AES128GCMAE.X86_64.specification.Event × BlockTrace)

def PublicationRun (base : BitVec 64) (p : Children) (calls : CallWords) (g : Discv5.Copy.X86_64.Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : BitVec 64 → Prop) (peer : Peer (packetScope l f text)) (tick : Nat)
    (s : Cpu) (tr : PublicationTrace) (out : Cpu) : Prop :=
  ∃ masked first second target,
    MaskExecution base p auth l f i a text peer tick s tr.mask masked ∧
    SupplyBlock base p calls g l f i a .iv masked tr.iv first ∧
    SupplyBlock base p calls g l f i a .masked first tr.header second ∧
    DecisionRun base p calls g l f i a second tr.branch target ∧
    ((i.flag = 1 ∧ tr.body = none ∧ target = out) ∨
     (i.flag ≠ 1 ∧ ∃ events block final, tr.body = some (events,block) ∧
       SealExecution base p auth l f i a text peer (tick + tr.mask.length) target events final ∧
       SupplyBlock base p calls g l f i a .sealedBody final block out))

theorem publish_wire {origin s : Cpu} {p : Children} {calls : CallWords} {auth : Crypto.Baseline.Authority} {g : Discv5.Copy.X86_64.Grants}
    (copy : Discv5.Baseline.Equal Discv5.Copy.X86_64.requirements)
    (w : Workspace l f i text) (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (rel : Relocations base p calls)
    (canon : ∀ j, canonical (sitePC base j) = true)
    (host : CipherHost p auth l f text origin) (current : CipherState text origin s)
    (peer : Peer (packetScope l f text)) (tick : Nat)
    (initial : AtBody base p calls g l f i a text 110 s)
    (prior : MaskReady (byteView s.mem) l f i a) :
    ∃ tr out, PublicationRun base p calls g auth l f i a text peer tick s tr out ∧
      AtBody base p calls g l f i a text 144 out ∧ CipherState text origin out ∧
      ReturnFrame l f text (byteView s.mem) (byteView out.mem) ∧ Outputs (byteView out.mem) l i a ∧
      fixedRegs out = fixedRegs s := by
  obtain ⟨events,m,mask,stable,_,resume,_,frame,masked⟩ :=
    mask_stage w arch sizes rel canon host current peer tick initial prior
  obtain ⟨iv,b,header,c,branch,t,ivRun,headerRun,path,ambient,same,decision⟩ :=
    between_ciphers copy w sizes arch rel canon resume masked
  have there := stable.advance same
  have preserved := frame.toReturnFrame.join same
  rcases decision with ⟨challenge,last,published⟩ | ⟨used,atCall,tail,ready⟩
  · exact ⟨⟨events,iv,header,branch,none⟩,t,
      ⟨m,b,c,t,mask,ivRun,headerRun,path,.inl ⟨challenge,rfl,rfl⟩⟩,
      last,there,preserved,published,ambient.fixed.trans mask.fixed⟩
  · obtain ⟨auth,u,run,returned,encoded,atCopy,dst,_,kept,packet⟩ :=
      seal_stage w arch sizes rel canon host there peer (tick + events.length) atCall tail ready used
    obtain ⟨block,v,write,last,live,endFrame,published⟩ :=
      after_seal copy w sizes arch rel atCopy dst packet encoded
    exact ⟨⟨events,iv,header,branch,some (auth,block)⟩,v,
      ⟨m,b,c,t,mask,ivRun,headerRun,path,.inr ⟨used,auth,block,u,rfl,run,write⟩⟩,
      last,returned.advance endFrame.toReturnFrame,
      (preserved.join kept.toReturnFrame).join endFrame.toReturnFrame,published,
      live.fixed.trans (run.fixed.trans (ambient.fixed.trans mask.fixed))⟩

end Discv5.PacketEncode.X86_64
