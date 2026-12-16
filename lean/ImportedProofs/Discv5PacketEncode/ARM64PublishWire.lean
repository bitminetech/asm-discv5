import ImportedProofs.Discv5PacketEncode.ARM64GuardPlatform
import ImportedProofs.Discv5PacketEncode.ARM64CipherHost
import ImportedProofs.Discv5PacketEncode.ARM64MaskStage
import ImportedProofs.Discv5PacketEncode.ARM64SealStage
import ImportedProofs.Discv5PacketEncode.ARM64BetweenCiphers

namespace Discv5.PacketEncode.ARM64
open EthLibPacket.Networking.Discv5
open Crypto.Baseline (CallAccess DataRace)
open Crypto.ARM64.Linked (LinkedSchedule)
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

variable {base : BitVec 64} {l : Layout} {i : Input} {a : Authdata}
  {f : Discv5.PacketEncode.Frame} {text : BitVec 64 → Prop}

structure PublicationTrace where
  mask : List wrapperSpecification.Event
  iv : BlockTrace
  header : BlockTrace
  branch : LocalTrace
  body : Option (List Crypto.AES128GCMAE.ARM64.specification.Event × BlockTrace)

def PublicationRun (base : BitVec 64) (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : BitVec 64 → Prop) (peer : Peer (packetScope l f text)) (tick : Nat)
    (s : State) (tr : PublicationTrace) (out : State) : Prop :=
  ∃ masked first second target,
    MaskExecution base p calls l f i a text peer tick s tr.mask masked ∧
    SupplyBlock base p calls l f i a .iv masked tr.iv first ∧
    SupplyBlock base p calls l f i a .masked first tr.header second ∧
    DecisionRun base p calls l f i a second tr.branch target ∧
    ((i.flag = 1 ∧ tr.body = none ∧ target = out) ∨
     (i.flag ≠ 1 ∧ ∃ events block final, tr.body = some (events,block) ∧
       SealExecution base p calls l f i a text peer (tick + tr.mask.length) target events final ∧
       SupplyBlock base p calls l f i a .sealedBody final block out))

theorem publish_wire {origin s : State} {p : Children} {calls : CallWords}
    (copy : Discv5.Baseline.Equal Discv5.Copy.ARM64.requirements)
    (w : Workspace l f i text) (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (rel : Relocations base p calls)
    (host : CipherHost p l f text origin) (current : CipherState l f text origin s)
    (peer : Peer (packetScope l f text)) (tick : Nat)
    (initial : AtBody base p calls l f i a text 112 s)
    (prior : MaskReady s.mem l f i a) :
    ∃ tr out, PublicationRun base p calls l f i a text peer tick s tr out ∧
      AtBody base p calls l f i a text 147 out ∧ CipherState l f text origin out ∧
      ReturnFrame l f text s.mem out.mem ∧ Outputs out.mem l i a ∧
      fixedRegs out = fixedRegs s := by
  obtain ⟨events,m,mask,stable,_,resume,_,frame,masked⟩ :=
    mask_stage w arch sizes rel host current peer tick initial prior
  obtain ⟨iv,b,header,c,branch,t,ivRun,headerRun,path,ambient,same,decision⟩ :=
    between_ciphers copy w sizes arch rel resume masked
  have there := stable.advance ambient same
  have preserved := frame.toReturnFrame.join same
  rcases decision with ⟨challenge,last,published⟩ | ⟨used,atCall,tail,ready⟩
  · exact ⟨⟨events,iv,header,branch,none⟩,t,
      ⟨m,b,c,t,mask,ivRun,headerRun,path,.inl ⟨challenge,rfl,rfl⟩⟩,
      last,there,preserved,published,ambient.fixed.trans mask.fixed⟩
  · obtain ⟨auth,u,run,returned,encoded,atCopy,dst,_,kept,packet⟩ :=
      seal_stage w arch sizes rel host there peer (tick + events.length) atCall tail ready used
    have grant : u.mem.canRead (u.sp + 1056#64) 8 = true := by
      rw [atCopy.stack]
      exact protected_word atCopy.host (.stack (off := 1056) w
        (by rw [Frame.privateSize,arch]; decide) (by decide))
    obtain ⟨block,v,write,last,live,endFrame,published⟩ :=
      after_seal copy w sizes arch rel atCopy dst packet encoded grant
    exact ⟨⟨events,iv,header,branch,some (auth,block)⟩,v,
      ⟨m,b,c,t,mask,ivRun,headerRun,path,.inr ⟨used,auth,block,u,rfl,run,write⟩⟩,
      last,returned.advance live endFrame.toReturnFrame,
      (preserved.join kept.toReturnFrame).join endFrame.toReturnFrame,published,
      live.fixed.trans (run.fixed.trans (ambient.fixed.trans mask.fixed))⟩

end Discv5.PacketEncode.ARM64
