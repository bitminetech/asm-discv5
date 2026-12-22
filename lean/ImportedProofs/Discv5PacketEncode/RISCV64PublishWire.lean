import ImportedProofs.Discv5PacketEncode.RISCV64GuardPlatform
import ImportedProofs.Discv5PacketEncode.RISCV64CipherHost
import ImportedProofs.Discv5PacketEncode.RISCV64MaskStage
import ImportedProofs.Discv5PacketEncode.RISCV64SealStage
import ImportedProofs.Discv5PacketEncode.RISCV64BetweenCiphers

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity callStack outputBuffer callScope)
open Crypto.Reference (ByteList)
open Discv5.Bucket.RISCV64 (Placement)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (CallAccess Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.PacketEncode
open Discv5.PacketSeal.RISCV64 (MaskTrace SealTrace call_mask_linux call_seal_linux LinuxReturn LinuxImage MaskImage maskBound sealBound)
open Crypto.Baseline (EnvironmentAccess DataRace)
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 28000
set_option maxHeartbeats 3800000

open Discv5.Bucket.RISCV64 (view)
open Discv5.RISCV64.LinkedFetch

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

variable {base : BitVec 64} {l : Layout} {i : Input} {a : Authdata}
  {f : Discv5.PacketEncode.Frame} {text : BitVec 64 → Prop}

open LeanRV64D.Functions Discv5.RISCV64.LinuxRAM

structure PublicationTrace where
  mask : List (List Access)
  iv : BlockTrace
  header : BlockTrace
  branch : LocalTrace
  body : Option (List (List Access) × BlockTrace)

def PublicationRun (linked : LinkedImage) (p : Placement) (base stop : BitVec 64)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : BitVec 64 → Prop) (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat)
    (s : Machine) (tr : PublicationTrace) (out : Machine) : Prop :=
  ∃ masked first second target,
    MaskExecution linked p base stop l f i a text peer tick s tr.mask masked ∧
    SupplyBlock linked p base stop l f i a .iv masked tr.iv first ∧
    SupplyBlock linked p base stop l f i a .masked first tr.header second ∧
    DecisionRun linked p base stop l f i a second tr.branch target ∧
    ((i.flag = 1 ∧ tr.body = none ∧ target = out) ∨
     (i.flag ≠ 1 ∧ ∃ events block final, tr.body = some (events,block) ∧
       SealExecution linked p base stop l f i a text peer (tick + tr.mask.length) target events final ∧
       SupplyBlock linked p base stop l f i a .sealedBody final block out))

theorem publish_wire {origin s : RegisterMachine} {linked : LinkedImage} {p : Placement} {stop : BitVec 64}
    (copy : Discv5.Baseline.Equal Discv5.Copy.RISCV64.requirements)
    (w : Workspace l f i text) (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (host : CipherHost linked p base l f text origin) (current : CipherState p text origin s)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat)
    (initial : AtBody linked p base stop l f i a text 121 s)
    (prior : MaskReady (ramView p s) l f i a) :
    ∃ tr out, PublicationRun linked p base stop l f i a text peer tick s tr out ∧
      AtBody linked p base stop l f i a text 156 out ∧ CipherState p text origin out ∧
      ReturnFrame l f text (ramView p s) (ramView p out) ∧ Outputs (ramView p out) l i a ∧
      fixedRegs out = fixedRegs s ∧ Discv5.Reseed.RISCV64.NativeEffects s out := by
  obtain ⟨events,m,mask,stable,maskEffects,_,resume,_,frame,masked⟩ :=
    mask_stage w arch sizes host current peer tick initial prior
  obtain ⟨iv,b,header,c,branch,t,ivRun,headerRun,path,ambient,same,decision⟩ :=
    between_ciphers copy w sizes arch resume masked
  have beforeBranch := maskEffects.trans ⟨ambient.output,ambient.tags,ambient.choice,ambient.cycles⟩
  have there := stable.advance ambient same
  have preserved := frame.toReturnFrame.join same
  rcases decision with ⟨challenge,last,published⟩ | ⟨used,atCall,tail,ready⟩
  · exact ⟨⟨events,iv,header,branch,none⟩,t,
      ⟨m,b,c,t,mask,ivRun,headerRun,path,.inl ⟨challenge,rfl,rfl⟩⟩,
      last,there,preserved,published,ambient.fixed.trans mask.fixed,beforeBranch⟩
  · obtain ⟨auth,u,run,returned,sealEffects,encoded,atCopy,dst,_,kept,packet⟩ :=
      seal_stage w arch sizes host there peer (tick + events.length) atCall tail ready used
    let addr := Segment.sealedBody.dst l f i a
    have setup : Preparing u (tailSource2 u base addr f.workingSP) := .arg11 (.arg10 .start _ _) _ _
    have access := ((setup.ambient p).data (base+484#64) .x5 (f.workingSP+1152#64) (by decide)).put_reg
      .nextPC (fallPC linked base 154) (by decide)
    have grant := host.read _ (returned.system.trans access.system) (returned.ram.trans access.ram)
    obtain ⟨block,v,write,last,live,endFrame,published⟩ :=
      after_seal copy w sizes arch atCopy dst packet encoded grant
    exact ⟨⟨events,iv,header,branch,some (auth,block)⟩,v,
      ⟨m,b,c,t,mask,ivRun,headerRun,path,.inr ⟨used,auth,block,u,rfl,run,write⟩⟩,
      last,returned.advance live endFrame.toReturnFrame,
      (preserved.join kept.toReturnFrame).join endFrame.toReturnFrame,published,
      live.fixed.trans (run.fixed.trans (ambient.fixed.trans mask.fixed)),
      (beforeBranch.trans sealEffects).trans ⟨live.output,live.tags,live.choice,live.cycles⟩⟩

end Discv5.PacketEncode.RISCV64
