import ImportedProofs.Discv5PacketEncode.RISCV64CipherHost
import ImportedProofs.Discv5PacketEncode.RISCV64SealInvoke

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

def SealExecution (linked : LinkedImage) (p : Placement) (base stop : BitVec 64)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : BitVec 64 → Prop) (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat)
    (s : Machine) (events : List (List Access)) (final : Machine) : Prop :=
    let t := gcmArgs s base l.key l.head l.message.base f.workingSP
    let child := dispatchTo t (Transfer.gcm.target linked base) (sitePC linked base Transfer.gcm.resume)
    BodyReplay linked base stop s (gcmTrace linked s base l.key l.head l.message.base) t ∧
    BodyReplay linked base stop t [(t, siteAt linked Transfer.gcm.site)] child ∧
    ∃ cpu, VirtualState (translation p (packetScope l f text).protected (packetScope l f text).exclusive) child cpu ∧
    SealSite l f (sitePC linked base Transfer.gcm.resume) cpu ∧
    SealTrace (Transfer.gcm.target linked base) (sitePC linked base Transfer.gcm.resume) l f i a events ∧ (cipherObservations events).length ≤ sealBound i a ∧
      (∀ group ∈ cipherObservations events, ∀ e ∈ group,
        CallAccess (packetScope l f text) (memoryEvent e) ∧
        ∀ peer, EnvironmentAccess (packetScope l f text) peer → ¬DataRace (memoryEvent e) peer) ∧
      ∃ out asts, PeerLocalPath (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary child (List.ofFn (fun j : Fin events.length => peer (tick+j.val))) asts final ∧
          VirtualState (translation p (packetScope l f text).protected (packetScope l f text).exclusive) final out ∧ SystemRegistersAgree child final ∧ RAMFrame p.ordinary child final ∧
          SamePermission cpu out ∧
          CipherExit p (packetScope l f text).protected f.gcm f.ciphertext (sitePC linked base Transfer.gcm.resume) child final

theorem seal_stage {origin s : RegisterMachine} {linked : LinkedImage} {p : Placement} {stop : BitVec 64}
    (w : Workspace l f i text) (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (host : CipherHost linked p base l f text origin) (current : CipherState p text origin s)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat)
    (initial : AtBody linked p base stop l f i a text 145 s)
    (tail : TailPointer s l f i a)
    (prior : SealReady (ramView p s) l f i a)
    (used : i.flag ≠ 1) :
    ∃ events final, SealExecution linked p base stop l f i a text peer tick s events final ∧
      CipherState p text origin final ∧ Discv5.Reseed.RISCV64.NativeEffects s final ∧
      EncodedByteList (ramView p final) f.ciphertext.base (cipherList i a) ∧
      AtBody linked p base stop l f i a text 151 final ∧ TailPointer final l f i a ∧
      Preserved s final ∧ BodyFrame l f text (ramView p s) (ramView p final) ∧
      PacketPrefix (ramView p final) l i a := by
  let t := gcmArgs s base l.key l.head l.message.base f.workingSP
  let child := dispatchTo t (Transfer.gcm.target linked base) (sitePC linked base Transfer.gcm.resume)
  have prep : Preparing s t :=
    .arg14 (.arg13 (.arg12 (.arg11 (.arg10 .start _ _) _ _) _ _) _ _) _ _
  have setup := prep.ambient p
  have zca := host.zca (put t .nextPC (fallPC linked base Transfer.gcm.site))
    (current.system.trans (setup.put_reg .nextPC _ (by decide)).system)
  have enter : Ambient p s child := setup.dispatch _ _
  have same : child.mem = s.mem := rfl
  have here := current.call enter same
  have pc : child.regs.get? .PC = some (Transfer.gcm.target linked base) :=
    read_put _ _ _
  obtain ⟨cpu,virtual,platform,rights,maskCode,sealCode⟩ := host.image child here ⟨_,pc⟩
  have region := initial.host.words.ready
  obtain ⟨path,jump,site,events,trace,bound,access,run⟩ :=
    seal_invoke w arch sizes region.valid host.mapped region.loaded initial tail
      host.sealAligned zca host.sealReturn prior used
      rights host.sealText sealCode platform virtual tick
  let peers := List.ofFn (fun j : Fin events.length => peer (tick+j.val))
  obtain ⟨out,final,asts,replay,after,system,ram,effects,equal,ret,encoded,_,_,_,resume,ptr,kept,body,result⟩ :=
    run peers (by simp [peers])
  exact ⟨events,final,⟨path,jump,cpu,virtual,site,trace,bound,access,out,asts,
    replay,after,system,ram,equal,ret⟩,here.after same system ram after body,
    (Discv5.Reseed.RISCV64.NativeEffects.mk enter.output enter.tags enter.choice enter.cycles).trans effects,
    encoded,resume,ptr,kept,body,result⟩

end Discv5.PacketEncode.RISCV64
