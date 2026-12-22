import ImportedProofs.Discv5PacketEncode.ChildViews
import ImportedProofs.Discv5PacketEncode.RISCV64CipherResume
import ImportedProofs.Discv5PacketEncode.RISCV64CipherKeep
import ImportedProofs.Discv5PacketEncode.RISCV64CopyFrame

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

theorem seal_at_call {s child : RegisterMachine} {linked : LinkedImage} {p : Placement} {cpu : CPU}
    (w : Workspace l f i text) (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (fit : (callerCode base).Valid)
    (mapped : ∀ q, (callerCode base).Contains q → text q)
    (loaded : ImageMapped (view p s) base (image linked))
    (mem : child.mem = s.mem) (sp : child.regs.get? .x2 = some f.workingSP)
    (site : SealSite l f (sitePC linked base Transfer.gcm.resume) cpu)
    (prior : SealReady (ramView p s) l f i a)
    (used : i.flag ≠ 1)
    (rights : DataRights l f (fun p => cpu.mem.canRead p 1 = true) (fun p => cpu.mem.canWrite p 1 = true))
    (loadedImage : ∀ p, sealImage (Transfer.gcm.target linked base) p → text p) (host : LinuxImage (Transfer.gcm.target linked base) cpu)
    {ordinary : Addr → Prop}
    (platform : PeerPlatform (translation p (packetScope l f text).protected (packetScope l f text).exclusive) ordinary child cpu)
    (virtual : VirtualState (translation p (packetScope l f text).protected (packetScope l f text).exclusive) child cpu) (tick : Nat) :
    ∃ events, SealTrace (Transfer.gcm.target linked base) (sitePC linked base Transfer.gcm.resume) l f i a events ∧ (cipherObservations events).length ≤ sealBound i a ∧
      (∀ group ∈ cipherObservations events, ∀ e ∈ group,
        CallAccess (packetScope l f text) (memoryEvent e) ∧
        ∀ peer, EnvironmentAccess (packetScope l f text) peer → ¬DataRace (memoryEvent e) peer) ∧
      ∀ peers : List (Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath (translation p (packetScope l f text).protected (packetScope l f text).exclusive) ordinary child peers asts final ∧
          VirtualState (translation p (packetScope l f text).protected (packetScope l f text).exclusive) final out ∧ SystemRegistersAgree child final ∧ RAMFrame ordinary child final ∧
          Discv5.Reseed.RISCV64.NativeEffects child final ∧
          SamePermission cpu out ∧
          CipherExit p (packetScope l f text).protected f.gcm f.ciphertext (sitePC linked base Transfer.gcm.resume) child final ∧
          EncodedByteList (ramView p final) f.ciphertext.base (cipherList i a) ∧
          final.regs.get? .PC = some (sitePC linked base Transfer.gcm.resume) ∧
          ImageMapped (view p final) base (image linked) ∧ final.regs.get? .x2 = some f.workingSP ∧
          Preserved child final ∧ BodyFrame l f text (ramView p s) (ramView p final) ∧
          PacketPrefix (ramView p final) l i a := by
  have keep : Retained l f text 0 (ramView p s).read8 cpu.mem.read8 := by
    have same : ramView p child = ramView p s := by unfold ramView view; rw [mem]
    rw [← same]
    exact ⟨fun q h _ _ _ => (virtual.ram q h).symm⟩
  obtain ⟨events,trace,bound,access,run⟩ :=
    seal_parent site w arch sizes used (prior.child w sizes keep) rights loadedImage host platform virtual tick
  refine ⟨events,trace,bound,access,?_⟩
  intro peers ticks
  obtain ⟨out,final,asts,path,after,system,ram,effects,same,ret,encoded⟩ := run peers ticks
  obtain ⟨pc,stack,code,retained⟩ := seal_resume w fit mapped loaded mem sp ret
  have bytes : Retained l f text 4 (ramView p s).read8 (ramView p final).read8 := retained
  exact ⟨out,final,asts,path,after,system,ram,effects,same,ret,encoded,pc,code,stack,(cipher_preserved ret).1,
    bytes.body_frame w (by decide),prior.toPacketPrefix.retained w sizes bytes⟩

end Discv5.PacketEncode.RISCV64
