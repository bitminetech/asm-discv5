import ImportedProofs.Discv5PacketEncode.RISCV64CipherTrace

namespace Discv5.PacketEncode.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity callStack outputBuffer callScope)
open Crypto.Reference (gcmRequired)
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

variable {base link : Addr} {l : Layout} {i j : Input} {a b : Authdata} {f : Discv5.PacketEncode.Frame}

theorem mask_certified {s : CPU} {image : Addr → Prop}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (data : MaskData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, maskImage base p → image p) (host : MaskImage base s)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (seen : ∀ p, layout.observed p → (packetScope l f image).protected p)
    (platform : PeerPlatform layout ordinary m s)
    (view : VirtualState layout m s) (tick : Nat) :
    ∃ events, MaskTrace base link l f i a events ∧ (cipherObservations events).length ≤ maskBound ∧
      (∀ group ∈ cipherObservations events, ∀ e ∈ group,
        CallAccess (packetScope l f image) (memoryEvent e) ∧
        ∀ peer, EnvironmentAccess (packetScope l f image) peer → ¬DataRace (memoryEvent e) peer) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath layout ordinary m peers asts final ∧
          VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
          Discv5.Reseed.RISCV64.NativeEffects m final ∧
          SamePermission s out ∧
          LinuxReturn (packetScope l f image).protected f.ctr f.masked s out ∧
          EncodedByteList out.mem f.masked.base (maskList i a) := by
  obtain ⟨events,trace,bound,access,run⟩ :=
    call_mask_linux site w arch sizes data rights loaded host seen platform view tick
  exact ⟨events,trace,mask_length bound,cipher_access access,run⟩

theorem seal_certified {s : CPU} {image : Addr → Prop}
    (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (sizes : Buffers l i a) (payloadPresent : i.flag ≠ 1)
    (data : SealData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, sealImage base p → image p) (host : LinuxImage base s)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (seen : ∀ p, layout.observed p → (packetScope l f image).protected p)
    (platform : PeerPlatform layout ordinary m s)
    (view : VirtualState layout m s) (tick : Nat) :
    ∃ events, SealTrace base link l f i a events ∧ (cipherObservations events).length ≤ sealBound i a ∧
      (∀ group ∈ cipherObservations events, ∀ e ∈ group,
        CallAccess (packetScope l f image) (memoryEvent e) ∧
        ∀ peer, EnvironmentAccess (packetScope l f image) peer → ¬DataRace (memoryEvent e) peer) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath layout ordinary m peers asts final ∧
          VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
          Discv5.Reseed.RISCV64.NativeEffects m final ∧
          SamePermission s out ∧
          LinuxReturn (packetScope l f image).protected f.gcm f.ciphertext s out ∧
          EncodedByteList out.mem f.ciphertext.base (cipherList i a) := by
  obtain ⟨events,trace,bound,access,run⟩ :=
    call_seal_linux site w arch sizes payloadPresent data rights loaded host seen platform view tick
  exact ⟨events,trace,seal_length bound,cipher_access access,run⟩

end Discv5.PacketEncode.RISCV64
