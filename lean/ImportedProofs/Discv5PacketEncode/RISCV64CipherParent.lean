import ImportedProofs.Discv5PacketEncode.RISCV64CipherReplay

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

variable {base link : Addr} {l : Layout} {i j : Input} {a b : Authdata} {f : Discv5.PacketEncode.Frame}

private theorem encoded_ram {p : Placement} {m : RegisterMachine} {s : CPU}
    {held owned : Addr → Prop} {span : Region} {value : ByteList}
    (encoded : EncodedByteList s.mem span.base value)
    (layout : value.WellFormed) (accessible : value.size ≤ span.bytes) (valid : span.Valid)
    (inside : ∀ q, span.Contains q → held q)
    (state : VirtualState (translation p held owned) m s) :
    EncodedByteList (ramView p m) span.base value := by
  obtain ⟨header,_,offset,payload⟩ := layout
  let actual := ramView p m
  let serial := s.mem
  have octet (i : Nat) (fit : i < span.bytes) :
      actual.read8 (span.base + BitVec.ofNat 64 i) = serial.read8 (span.base + BitVec.ofNat 64 i) :=
    state.ram _ (inside _ (caller_region_contains_offset _ valid i fit))
  have word (i : Nat) (fit : i + 8 ≤ span.bytes) :
      actual.read64 (span.base + BitVec.ofNat 64 i) = serial.read64 (span.base + BitVec.ofNat 64 i) := by
    have plus (j : Nat) (bound : j < 8) :
        actual.read8 (span.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
          serial.read8 (span.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact octet (i + j) (by omega)
    simp only [Arm64.Memory.read64, BitVec.add_zero, plus 1 (by decide),
      plus 2 (by decide), plus 3 (by decide), plus 4 (by decide), plus 5 (by decide),
      plus 6 (by decide), plus 7 (by decide)]
    have base := plus 0 (by decide)
    simp only [BitVec.add_zero] at base
    exact congrArg (fun byte => _ ++ byte) base
  have baseWord := word 0 (by omega)
  simp only [BitVec.add_zero] at baseWord
  exact ⟨baseWord.trans encoded.size, (word 8 (by omega)).trans encoded.offset,
    (word 16 (by omega)).trans encoded.count,
    fun i => (octet _ (by have := i.isLt; omega)).trans (encoded.bytes i)⟩

theorem mask_parent {s : CPU} {image : Addr → Prop}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (data : MaskData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, maskImage base p → image p) (host : MaskImage base s)
    {p : Placement} {ordinary : Addr → Prop} {m : RegisterMachine}
    (platform : PeerPlatform (translation p (packetScope l f image).protected (packetScope l f image).exclusive) ordinary m s)
    (view : VirtualState (translation p (packetScope l f image).protected (packetScope l f image).exclusive) m s) (tick : Nat) :
    ∃ events, MaskTrace base link l f i a events ∧ (cipherObservations events).length ≤ maskBound ∧
      (∀ group ∈ cipherObservations events, ∀ e ∈ group,
        CallAccess (packetScope l f image) (memoryEvent e) ∧
        ∀ peer, EnvironmentAccess (packetScope l f image) peer → ¬DataRace (memoryEvent e) peer) ∧
      ∀ peers : List (Option (PeerWrite (translation p (packetScope l f image).protected (packetScope l f image).exclusive) ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath (translation p (packetScope l f image).protected (packetScope l f image).exclusive) ordinary m peers asts final ∧
          VirtualState (translation p (packetScope l f image).protected (packetScope l f image).exclusive) final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
          Discv5.Reseed.RISCV64.NativeEffects m final ∧
          SamePermission s out ∧
          CipherExit p (packetScope l f image).protected f.ctr f.masked link m final ∧
          EncodedByteList (ramView p final) f.masked.base (maskList i a) := by
  obtain ⟨events,trace,bound,access,run⟩ :=
    mask_certified site w arch sizes data rights loaded host (fun _ h => h) platform view tick
  refine ⟨events,trace,bound,access,?_⟩
  intro peers ticks
  obtain ⟨out,final,asts,path,after,system,ram,effects,same,ret,encoded⟩ := run peers ticks
  refine ⟨out,final,asts,path,after,system,ram,effects,same,cipher_exit view after ret site.link,?_⟩
  exact encoded_ram (span := f.masked) encoded sizes.mask le_rfl
    (w.stack.area_address 3).2.1 (fun q h => .inr (.inl ((w.stack.area_address 3).2.2 q h))) after

theorem seal_parent {s : CPU} {image : Addr → Prop}
    (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (sizes : Buffers l i a) (payloadPresent : i.flag ≠ 1)
    (data : SealData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, sealImage base p → image p) (host : LinuxImage base s)
    {p : Placement} {ordinary : Addr → Prop} {m : RegisterMachine}
    (platform : PeerPlatform (translation p (packetScope l f image).protected (packetScope l f image).exclusive) ordinary m s)
    (view : VirtualState (translation p (packetScope l f image).protected (packetScope l f image).exclusive) m s) (tick : Nat) :
    ∃ events, SealTrace base link l f i a events ∧ (cipherObservations events).length ≤ sealBound i a ∧
      (∀ group ∈ cipherObservations events, ∀ e ∈ group,
        CallAccess (packetScope l f image) (memoryEvent e) ∧
        ∀ peer, EnvironmentAccess (packetScope l f image) peer → ¬DataRace (memoryEvent e) peer) ∧
      ∀ peers : List (Option (PeerWrite (translation p (packetScope l f image).protected (packetScope l f image).exclusive) ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath (translation p (packetScope l f image).protected (packetScope l f image).exclusive) ordinary m peers asts final ∧
          VirtualState (translation p (packetScope l f image).protected (packetScope l f image).exclusive) final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
          Discv5.Reseed.RISCV64.NativeEffects m final ∧
          SamePermission s out ∧
          CipherExit p (packetScope l f image).protected f.gcm f.ciphertext link m final ∧
          EncodedByteList (ramView p final) f.ciphertext.base (cipherList i a) := by
  obtain ⟨events,trace,bound,access,run⟩ :=
    seal_certified site w arch sizes payloadPresent data rights loaded host (fun _ h => h) platform view tick
  refine ⟨events,trace,bound,access,?_⟩
  intro peers ticks
  obtain ⟨out,final,asts,path,after,system,ram,effects,same,ret,encoded⟩ := run peers ticks
  refine ⟨out,final,asts,path,after,system,ram,effects,same,cipher_exit view after ret site.link,?_⟩
  exact encoded_ram (span := f.ciphertext) encoded sizes.cipher le_rfl
    (w.stack.area_address 4).2.1 (fun q h => .inr (.inl ((w.stack.area_address 4).2.2 q h))) after

end Discv5.PacketEncode.RISCV64
