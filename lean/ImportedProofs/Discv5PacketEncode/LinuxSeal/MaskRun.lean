import ImportedProofs.Discv5PacketEncode.LinuxSeal.MaskEntry
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Parent

namespace Discv5.PacketSeal.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (CallAccess Address)
open Crypto.AES128CTR.RISCV64
open Crypto.AES128CTR (readCounter readCounter_block)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendWhoareyou.RISCV64 (ctr_decoded_width)
open Discv5.PacketEncode
open Discv5.PacketEncode.RISCV64 (MaskSite mask_grants mask_regions mask_images maskImage mask_scope narrow_scoped)
open EthLibPacket.Networking.Discv5
open EthLibPacket.Cryptography.Aes (Block)

set_option maxRecDepth 28000
set_option maxHeartbeats 4100000

variable {base link : Addr} {l : Layout} {i j : Input} {a b : Authdata} {f : Discv5.PacketEncode.Frame}
    {s t : CPU}

private theorem serial_ctr {P : Addr → Prop} {tick : Nat}
    {events : List (List Access)}
    (run : CtrScheduledRun base (Discv5.MessageDecrypt.RISCV64.noLogicalOutsideWrite P)
      tick s events t) : CtrNativeRun base s events t := by
  induction run with
  | nil => exact .nil _
  | step fetched grants _ ih => exact .step fetched grants ih

theorem call_mask_linux {s : CPU} {image : Addr → Prop}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (data : MaskData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, maskImage base p → image p) (host : MaskImage base s)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (seen : ∀ p, layout.observed p → (packetScope l f image).protected p)
    (platform : PeerPlatform layout ordinary m s)
    (view : VirtualState layout m s) (tick : Nat) :
    ∃ events, MaskTrace base link l f i a events ∧ events.length ≤ maskBound ∧
      (∀ group ∈ events, ∀ a ∈ group, ∀ e ∈ Discv5.Reseed.RISCV64.nativeObservation a,
        CallAccess (packetScope l f image) (memoryEvent e)) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath layout ordinary m peers asts final ∧
          VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
          Discv5.Reseed.RISCV64.NativeEffects m final ∧
          SamePermission s out ∧
          LinuxReturn (packetScope l f image).protected f.ctr f.masked s out ∧
          EncodedByteList out.mem f.masked.base (maskList i a) := by
  let loan := wrapperScope base s 520 520
  let child := childView loan s
  obtain ⟨entry,regions,code,literals,exec,fetch,delegated⟩ :=
    mask_entry site w arch sizes data rights loaded host
  have callPlatform : PeerPlatform layout ordinary m child := child_platform platform
  have virtual : VirtualState layout m child := child_virtual_state view
  have protectedCode (p : Addr) (h : codeBytes base p) : loan.protected p :=
    .inl (.inr (.inr (.inr (.inl h))))
  have covered (p : Addr) (h : codeBytes base p) :=
    delegated.read p (protectedCode p h)
  obtain ⟨out,path,limit,result,reserved,frame,_,physical⟩ :=
    Discv5.PacketDecode.RISCV64.ctr_wrapper_success_linux regions entry.pc entry.aligned host.link
      entry.room entry.count.symm entry.key entry.payload code exec literals
      (narrow_scoped loan s.mem) covered (ctr_user_fetch fetch) seen callPlatform virtual
      (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) tick
  have access := ctr_observations protectedCode (serial_ctr path) (narrow_scoped loan s.mem) code
  have encoded := ctr_mask_output entry.site (data.narrow loan) sizes result
  refine ⟨wrapperSuccessEvents child,⟨child,entry,rfl⟩,entry.bound limit,
    fun e he r hr b hb => delegated.access (access e he r hr b hb),?_⟩
  intro peers ticks
  obtain ⟨final,asts,ran,after,system,ram,effects,_⟩ := physical peers ticks
  refine ⟨restoreRights s out,final,asts,ran.native,restored_view after,system,ram,effects,restore_permission s out,
    ⟨result.link,result.stack,result.registers,reserved,result.status,?_⟩,
    ⟨encoded.size,encoded.offset,encoded.count,encoded.bytes⟩⟩
  intro p _ offStack offOutput
  obtain ⟨_,_,_,dest,stack⟩ := site.regions w.stack arch
  have outside : ¬loan.exclusive p := by
    change ¬((wrapperAllocation s).Contains p ∨ (wrapperOutputRegion s 520).Contains p)
    rw [stack,dest]
    exact fun h => h.elim offStack offOutput
  have bytes := Crypto.ARM64.Imported.read8_of_cell p (frame p outside)
  exact bytes

end Discv5.PacketSeal.RISCV64
