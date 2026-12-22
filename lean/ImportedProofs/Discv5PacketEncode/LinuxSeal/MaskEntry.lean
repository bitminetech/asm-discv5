import ImportedProofs.Discv5PacketEncode.LinuxSeal.MaskTrace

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

structure MaskImage (base : Addr) (s : CPU) : Prop where
  pc : s.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (s.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base s.mem
  executable : CodeExecutable base s
  literals : CtrLiteralsLoaded base s.mem
  fetch : ∀ r : CtrRoutine, s.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  constants : (constantRegion base).Valid
  constantAligned : (constantRegion base).base.toNat % 8 = 2
  readable : ∀ p, (constantRegion base).Contains p → s.mem.canRead p 1 = true

theorem mask_entry {image : Addr → Prop}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (data : MaskData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, maskImage base p → image p) (host : MaskImage base s) :
    let loan := wrapperScope base s 520 520
    let child := childView loan s
    MaskEntry base link l f i a child ∧ WrapperCallRegions base child 520 520 ∧
      CtrCodeLoaded base child.mem ∧ CtrLiteralsLoaded base child.mem ∧ CodeExecutable base child ∧
      (∀ r : CtrRoutine, child.mem.canExec (r.address base) (byteLength r.bytes + 2) = true) ∧
      Delegation (packetScope l f image) loan := by
  let loan := wrapperScope base s 520 520
  let child := childView loan s
  obtain ⟨code,literals,exec,fetch⟩ := mask_images host.code host.literals host.executable host.fetch
  have here : MaskSite l f link child :=
    ⟨site.stack,site.link,site.arg0,site.arg1,site.arg2,site.arg3⟩
  have constants (p) (hit : (constantRegion base).Contains p) : child.mem.canRead p 1 = true :=
    view_read (scope := loan) (.inl (.inr (.inr (.inr (.inr hit))))) (host.readable p hit)
  have regions := mask_regions here w arch sizes (data.narrow loan) (mask_grants base site w arch rights)
    loaded host.constants host.constantAligned constants
  have key (j : Fin 16) : child.mem.read8 (atByte (child.reg 10#5) j.val) =
      (maskingKey i.destination)[j].toBitVec := by
    rw [here.arg0]
    exact data.dest.mask_key j
  have capacity : wrapperOutputCapacity child = 520#64 := by
    change child.mem.read64 (child.reg 13#5) = _
    rw [here.arg3]
    exact data.capacity
  have tiny : 24 + (plainList i a).bytes.size ≤ 520 := sizes.ctrRoom
  have input : EncodedByteList child.mem (child.reg 12#5) (plainList i a) := by
    rw [here.arg2]; exact (data.narrow loan).input
  have count : (wrapperInputCount child).toNat = (plainList i a).bytes.size := by
    change (child.mem.read64 (child.reg 12#5 + 16#64)).toNat = _
    rw [input.count,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have room : 24 + (wrapperInputCount child).toNat ≤ (wrapperOutputCapacity child).toNat := by
    rw [count,capacity]
    exact tiny
  exact ⟨⟨here,host.pc,host.aligned,capacity,input.offset,count,by omega,key,ctr_mask_input input,
    wrapper_success_access_of_regions base child regions _ host.pc host.aligned room key literals⟩,
    regions,code,literals,exec,fetch,(mask_scope site w arch loaded).1⟩

end Discv5.PacketSeal.RISCV64
