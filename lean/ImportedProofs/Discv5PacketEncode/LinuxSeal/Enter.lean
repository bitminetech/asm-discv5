import ImportedProofs.Discv5PacketEncode.RISCV64CipherImages
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Call

namespace Discv5.PacketSeal.RISCV64

open Discv5.PacketEncode
open Discv5.PacketEncode.RISCV64
open EthLibPacket.Networking.Discv5
open Crypto.AES128GCMAE.RISCV64 hiding Invocation Environment SamePublic Result

set_option maxRecDepth 35000
set_option maxHeartbeats 3600000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg MemorySchedule)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded literalAddress)

/-- Text, tables and alignment at the native Linux entry. The caller
    constructs the logical borrow from its own memory grants. -/
structure LinuxImage (base : BitVec 64) (cpu : Crypto.RISCV64.CPU) : Prop where
  pc : cpu.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  wrapperCode : Code base cpu
  cipherCode : CtrCodeLoaded (aesBase base) cpu.mem
  hashCode : AES128GHASH.RV64.loaded (hashBase base) cpu
  constants : CtrLiteralsLoaded (aesBase base) cpu.mem
  wrapperPlacement : UserCode instructions base cpu.mem
  cipherPlacement : ∀ r : CtrRoutine, UserCode r.bytes (r.address (aesBase base)) cpu.mem
  hashPlacement : UserCode AES128GHASH.RV64.imageBytes (hashBase base) cpu.mem
  wrapperValid : (wrapperRegion base).Valid
  cipherValid : ∀ r : CtrRoutine, (cipherRegion base r).Valid
  hashValid : (hashRegion base).Valid
  constantAccess : Readable cpu.mem (constantRegion (aesBase base))
  constantAligned : (constantRegion (aesBase base)).base.toNat % 8 = 2

theorem enter {s : CPU} {image : Addr → Prop} {link : Addr}
    (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (data : SealData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, sealImage base p → image p)
    (host : LinuxImage base s) :
    let loan := callScope base s l.message.bytes 536 1304
    ∃ call : Invocation base, call.cpu = s.write (viewMemory loan s.mem) ∧
      call.inputExtent = l.message.bytes ∧ call.aadExtent = 536 ∧ call.outputExtent = 1304 ∧
      SealArguments call l i a ∧ Delegation (packetScope l f image) call.scope := by
  let loan := callScope base s l.message.bytes 536 1304
  let child := s.write (viewMemory loan s.mem)
  obtain ⟨code,cipher,hash,constants,wp,cp,hp⟩ :=
    seal_images l host.wrapperCode host.cipherCode host.hashCode host.constants
      host.wrapperPlacement host.cipherPlacement host.hashPlacement
      host.wrapperValid host.cipherValid host.hashValid
  have constantRead : Readable child.mem (constantRegion (aesBase base)) := by
    refine ⟨host.constantAccess.1,fun p h => view_read (scope := loan) ?_ (host.constantAccess.2 p h)⟩
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  have checked : SealHost base child l :=
    ⟨host.pc,host.aligned,host.link,code,cipher,hash,constants,wp,cp,hp,host.wrapperValid,
      host.cipherValid,host.hashValid,constantRead,host.constantAligned,narrow_scoped loan s.mem⟩
  have here : SealSite l f link child :=
    ⟨site.stack,site.link,site.arg0,site.arg1,site.arg2,site.arg3,site.arg4⟩
  have place := seal_placement here w arch loaded (seal_grants base site w arch rights) checked
  obtain ⟨call,state,n,m,k,args⟩ := seal_call w.valid sizes place (data.narrow loan)
    here.arg0 here.arg1 here.arg2 here.arg3 here.arg4
  refine ⟨call,state,n,m,k,args,?_⟩
  rw [Invocation.scope,state,n,m,k]
  exact (seal_scope here w arch loaded).1

end Discv5.PacketSeal.RISCV64
