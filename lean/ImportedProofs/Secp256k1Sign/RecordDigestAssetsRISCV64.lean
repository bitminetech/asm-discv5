import ImportedProofs.Secp256k1Sign.RecordDigestFrameRISCV64
import Proofs.Discv5IDVerifyRISCV64HashCopyLoader

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region Authority)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint)
open Crypto.Keccak256.RISCV64 (callMemory frameBase)
open Discv5.Hash.RISCV64 (LinkedImage wrapperStack wrapperFrame wrappedAddress wrapperText
  destination loanBefore loan_regs hashMessage message_valid keccakFootprintFor OuterRaw KeccakAccess)
open Discv5.IDSign.RISCV64 (hashImage)
open Discv5.IDVerify.RISCV64 (hashLayout hashCallView hashCallMemory_octet)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxHeartbeats 3800000
set_option maxRecDepth 46000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m : RegisterMachine} {x : Input} {a : Authority}

open Crypto.Keccak256.RISCV64 (logicalState)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.RISCV64 (RawDigestLoans WrapperLoaded hashMessage rawBytes rawBytes_size stackExtent
  DigestReady)
open Discv5.IDVerify.RISCV64 (hashCallView_project hashCallMemory_exec)

structure DigestAssets (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (work : Addr)
    (x : Input) (initial : CPU) (entered : RegisterMachine) (a : Authority) : Prop where
  wrapper : WrapperLoaded (hashImage l) (wrappedAddress (hashImage l)) initial.mem
  executable : initial.mem.canExec (wrappedAddress (hashImage l)) 104 = true
  code : KeccakAssets l work initial a
  copy : DigestCopy layout p l work x initial entered
  physical : ∀ (native : RegisterMachine) (child : CPU) (bytes : ByteArray),
    SystemRegistersAgree entered native → RAMFrame p.ordinary entered native →
    VirtualState (hashLayout layout (digestTemplate initial work x)) native child →
    bytes.size = (content x).length →
    PeerPlatform (hashLayout layout (digestTemplate initial work x)) p.ordinary native
      (logicalState (keccakMemory l work) ⟨328,24,bytes⟩ child)

variable {addr : Addr}

theorem DigestPosition.loans (pos : DigestPosition l work x s)
    (room : SignSpace state work 2224) (grants : SignGrant state work addr initial)
    (assets : DigestAssets layout p l work x initial entered a)
    (kept : RecordBuild.Stable work 2224 0 initial.mem s.mem)
    (ready : Ready layout p l initial entered s m) :
    RawDigestLoans (hashLayout layout s) p.ordinary (hashImage l) (hashCallView layout s s) m := by
  have image := assets.code.port kept layout
  have childPos := pos.project layout
  have geo := (pos.geometry room grants kept layout).1
  refine ⟨pos.slots room grants kept geo,?_,?_⟩
  · intro zero
    exact False.elim ((by decide : (1 : Addr) ≠ 0) (childPos.select.symm.trans zero))
  intro _
  refine ⟨a,image.access childPos room,image.toKeccakRegions.outer room childPos,?_,?_⟩
  · intro j fit hit
    exact image.clear _ (caller_region_contains_offset _ image.valid j fit)
      (.inl (childPos.inside room _ (.inl hit)))
  intro child native args view sys ram actual
  have shape : callMemory (destination (hashImage l) .keccak) child 328 = keccakMemory l work := by
    rw [← childPos.memory]
    obtain ⟨sp,src,dst,_⟩ := loan_regs (hashImage l) .keccak (hashCallView layout s s)
    have top : child.reg 2#5 = (loanBefore (hashImage l) .keccak (hashCallView layout s s)).reg 2#5 :=
      args.stack.trans sp.symm
    have input : child.reg 10#5 = (loanBefore (hashImage l) .keccak (hashCallView layout s s)).reg 10#5 :=
      args.input.trans src.symm
    have out : child.reg 11#5 = (loanBefore (hashImage l) .keccak (hashCallView layout s s)).reg 11#5 :=
      args.output.trans dst.symm
    rw [callMemory,callMemory,frameBase,frameBase,top,input,out]
  change PeerPlatform _ _ _ (logicalState (callMemory _ child 328) (hashMessage (hashCallView layout s s)) child)
  rw [shape]
  have physical := assets.physical native child (rawBytes (hashCallView layout s s))
    (ready.sys.trans sys) (ready.ram.trans ram)
  rw [pos.layout_eq initial layout] at physical
  exact physical view ((rawBytes_size _).trans childPos.size)

theorem DigestPosition.entry (pos : DigestPosition l work x s)
    (room : SignSpace state work 2224) (grants : SignGrant state work addr initial)
    (assets : DigestAssets layout p l work x initial entered a)
    (kept : RecordBuild.Stable work 2224 0 initial.mem s.mem)
    (ready : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered) (seen : ObservedWork layout work) :
    HashEntry layout p (hashImage l) s m := by
  obtain ⟨geometry,low⟩ := pos.geometry room grants kept layout
  have child := pos.project layout
  refine ⟨geometry,low,child.size.symm ▸ content_length pos.fits,?_,child.atPC,?_,?_,
    ready.hash_platform os,hashCallView_project ready.view,
    assets.copy.port pos kept ready.sys ready.ram,pos.loans room grants assets kept ready,?_,?_⟩
  · rw [child.link];cases l <;> decide +kernel
  · intro j hj
    have inside := caller_region_contains_offset _ (Hash.RISCV64.wrapper_text_valid (hashImage l)) j hj
    exact (hashCallMemory_octet layout s s.mem _).trans ((Crypto.ARM64.Imported.read8_of_cell _
      (kept.outside _ (assets.code.wrapper _ inside))).trans (assets.wrapper j hj))
  · exact (hashCallMemory_exec _ _ _ _ _).trans ((kept.exec _ _).trans assets.executable)
  · intro j
    rw [child.dst]
    exact seen _ (room.message_inside _ (caller_region_contains_offset _ room.message_valid j.val j.isLt))
  · exact fun _ owned => owned.2

end Discv5.RecordBuild.RISCV64
