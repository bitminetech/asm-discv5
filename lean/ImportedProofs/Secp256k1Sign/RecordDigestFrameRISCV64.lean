import ImportedProofs.Secp256k1Sign.RecordKeccakAssetsRISCV64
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

open Discv5.Hash.RISCV64 (PlatformCopy PrefixGeometry physicalWritable stackExtent slots_in_wrapper)
open Discv5.IDVerify.RISCV64 (HashCopyLoader hashCallMemory_write hashCallMemory_read hash_call_platform)
open Crypto.ARM64.Imported (caller_region_write caller_read_of_bytes caller_write_of_bytes)
variable {addr : Addr}

def digestTemplate (initial : CPU) (work : Addr) (x : Input) :=
  ((((initial.put 2 (work-112)).put 10 (work+1408)).put 11
    (BitVec.ofNat 64 (content x).length)).put 12 (work+1776)).put 13 1

theorem DigestPosition.layout_eq (pos : DigestPosition l work x s)
    (initial : CPU) (layout : TranslatedMemory) :
    hashLayout layout (digestTemplate initial work x) = hashLayout layout s := by
  have sp : (digestTemplate initial work x).reg 2 = s.reg 2 := by rw [pos.top];simp (config := {decide := true}) [digestTemplate,CPU.reg,CPU.put]
  have dst : (digestTemplate initial work x).reg 12 = s.reg 12 := by rw [pos.dst];simp (config := {decide := true}) [digestTemplate,CPU.reg,CPU.put]
  have sel : (digestTemplate initial work x).reg 13 = s.reg 13 := by rw [pos.select];simp (config := {decide := true}) [digestTemplate,CPU.reg,CPU.put]
  unfold hashLayout physicalWritable stackExtent
  rw [sp,dst,sel]

structure DigestCopy (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (work : Addr)
    (x : Input) (initial : CPU) (entered : RegisterMachine) : Prop where
  image : HashCopyLoader (hashLayout layout (digestTemplate initial work x)) p.ordinary p (hashImage l)
    entered (digestTemplate initial work x)
  clear : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
    ¬storage work 2224 0 (destination (hashImage l) .copy + BitVec.ofNat 64 i.val)

theorem DigestCopy.port (copy : DigestCopy layout p l work x initial entered)
    (pos : DigestPosition l work x s)
    (kept : RecordBuild.Stable work 2224 0 initial.mem s.mem)
    (sys : SystemRegistersAgree entered m) (ram : RAMFrame p.ordinary entered m) :
    PlatformCopy (hashLayout layout s) p.ordinary p (hashImage l) (hashCallView layout s s) m := by
  have sp : (digestTemplate initial work x).reg 2 = s.reg 2 := by rw [pos.top];simp (config := {decide := true}) [digestTemplate,CPU.reg,CPU.put]
  have src : (digestTemplate initial work x).reg 10 = s.reg 10 := by rw [pos.src];simp (config := {decide := true}) [digestTemplate,CPU.reg,CPU.put]
  have len : (digestTemplate initial work x).reg 11 = s.reg 11 := by
    have n : s.reg 11 = BitVec.ofNat 64 (content x).length := by
      rw [← pos.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [n]
    simp (config := {decide := true}) [digestTemplate,CPU.reg,CPU.put]
  have loaded := copy.image
  rw [pos.layout_eq initial layout] at loaded
  have rebased := loaded.rebase (t := hashCallView layout s s) sp src len (fun j =>
    (hashCallMemory_octet layout s s.mem _).trans
      (Crypto.ARM64.Imported.read8_of_cell _ (kept.outside _ (copy.clear j))))
  exact HashCopyLoader.admit rebased sys ram

theorem Ready.hash_platform (start : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered) :
    PeerPlatform (hashLayout layout s) p.ordinary m (hashCallView layout s s) := by
  apply hash_call_platform
  refine ⟨fun n sys => os.wrapper.native n (start.sys.trans sys),os.wrapper.ownsOrdinary,?_⟩
  intro n t sys rights ram view
  exact os.wrapper.ram n t (start.sys.trans sys) (fun q => (start.perms q).trans (rights q))
    (start.ram.trans ram) view

theorem DigestPosition.geometry (pos : DigestPosition l work x s)
    (room : SignSpace state work 2224) (grants : SignGrant state work addr initial)
    (kept : RecordBuild.Stable work 2224 0 initial.mem s.mem) (layout : TranslatedMemory) :
    PrefixGeometry (hashCallView layout s s) ∧ stackExtent s ≤ (s.reg 2).toNat := by
  have enough := room.available
  have extent : stackExtent s = 880 := by rw [stackExtent,pos.select,if_neg (by decide)]
  have reserve : 880 ≤ (s.reg 2).toNat := by rw [pos.top];bv_omega
  have align : (s.reg 2).toNat % 16 = 0 := by
    rw [pos.top];exact stackRegion_aligned work 112 room.aligned (by decide) (by omega)
  refine ⟨⟨Nat.le_trans (by decide : 448 ≤ 880) reserve,align,?_⟩,by rw [extent];exact reserve⟩
  apply hashCallMemory_write.mpr
  constructor
  · rw [kept.writes]
    apply caller_write_of_bytes
    intro j hj
    apply grants.lowerWrite.write
    apply pos.inside room
    left
    have valid : (wrapperStack s).Valid := by
      rw [pos.wrapper]
      exact regionSlice_valid _ 1664 448 room.valid (by change 1664+448 ≤ 2224;decide)
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ valid j hj
  · intro j hj
    left
    refine ⟨432+j,by rw [extent];omega,?_⟩
    change layout.backing _ = layout.backing (wrapperFrame s + BitVec.ofNat 64 j)
    rw [extent,wrapperFrame,BitVec.ofNat_add]
    congr 1
    bv_omega

theorem DigestPosition.slots (pos : DigestPosition l work x s)
    (room : SignSpace state work 2224) (grants : SignGrant state work addr initial)
    (kept : RecordBuild.Stable work 2224 0 initial.mem s.mem)
    (geometry : PrefixGeometry (hashCallView layout s s)) :
    ∀ u ∈ Hash.RISCV64.saveLocations,
      (hashCallView layout s s).mem.canRead (wrapperFrame s + BitVec.ofNat 64 u.2) 8 = true := by
  intro u hit
  rw [hashCallView,hashCallMemory_read]
  apply kept.readable
  apply caller_read_of_bytes
  intro j hj
  exact grants.lowerRead.read _ (pos.inside room _ (.inl (slots_in_wrapper geometry hit hj)))

end Discv5.RecordBuild.RISCV64
