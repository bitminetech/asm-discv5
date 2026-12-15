import ImportedProofs.Discv5ENRDecode.RISCV64.HashPublic

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace HashCall

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Discv5.Hash.RISCV64
  (NativeEntry HashSchedule HashNativeRun HashReturn wrapperStack wrapperFrame hashReference hashMessage
    wrappedAddress hashObservations digestArgsBlock restoreBlock prefixBlock)
open Discv5.IDVerify.RISCV64
  (hashLayout hashPeer hashCallView hashCallMemory hashSetupSteps peerWindow peerWindow_length)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Copy.RISCV64 (Placement)
open AES128GHASH.RV64 (octets)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Rlp.Reference.Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {kind : Discv5.Hash.RISCV64.LinkedImage} {place : Placement}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}

open Discv5.Hash.RISCV64 (SameHashPublic KeccakAccess RawDigestLoans loanBefore loan_regs loan_memory
  OuterRaw keccakFootprintFor keccak_table_address message_valid saveLocations wrapperText)
open Crypto.Keccak256.RISCV64 (callMemory codeBytes instructions)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Authority)
open Discv5.IDVerify.RISCV64 (HashCopyLoader hashCallMemory_octet hashCallMemory_exec hashCallMemory_read
  hashCallMemory_write hashCallView_project hash_call_platform)
variable {authority : Authority}


def keccak (kind : Discv5.Hash.RISCV64.LinkedImage) := Discv5.Hash.RISCV64.destination kind .keccak

def KeccakBytes (kind : Discv5.Hash.RISCV64.LinkedImage) (u v : CPU) : Prop :=
  ∀ j < 0x620, v.mem.read8 (keccak kind + BitVec.ofNat 64 j) =
    u.mem.read8 (keccak kind + BitVec.ofNat 64 j)

theorem wrapper_eq (h : SameHashPublic u v) : wrapperFrame u = wrapperFrame v := by
  rw [wrapperFrame, wrapperFrame, h.stack]

theorem areas_eq (kind : Discv5.Hash.RISCV64.LinkedImage) (h : SameHashPublic u v) :
    callMemory (keccak kind) (loanBefore kind .keccak u) 328 =
      callMemory (keccak kind) (loanBefore kind .keccak v) 328 := by
  obtain ⟨a,b,c,_⟩ := loan_regs kind .keccak u
  obtain ⟨x,y,z,_⟩ := loan_regs kind .keccak v
  have sp : (loanBefore kind .keccak u).reg 2#5 = (loanBefore kind .keccak v).reg 2#5 :=
    a.trans ((wrapper_eq h).trans x.symm)
  have ptr : (loanBefore kind .keccak u).reg 10#5 = (loanBefore kind .keccak v).reg 10#5 :=
    b.trans (by rw [wrapper_eq h]; exact y.symm)
  have dst : (loanBefore kind .keccak u).reg 11#5 = (loanBefore kind .keccak v).reg 11#5 :=
    c.trans (h.output.trans z.symm)
  simp only [callMemory, Crypto.Keccak256.RISCV64.frameBase, sp, ptr, dst]

theorem transfer (same : SameHashPublic u v) (live : KeccakBytes kind u v)
    (n : (v.reg 11).toNat ≤ 304)
    (a : KeccakAccess (keccak kind) u (loanBefore kind .keccak u) authority) :
    KeccakAccess (keccak kind) v (loanBefore kind .keccak v) authority := by
  obtain ⟨x,_,_,k,_⟩ := loan_regs kind .keccak u
  obtain ⟨y,_,_,l,pc⟩ := loan_regs kind .keccak v
  have sp : (loanBefore kind .keccak v).reg 2#5 = (loanBefore kind .keccak u).reg 2#5 :=
    y.trans ((wrapper_eq same).symm.trans x.symm)
  have link : (loanBefore kind .keccak v).reg 1#5 = (loanBefore kind .keccak u).reg 1#5 :=
    l.trans k.symm
  refine ⟨?_, a.executable, a.codeAligned, ?_, ?_, ?_, ?_, pc, ?_⟩
  · rw [← areas_eq kind same]
    have g := a.memory
    exact ⟨message_valid _ n, g.sizeFits, g.extent, g.inputValid, g.digestValid, g.frameValid,
      g.imageValid, g.inputAligned, g.digestAligned, g.digestInput, g.digestFrame, g.digestImage,
      g.frameInput, g.frameImage, g.inputRead, g.frameRead, g.imageRead, g.frameWrite, g.digestWrite⟩
  · intro j within
    have fit : byteLength instructions < 0x620 := by decide +kernel
    change UInt8.ofBitVec (v.mem.read8 _) = _
    rw [live j (by omega)]
    exact a.code j within
  · intro i
    rw [← a.constants i]
    apply read64_of_bytes
    intro j
    rw [loan_memory, loan_memory, keccak_table_address]
    have count : i.val < 24 := i.isLt
    have byte := j.isLt
    exact live _ (by omega)
  · rw [Crypto.Keccak256.RISCV64.frameBase, sp]; exact a.stackAligned
  · rw [sp]; exact a.stackCapacity
  · rw [link]; exact a.linkAligned

theorem outer_transfer (same : SameHashPublic u v)
    (h : OuterRaw kind u (keccakFootprintFor (keccak kind) (loanBefore kind .keccak u))) :
    OuterRaw kind v (keccakFootprintFor (keccak kind) (loanBefore kind .keccak v)) := by
  have eq : wrapperStack v = wrapperStack u := by rw [wrapperStack, wrapperStack, wrapper_eq same]
  unfold keccakFootprintFor
  rw [← areas_eq kind same]
  exact ⟨h.codeStack, h.codeOutput, by rw [eq]; exact h.wrapperStackApart,
    by rw [eq]; exact h.wrapperOutputApart⟩

end HashCall

end Discv5.ENRDecode.RISCV64
