import ImportedProofs.Discv5PacketEncode.LinuxSeal.MaskBytes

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

/-- All values accessed by the public-execution lemma at the masking entry.
    Only pointer registers and descriptor sizes are compared between runs. -/
structure MaskEntry (base link : Addr) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i : Input) (a : Authdata) (s : CPU) : Prop where
  site : MaskSite l f link s
  pc : s.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  capacity : wrapperOutputCapacity s = 520#64
  offset : s.mem.read64 (s.reg 12#5 + 8#64) = 24#64
  count : (wrapperInputCount s).toNat = (plainList i a).bytes.size
  fits : (plainList i a).bytes.size ≤ 496
  key : ∀ j : Fin 16, s.mem.read8 (atByte (s.reg 10#5) j.val) = (maskingKey i.destination)[j].toBitVec
  payload : ∀ j (fit : j < (plainList i a).bytes.size),
    s.mem.read8 (atByte (wrapperSource s) j) = (plainList i a).bytes[j].toBitVec
  access : WrapperSuccessAccess s (maskingKey i.destination)

theorem MaskEntry.room (entry : MaskEntry base link l f i a s) :
    24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat := by
  rw [entry.count,entry.capacity]
  change 24 + (plainList i a).bytes.size ≤ 520
  have := entry.fits
  omega

def maskBound : Nat := 55 + expandBudget + (79 + (344 + encrypt4Budget) * 8)

theorem MaskEntry.bound (entry : MaskEntry base link l f i a s)
    (limit : (wrapperSuccessEvents s).length ≤ 55 + expandBudget + wrapperXorBudget s) :
    (wrapperSuccessEvents s).length ≤ maskBound := by
  have setup := wrapper_ready_effect base s (maskingKey i.destination) entry.pc
    entry.aligned entry.room entry.access.setup entry.key
  have helper := ctr_xor_entry_effect _ (wrapperReady s) setup.pc entry.access.helper.counter
  have count : ctrRemaining (ctrXorStart (wrapperReady s)) ≤ 496 :=
    (congrArg BitVec.toNat (helper.count.trans setup.count)).le.trans
      (entry.count.le.trans entry.fits)
  unfold maskBound
  apply limit.trans
  unfold wrapperXorBudget ctrBatches
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _

structure MaskTrace (base link : Addr) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i : Input) (a : Authdata) (events : List (List Access)) : Prop where
  run : ∃ s : CPU, MaskEntry base link l f i a s ∧ events = wrapperSuccessEvents s

theorem MaskTrace.public_events {left right : List (List Access)}
    (one : MaskTrace base link l f i a left) (two : MaskTrace base link l f j b right)
    (header : (plainHeader i a).size = (plainHeader j b).size) :
    left = right := by
  obtain ⟨s,x,rfl⟩ := one.run
  obtain ⟨t,y,rfl⟩ := two.run
  have count : (wrapperInputCount s).toNat = (wrapperInputCount t).toNat :=
    x.count.trans (header.trans y.count.symm)
  have same : WrapperPublic s t := by
    refine ⟨⟨x.pc.trans y.pc.symm,?_⟩,x.capacity.trans y.capacity.symm,
      BitVec.eq_of_toNat_eq count,x.offset.trans y.offset.symm⟩
    intro r h
    simp only [wrapperPublicRegisters,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact x.site.stack.trans y.site.stack.symm
    · exact x.site.arg0.trans y.site.arg0.symm
    · exact x.site.arg1.trans y.site.arg1.symm
    · exact x.site.arg2.trans y.site.arg2.symm
    · exact x.site.arg3.trans y.site.arg3.symm
  exact wrapper_success_public_trace _ same x.pc x.aligned x.room
    _ _ _ _ x.count.symm y.count.symm x.key y.key x.payload y.payload x.access y.access

end Discv5.PacketSeal.RISCV64
