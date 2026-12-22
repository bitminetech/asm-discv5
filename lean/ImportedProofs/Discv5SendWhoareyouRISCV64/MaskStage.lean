import ImportedProofs.Discv5SendWhoareyouRISCV64.Children
import ImportedProofs.Discv5SendWhoareyouRISCV64.UserWrapper
import ImportedProofs.Discv5SendWhoareyouReference

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR Crypto.AES128CTR.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.ChaCha20 (atByte)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open EthLibPacket.Networking.Discv5 (maskingKey)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem challengeCounter (s : CPU) (challenge : Challenge)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 11#5) i.val) = challenge.iv[i].toBitVec) :
    (readCounter s.mem (s.reg 11#5)).block = challenge.iv := by
  rw [readCounter_block]
  apply Vector.ext
  intro i hi
  have byte := encoded ⟨i, hi⟩
  simp only [Vector.getElem_ofFn]
  exact UInt8.toBitVec_inj.mp (by simpa only [atByte, UInt8.toBitVec_ofBitVec] using byte)

theorem ctr_resumes (binary : Binary) (base : Addr) (s : CPU) :
    (Callee.ctr.enter binary base s).pc = wrapperPC (Callee.ctr.target binary base) 0 ∧
    (Callee.ctr.enter binary base s).reg 1#5 = Callee.ctr.resume base := by
  refine ⟨by simp [Callee.enter, wrapperPC, ctrOffset], ?_⟩
  change (s.put 1#5 (Callee.ctr.resume base)).reg 1#5 = _
  simp [reg_put]

def maskInput (challenge : Challenge) : ByteArray :=
  ⟨challenge.headerBytes.toArray⟩

structure MaskEncoding (s : CPU) (challenge : Challenge) : Prop where
  count : wrapperInputCount s = 47#64
  capacity : wrapperOutputCapacity s = 72#64
  key : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = (maskingKey challenge.peer)[i].toBitVec
  counter : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 11#5) i.val) = challenge.iv[i].toBitVec
  input : ∀ (i : Nat) (hi : i < (maskInput challenge).size),
    s.mem.read8 (atByte (wrapperSource s) i) = (maskInput challenge)[i].toBitVec

theorem MaskEncoding.room {s : CPU} {challenge : Challenge} (h : MaskEncoding s challenge) :
    24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat := by
  rw [h.count, h.capacity]
  decide

theorem MaskEncoding.length {s : CPU} {challenge : Challenge} (h : MaskEncoding s challenge) :
    (maskInput challenge).size = (wrapperInputCount s).toNat := by
  change challenge.headerBytes.toArray.size = (wrapperInputCount s).toNat
  rw [List.size_toArray, header_size, h.count]
  rfl

theorem mask_encoding_of_buffers {s : CPU} {challenge : Challenge} {work peer : Addr}
    (keyAddress : s.reg 10#5 = peer)
    (ivAddress : s.reg 11#5 = peer + 72#64)
    (inputAddress : s.reg 12#5 = work)
    (outputAddress : s.reg 13#5 = work + 80#64)
    (count : s.mem.read64 (work + 16#64) = 47#64)
    (capacity : s.mem.read64 (work + 80#64) = 72#64)
    (offset : s.mem.read64 (work + 8#64) = 24#64)
    (key : ∀ i : Fin 16, s.mem.read8 (atByte peer i.val) = (maskingKey challenge.peer)[i].toBitVec)
    (iv : ∀ i : Fin 16, s.mem.read8 (atByte (peer + 72#64) i.val) = challenge.iv[i].toBitVec)
    (bytes : ∀ (i : Nat) (hi : i < (maskInput challenge).size),
      s.mem.read8 (atByte (work + 24#64) i) = (maskInput challenge)[i].toBitVec) :
    MaskEncoding s challenge := by
  constructor
  · simpa only [wrapperInputCount, inputAddress] using count
  · simpa only [wrapperOutputCapacity, outputAddress] using capacity
  · simpa only [keyAddress] using key
  · simpa only [ivAddress] using iv
  · simpa only [wrapperSource, inputAddress, offset, BitVec.add_comm (24#64) work] using bytes

theorem mask_public_trace {base : Addr} {s t : CPU} {a b : Challenge}
    (visible : WrapperPublic s t)
    (atEntry : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0)
    (first : MaskEncoding s a) (second : MaskEncoding t b)
    (firstAccess : WrapperSuccessAccess s (maskingKey a.peer))
    (secondAccess : WrapperSuccessAccess t (maskingKey b.peer)) :
    wrapperSuccessEvents s = wrapperSuccessEvents t :=
  wrapper_success_public_trace base visible atEntry aligned first.room _ _ _ _
    first.length second.length first.key second.key first.input second.input firstAccess secondAccess

private def fixedVirtualMemory (P : Addr → Prop) : MemorySchedule P where
  advance _ s := s.mem
  preserves _ _ _ _ := rfl

private theorem fixed_ctr_schedule {P : Addr → Prop} {base : Addr} {s out : CPU}
    {events : List (List Access)} (run : CtrNativeRun base s events out) (tick : Nat) :
    CtrScheduledRun base (fixedVirtualMemory P) tick s events out := by
  induction run generalizing tick with
  | nil => exact .nil _ _
  | step fetched grants _ ih => exact .step fetched grants (ih (tick + 1))

private theorem mask_fetch_grant {base : Addr} {s : CPU} (code : CtrUserFetchGrants base s)
    (r : CtrRoutine) (pc : Addr) (op : Crypto.AES128CTR.RISCV64.Op)
    (decoded : r.decode (pc - r.address base).toNat = some op) : s.mem.canExec pc 4 = true := by
  have positive := ctr_decoded_width decoded
  have fits := r.decode_extent decoded
  let offset := (pc - r.address base).toNat
  have address : pc = r.address base + BitVec.ofNat 64 offset := (address_reconstruct _ _).symm
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i valid
  rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp (code r) _ (by dsimp only [offset] at *; omega)

theorem linked_mask_stage {binary : Binary} {base : Addr} {s initial : CPU}
    {layout : TranslatedMemory} {before child entered : RegisterMachine}
    (linked : LinkedCall binary base .ctr s layout before child)
    {inputExtent outputExtent : Nat} {challenge : Challenge}
    {ordinary : Addr → Prop}
    (platform : PeerPlatform layout ordinary entered initial)
    (system : SystemRegistersAgree entered child)
    (rights : SamePermission initial (Callee.ctr.enter binary base s))
    (metadata : RAMFrame ordinary entered child)
    (peers : List (Option (PeerWrite layout ordinary)))
    (entry :
      let target := Callee.ctr.target binary base
      let cpu := Callee.ctr.enter binary base s
      WrapperCallRegions target cpu inputExtent outputExtent ∧
      target.toNat % 2 = 0 ∧ (Callee.ctr.resume base).toNat % 2 = 0 ∧
      MaskEncoding cpu challenge ∧
      CtrCodeLoaded target cpu.mem ∧ CodeExecutable target cpu ∧ CtrLiteralsLoaded target cpu.mem ∧
      (∀ a, codeBytes target a → layout.observed a) ∧
      CtrUserFetchGrants target cpu ∧ peers.length = (wrapperSuccessEvents cpu).length) :
    ∃ final asts out,
      let cpu := Callee.ctr.enter binary base s
      ObservedPath layout ordinary initial child peers asts final (wrapperSuccessEvents cpu) ∧
      VirtualState layout final out ∧ SystemRegistersAgree child final ∧
      RAMFrame ordinary child final ∧ SamePermission initial out ∧
      out.pc = Callee.ctr.resume base ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = cpu.reg r) ∧
      out.reg 2#5 = cpu.reg 2#5 ∧ out.reg 10#5 = 0#64 ∧
      (∀ p, layout.observed p → OutsideWrapperIO cpu p → 104 ≤ (p - savedBase cpu).toNat →
        (maskInput challenge).size ≤ (p - wrapperTarget cpu).toNat → out.mem.cells p = cpu.mem.cells p) ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = cpu.reg (frameSlot i.val).register) ∧
      (∀ (i : Nat) (hi : i < challenge.maskedHeader.size), layout.observed (atByte (wrapperTarget cpu) i) →
        out.mem.read8 (atByte (wrapperTarget cpu) i) = challenge.maskedHeader[i].toBitVec) := by
  let cpu := Callee.ctr.enter binary base s
  obtain ⟨regions, aligned, link, encoding, code, executable, literals, held, fetches, ticks⟩ := entry
  obtain ⟨atEntry, linkValue⟩ := ctr_resumes binary base s
  have linkEven : (cpu.reg 1#5).toNat % 2 = 0 := by simpa only [cpu, linkValue] using link
  have access := wrapper_success_access_of_regions _ cpu regions (maskingKey challenge.peer)
    atEntry aligned encoding.room encoding.key literals
  obtain ⟨native, _, result⟩ := wrapper_success_replay_of_regions _ cpu (maskingKey challenge.peer)
    (maskInput challenge) regions.entry regions.expand regions.capacity regions.outputWrite
    atEntry aligned linkEven encoding.room encoding.length encoding.key encoding.input access
    regions.xor code executable
  have initialFetch : CtrUserFetchGrants (Callee.ctr.target binary base) initial := by
    intro r
    exact (ctr_same_exec rights _ _).symm.trans (fetches r)
  obtain ⟨final, asts, ran, view, stable, frame, _, rightsOut⟩ :=
    ctr_schedule_in_user_mode (fixed_ctr_schedule (P := layout.observed) native 0)
      code held (fun _ _ _ => rfl) (mask_fetch_grant initialFetch) (fun _ h => h)
      platform linked.afterView system rights metadata peers ticks
  let out := executeCtrSuccess cpu
  have counter := challengeCounter cpu challenge encoding.counter
  refine ⟨final, asts, out, ran, view, stable, frame, rightsOut, result.link.trans linkValue,
    native.keeps_platform_register code, result.stack, result.status, ?_, result.registers, ?_⟩
  · intro p _ io saved target
    exact result.memory p io saved target
  · intro i inside _
    have within : i < (maskInput challenge).size := by
      have h := inside
      rw [Challenge.maskedHeader, Crypto.Reference.aes128CtrXor_size] at h
      exact h
    have byte := result.payload i within
    dsimp only at byte
    rw [counter] at byte
    exact byte

end Discv5.SendWhoareyou.RISCV64
