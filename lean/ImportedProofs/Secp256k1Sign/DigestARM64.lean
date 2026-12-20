import ImportedProofs.Secp256k1Sign.CopiesARM64
import Proofs.Discv5IDVerifyARM64DigestRun

namespace Discv5.IDSign.ARM64
open Discv5.IDVerify.ARM64 (FetchedTrace BoundedTrace hashSetup hashCode hash_setup_effect
  hash_setup_platform rawInput_octets hashMemoryAccess readVector readVector_octets)
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000


open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned stackRegion_slice regionSlice
  regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open AES128GHASH.RV64 (octets)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 12000

abbrev Hash := Discv5.Hash.ARM64.Entry

def hashStack (s : State) : Region := ⟨s.sp - 1136#64, 848⟩
def hashBuffer (s : State) : Region := ⟨s.sp - 288#64, 155⟩
def digestBuffer (s : State) : Region := ⟨s.sp - 288#64 + 160#64, 32⟩

structure DigestLinked (layout : LinkLayout) (s : State) : Prop where
  entry : (Discv5.Hash.ARM64.program (hashAddress s.pc) (hashCalls layout)).CodeLoaded s.mem
  wrapperSeparate : (stack s).Disjoint (hashCodeRegion s)
  sha : (Crypto.ARM64.Imported.program (hashShaAddress layout s.pc)).CodeLoaded s.mem
  shaSeparate : (stack s).Disjoint (callerImage (hashShaAddress layout s.pc))
  keccak : (Crypto.Keccak256.ARM64.program (hashKeccakAddress layout s.pc)).CodeLoaded s.mem
  keccakGrant : Readable s.mem (Discv5.Hash.ARM64.keccakImage (hashKeccakAddress layout s.pc))
  keccakSeparate : (stack s).Disjoint (Discv5.Hash.ARM64.keccakImage (hashKeccakAddress layout s.pc))
  keccakWrapper : (Discv5.Hash.ARM64.keccakImage (hashKeccakAddress layout s.pc)).Disjoint
    (hashCodeRegion s)
  keccakConstants : ∀ i : Fin EthLib.Cryptography.Hash.Keccak.ROUNDS,
    s.mem.read64 (Crypto.Keccak256.wordAddress (hashKeccakAddress layout s.pc + 0x5c0#64) i.val) =
      EthLib.Cryptography.Hash.Keccak.RC[i].toBitVec

def hashChild (layout : LinkLayout) (initial s : State) : State :=
  Call.child layout initial.pc .digest (hashSetup s)

structure HashRegisters (initial child : State) : Prop where
  pc : child.pc = hashAddress initial.pc
  stack : child.sp = initial.sp - 288#64
  source : child.readReg64 .x0 = (hashBuffer initial).base
  count : Discv5.Hash.ARM64.count child = 155
  destination : Discv5.Hash.ARM64.digestAddress child = (digestBuffer initial).base
  selector : Discv5.Hash.ARM64.selector child = 0
  link : child.readReg64 .lr = initial.pc + 0x7c#64
  status : child.status = .Running

private theorem hash_child_registers {layout : LinkLayout} {initial s : State}
    (body : Body initial s) (pc : s.pc = initial.pc + 0x68#64) :
    HashRegisters initial (hashChild layout initial s) := by
  refine ⟨rfl, body.sp, body.sp, rfl, ?_, rfl, ?_, body.live⟩
  · change s.sp + 160#64 = _
    rw [body.sp]
    rfl
  · change s.pc + 16#64 + 4#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

private theorem hash_child_body {layout : LinkLayout} {initial s : State}
    (body : Body initial s) : Body initial (hashChild layout initial s) :=
  ⟨body.live, body.sp, body.key, body.challenge, body.ephemeral,
    body.destination, body.output, body.savedCells, body.exterior, body.permissions, body.readable,
    (body.platform.trans (hash_setup_platform s)).trans (call_platform layout initial.pc .digest (hashSetup s))⟩

theorem hashStack_slice (s : State) : hashStack s = regionSlice (stack s) 1184 848 := by
  have region := (stackRegion_slice s.sp 2320 1184 1136 (by decide +kernel)).symm
  have address := congrArg Region.base region
  change s.sp - 1136#64 = (regionSlice (stack s) 1184 848).base at address
  exact congrArg (fun p : BitVec 64 => (⟨p, 848⟩ : Region)) address

theorem hash_stack_start {initial child : State} (registers : HashRegisters initial child) :
    Discv5.Hash.ARM64.stackOwned child = hashStack initial := by
  unfold Discv5.Hash.ARM64.stackOwned hashStack
  rw [registers.stack, BitVec.sub_sub]
  rfl

private theorem relativeDelta (base offset site : BitVec 64) :
    base + offset - (base + site) = offset - site := by
  have recombine : (offset - site) + (base + site) = base + offset := by
    rw [show (offset - site) + (base + site) = base + (offset - site + site) by ac_rfl]
    rw [BitVec.sub_add_cancel]
  rw [← recombine, BitVec.add_sub_cancel]

private theorem digestRelocations (layout : LinkLayout) (base : BitVec 64) :
    Discv5.Hash.ARM64.DigestRelocations (hashAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) := by
  obtain ⟨_, sha, keccak⟩ := hash_links layout
  have shaDelta : hashShaAddress layout base - (hashAddress base + 88#64) =
      hashShaOffset layout - 88#64 := by
    unfold hashShaAddress
    exact relativeDelta _ _ _
  have keccakDelta : hashKeccakAddress layout base - (hashAddress base + 96#64) =
      hashShaOffset layout + 896#64 - 96#64 := by
    unfold hashKeccakAddress hashShaAddress
    rw [BitVec.add_assoc]
    exact relativeDelta _ _ _
  exact ⟨shaDelta.symm ▸ sha, keccakDelta.symm ▸ keccak⟩

private theorem hashCodeLoaded {base : BitVec 64} {calls : Discv5.Hash.ARM64.CallWords} {m n : Memory}
    (loaded : (Discv5.Hash.ARM64.program base calls).CodeLoaded m)
    (same : CellsOnRange n m base 132) : (Discv5.Hash.ARM64.program base calls).CodeLoaded n := by
  apply Discv5.Hash.ARM64.native_image_preserved loaded
  intro i hi
  exact same i (Discv5.Hash.ARM64.wrapper_bytes base calls ▸ hi)

theorem prepareHash {layout : LinkLayout} {initial s : State} (entry : CallerEntry layout initial)
    (body : Body initial s) (pc : s.pc = initial.pc + 0x68#64) :
    BoundedTrace (program initial.pc layout) s (hashChild layout initial s) 5 (prefixScope layout initial) ∧
      HashRegisters initial (hashChild layout initial s) ∧ Body initial (hashChild layout initial s) ∧
      FetchedTrace (program initial.pc layout) s (Crypto.HMACSHA256.ARM64.decodedEvents hashCode s ++
        [instructionObservation (Call.digest.instruction layout) (hashSetup s)]) (hashChild layout initial s) := by
  have atCall : (hashSetup s).pc = initial.pc + 0x78#64 := by
    change s.pc + 16#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have loaded := entry.wrapperPreserved (body.outside entry)
  have ready : (runDecoded hashCode s).status = .Running := by
    rw [hash_setup_effect]
    exact body.live
  have before := fragment_bound (decoded layout).2.2.2.2.1 pc loaded ready
    (scope := prefixScope layout initial) (fun _ h => .inl (.inl h))
    (fun e h item present j hj => .inl (free_decoded hashCode s
      (by decide +kernel) e h item present j hj))
  rw [hash_setup_effect] at before
  have branchFetch : ∀ j < 4,
      (prefixScope layout initial).protected ((hashSetup s).pc + BitVec.ofNat 64 j) := by
    rw [atCall]
    exact entry.wrapperFetch 0x78 (by decide)
  have jump := call_bound (layout := layout) .digest atCall loaded body.live branchFetch
  have physical := fragment_trace (decoded layout).2.2.2.2.1 pc loaded ready
  rw [hash_setup_effect] at physical
  exact ⟨before.append jump, hash_child_registers body pc, hash_child_body body,
    physical.append (call_trace .digest atCall loaded body.live)⟩

theorem digestWindow (s : State) : digestBuffer s = regionSlice (stack s) 2192 32 := by
  have addr (p : BitVec 64) : p - 288#64 + 160#64 = p - 2320#64 + 2192#64 := by bv_omega
  exact congrArg (fun p : BitVec 64 => (⟨p, 32⟩ : Region)) (addr s.sp)

private theorem sourceWindow (s : State) : hashBuffer s = regionSlice (stack s) 2032 155 := by
  have addr (p : BitVec 64) : p - 288#64 = p - 2320#64 + 2032#64 := by bv_omega
  exact congrArg (fun p : BitVec 64 => (⟨p, 155⟩ : Region)) (addr s.sp)

private theorem codeOn {initial child : State} (body : Body initial child)
    {layout : LinkLayout} (entry : CallerEntry layout initial) {r : Region}
    (valid : r.Valid) (separate : (stack initial).Disjoint r) :
    CellsOnRange child.mem initial.mem r.base r.bytes := by
  intro i hi
  apply body.outside entry
  intro inStack
  exact separate _ ⟨inStack, caller_region_contains_offset r valid i hi⟩

private theorem loadedCodePreserved {initial child : State} (body : Body initial child)
    {layout : LinkLayout} (entry : CallerEntry layout initial) {r : Region} {p : Program}
    (loaded : p.CodeLoaded initial.mem) (base : p.base = r.base) (fit : p.code.length ≤ r.bytes)
    (valid : r.Valid) (separate : (stack initial).Disjoint r) :
    p.CodeLoaded child.mem := by
  apply Discv5.Hash.ARM64.native_image_preserved loaded
  intro i hi
  rw [base]
  exact codeOn body entry valid separate i (hi.trans_le fit)

private theorem hashValid {layout : LinkLayout} {initial : State} (images : DigestLinked layout initial) :
    (hashCodeRegion initial).Valid := by
  obtain ⟨_, loaded, _⟩ := codeLoaded_iff.mp images.entry
  rw [Discv5.Hash.ARM64.wrapper_bytes] at loaded
  exact loaded

private theorem shaSize (base : BitVec 64) : (Crypto.ARM64.Imported.program base).code.length = 896 := by
  change (Crypto.ARM64.Imported.program 0#64).code.length = 896
  decide +kernel

private theorem keccakSize (base : BitVec 64) : (Crypto.Keccak256.ARM64.program base).code.length = 0x5bc := by
  change (Crypto.Keccak256.ARM64.program 0#64).code.length = 0x5bc
  decide +kernel

private theorem shaValid {layout : LinkLayout} {initial : State} (images : DigestLinked layout initial) :
    (callerImage (hashShaAddress layout initial.pc)).Valid := by
  obtain ⟨_, loaded, _⟩ := codeLoaded_iff.mp images.sha
  rw [shaSize] at loaded
  exact loaded

private theorem return_distance (p : BitVec 64) :
    p - 4144#64 + 76#64 - (p - 4720#64) = 652#64 := by bv_omega

private theorem copy_distance (p : BitVec 64) :
    p - 4720#64 - (p - 4144#64 + 72#64) = -648#64 := by bv_omega

private theorem within_link (base : BitVec 64) : ¬ Within (copyAddress base) 48 (hashAddress base + 76#64) := by
  rintro ⟨i, bound, position⟩
  have distance := congrArg (fun p => p - copyAddress base) position
  change hashAddress base + 76#64 - copyAddress base =
    copyAddress base + BitVec.ofNat 64 i - copyAddress base at distance
  have delta : hashAddress base + 76#64 - copyAddress base = 652#64 := by
    exact return_distance base
  rw [delta, address_delta] at distance
  have value := congrArg BitVec.toNat distance
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at value
  change 652 = i at value
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem hashEntry {layout : LinkLayout} {initial child : State} (entry : CallerEntry layout initial)
    (images : DigestLinked layout initial) (body : Body initial child)
    (regs : HashRegisters initial child) :
    Discv5.Hash.ARM64.Entry (hashAddress initial.pc) (copyAddress initial.pc)
      (hashShaAddress layout initial.pc) (hashKeccakAddress layout initial.pc) (hashCalls layout) child := by
  have valid := entry.stackGrant.toReadable.valid
  have stackSliced : Discv5.Hash.ARM64.stackOwned child = regionSlice (stack initial) 1184 848 :=
    (hash_stack_start regs).trans (hashStack_slice initial)
  have stackInside (p : BitVec 64) (hp : (Discv5.Hash.ARM64.stackOwned child).Contains p) :
      (stack initial).Contains p :=
    regionSlice_inside _ 1184 848 valid (by change 1184 + 848 ≤ 2320; decide) p (stackSliced ▸ hp)
  have stackReads p hp := body.readable p 1 (entry.stackGrant.bytes p (stackInside p hp))
  have childStack : 848 ≤ child.sp.toNat := by
    rw [regs.stack, BitVec.toNat_sub]
    have fits := initial.sp.isLt
    have enough := entry.stackSize
    change 848 ≤ (2 ^ 64 - 288 + initial.sp.toNat) % 2 ^ 64
    have carry : 2 ^ 64 - 288 + initial.sp.toNat = 2 ^ 64 + (initial.sp.toNat - 288) := by omega
    rw [carry, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have aligned : child.spAligned = true := by
    change (child.sp &&& 15#64 == 0#64) = true
    rw [regs.stack]
    exact beq_iff_eq.mpr (mask_aligned _ (stackRegion_aligned initial.sp 288 entry.alignment (by decide)
      (Nat.le_trans (by decide : 288 ≤ 2320) entry.stackSize)))
  have source : Discv5.Hash.ARM64.sourceRegion child = regionSlice (stack initial) 2032 155 := by
    unfold Discv5.Hash.ARM64.sourceRegion
    rw [regs.source, regs.count]
    exact sourceWindow initial
  have sourceValid : (Discv5.Hash.ARM64.sourceRegion child).Valid := by
    rw [source]
    exact regionSlice_valid _ 2032 155 valid (by change 2032 + 155 ≤ 2320; decide)
  have sourceRead : child.mem.canRead (child.readReg64 .x0) (Discv5.Hash.ARM64.count child) = true := by
    rw [regs.source, regs.count]
    apply body.readable
    have grant := caller_region_read initial.mem (stack initial) valid entry.stackGrant.bytes
      2032 155 (by change 2032 + 155 ≤ 2320; decide)
    change initial.mem.canRead (regionSlice (stack initial) 2032 155).base 155 = true at grant
    rwa [sourceWindow]
  have sourceApart : (Discv5.Hash.ARM64.sourceRegion child).Disjoint
      (Discv5.Hash.ARM64.stackOwned child) := by
    rw [source, stackSliced]
    intro p hit
    exact regionSlices_disjoint _ 1184 848 2032 155 valid
      (by decide) (by change 2032 + 155 ≤ 2320; decide) p hit.symm
  have copyReloc : decode (hashCalls layout).copy = some
      (.bl (copyAddress initial.pc - (hashAddress initial.pc + 72#64))) := by
    have same : copyAddress initial.pc - (hashAddress initial.pc + 72#64) = -648#64 := by
      exact copy_distance initial.pc
    rw [same]
    exact (hash_links layout).1
  have returnAligned : (hashAddress initial.pc + 76#64).toNat % 4 = 0 := by
    have a := (codeLoaded_iff.mp images.entry).1
    change (hashAddress initial.pc).toNat % 4 = 0 at a
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, a]
    decide
  have loaded := hashCodeLoaded images.entry (codeOn body entry (hashValid images) images.wrapperSeparate)
  have raw : Discv5.Hash.ARM64.RawCopyEntry (hashAddress initial.pc) (copyAddress initial.pc)
      (hashCalls layout) child := by
    refine ⟨⟨childStack, aligned, fun p hp => memoryCanWrite body.permissions
      (entry.stackGrant.writes p (stackInside p hp))⟩,
      regs.pc, regs.status, ?_, sourceValid, sourceRead, sourceApart, entry.copyValid, ?_,
      copyCodeLoaded entry (body.outside entry), loaded, copyReloc, returnAligned, within_link _⟩
    · rw [regs.count]
      decide
    · exact fun p hit => entry.copySeparate p ⟨stackInside p hit.2, hit.1⟩
  have digest : Discv5.Hash.ARM64.digestRegion child = regionSlice (stack initial) 2192 32 := by
    unfold Discv5.Hash.ARM64.digestRegion
    rw [regs.destination]
    exact digestWindow initial
  have digestValid : (Discv5.Hash.ARM64.digestRegion child).Valid := by
    rw [digest]
    exact regionSlice_valid _ 2192 32 valid (by change 2192 + 32 ≤ 2320; decide)
  have digestInside p hp : (stack initial).Contains p :=
    regionSlice_inside _ 2192 32 valid (by change 2192 + 32 ≤ 2320; decide) p (digest ▸ hp)
  have digestAligned : (Discv5.Hash.ARM64.digestAddress child).toNat % 8 = 0 := by
    rw [regs.destination]
    change ((initial.sp - 288#64) + 160#64).toNat % 8 = 0
    have stackAlign := stackRegion_aligned initial.sp 288 entry.alignment (by decide)
      (Nat.le_trans (by decide : 288 ≤ 2320) entry.stackSize)
    have reduced := congrArg (fun n : Nat => n % 8) stackAlign
    change ((initial.sp - 288#64).toNat % 16) % 8 = 0 at reduced
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] at reduced
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, reduced]
    decide
  have digestSeparate : (Discv5.Hash.ARM64.digestRegion child).Disjoint
      (Discv5.Hash.ARM64.stackOwned child) := by
    rw [digest, stackSliced]
    intro p hit
    exact regionSlices_disjoint _ 1184 848 2192 32 valid
      (by decide) (by change 2192 + 32 ≤ 2320; decide) p hit.symm
  have digestWrite p hp := memoryCanWrite body.permissions (entry.stackGrant.writes p (digestInside p hp))
  have shaLoaded := loadedCodePreserved body entry images.sha rfl (by rw [shaSize]; exact Nat.le_refl 896)
    (shaValid images) images.shaSeparate
  have sha : Discv5.Hash.ARM64.ShaResources (hashShaAddress layout initial.pc) child :=
    ⟨stackReads, digestValid, digestAligned, digestSeparate,
      fun p hit => images.shaSeparate p ⟨digestInside p hit.1, hit.2⟩,
      digestWrite, shaValid images, fun p hit => images.shaSeparate p ⟨stackInside p hit.2, hit.1⟩,
      shaLoaded⟩
  have keccakLoaded := loadedCodePreserved body entry images.keccak rfl (by rw [keccakSize]; change 0x5bc ≤ 0x5c0 + 8 * 24; decide)
    images.keccakGrant.valid images.keccakSeparate
  have keccak : Discv5.Hash.ARM64.KeccakResources (hashKeccakAddress layout initial.pc) child := by
    refine ⟨stackReads, digestValid, digestAligned, digestSeparate,
      fun p hit => images.keccakSeparate p ⟨digestInside p hit.1, hit.2⟩,
      digestWrite, images.keccakGrant.valid, fun p hit => images.keccakSeparate p ⟨stackInside p hit.2, hit.1⟩,
      fun p hp => body.readable p 1 (images.keccakGrant.bytes p hp), keccakLoaded, ?_⟩
    intro i
    rw [← images.keccakConstants i]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply body.outside entry
    intro onStack
    have p := caller_region_contains_offset _ images.keccakGrant.valid (0x5c0 + 8 * i.val + j.val)
      (by change 0x5c0 + 8 * i.val + j.val < 0x5c0 + 8 * 24; have ii : i.val < 24 := i.isLt; have := j.isLt; omega)
    exact images.keccakSeparate _ ⟨onStack, by
      simpa only [Crypto.Keccak256.wordAddress, BitVec.ofNat_add, BitVec.add_assoc] using p⟩
  exact ⟨raw, fun _ => sha, keccak, digestRelocations layout initial.pc, images.keccakWrapper,
    (fun p hit => images.wrapperSeparate p ⟨stackInside p hit.2, hit.1⟩),
    fun p hit => images.wrapperSeparate p ⟨digestInside p hit.1, hit.2⟩⟩

end Discv5.IDSign.ARM64
