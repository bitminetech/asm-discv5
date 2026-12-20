import ImportedProofs.Secp256k1Sign.ThroughHashX86_64

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (digestSetup digest_setup_effect copySetup copy_setup_effect read8_to_octets)
open Discv5.IDVerify.X86_64 (narrowEnvironment)


open X86
open Crypto.X86_64 (Environment)
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (DataGrants move move_effect)
open Crypto.Baseline (Region)
open Discv5.Hash.X86_64
  (Entry WrapperRegions scope originalInput writableStack digestOutput callerLink wrapperBytes shaBytes keccakBytes)

structure DigestCallState (base : Val) (initial child : Cpu) : Prop where
  stack : child.regs.get .rsp = initial.regs.get .rsp - 256#64
  source : child.regs.get .rdi = initial.regs.get .rsp - 248#64
  output : child.regs.get .rdx = initial.regs.get .rsp - 248#64 + 160#64
  count : child.regs.get .rsi = 155#64
  sha : child.regs.get .rcx = 0#64
  live : child.ms = none
  forward : child.flags.df = false
  link : child.mem.readSize .q (child.regs.get .rsp) = base + 0x7b#64

set_option maxRecDepth 12000 in
private theorem digest_setup_forward (s : Cpu) (live : s.ms = none) :
    (execute digestSetup s).flags.df = s.flags.df := by
  simp only [digestSetup, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdi .rsp live, step_mov_reg_imm .d .rsi 155 (by exact live),
    step_lea .q .rdx _ (by exact live) rfl]
  simp [step, Cpu.stopped, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, wellFormed2, Operand.isMem, Flags.logic, Flags.fromResult, live]

theorem digest_boundary_after_copies {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {authority : Authority} {tick beforeTick afterTick : Nat}
    {initial previous before : Cpu}
    (past : CopyPrefix env base layout authority tick initial .destination beforeTick previous)
    (last : CopyStage env base layout authority .destination beforeTick afterTick previous before)
    (live : initial.ms = none) :
    DigestCallState base initial (Edge.digest.enter layout base (execute digestSetup before)) := by
  let ready := execute digestSetup before
  let child := Edge.digest.enter layout base ready
  have stack : before.regs.get .rsp = initial.regs.get .rsp - 248#64 :=
    last.result.stack.trans (past.call_stack live)
  have args := digest_setup_effect before last.result.live
  have readySP := (args.retained .rsp (by decide) (by decide) (by decide) (by decide)).trans stack
  refine ⟨?_, ?_, ?_, ?_, ?_, args.live, ?_, ?_⟩
  · change ready.regs.get .rsp - 8#64 = _
    rw [readySP, BitVec.sub_sub]
    rfl
  · change (ready.regs.set .rsp _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), args.source, stack]
  · change (ready.regs.set .rsp _).get .rdx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), args.destination, stack]
  · change (ready.regs.set .rsp _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), args.size]
  · change (ready.regs.set .rsp _).get .rcx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), args.selector]
  · change ready.flags.df = false
    exact (digest_setup_forward before last.result.live).trans
      last.result.forward
  · change (ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) _).readSize .q (ready.regs.get .rsp - 8#64) = _
    rw [Discv5.Bucket.X86_64.read_write_word]
    rfl

def hashLinkRegion (initial : Cpu) : Region :=
  ⟨initial.regs.get .rsp - 256#64, 8⟩

theorem hash_scope_from_arguments {callerBase base sha keccak : Val} {initial child : Cpu}
    (args : DigestCallState callerBase initial child) :
    scope child 155 base sha keccak =
      ⟨fun p => (Region.mk (initial.regs.get .rsp - 248#64) 155).Contains p ∨
        (hashLinkRegion initial).Contains p ∨ (wrapperBytes base).Contains p ∨
        (shaBytes sha).Contains p ∨ (keccakBytes keccak).Contains p,
      fun p => (Region.mk (initial.regs.get .rsp - 256#64 - 904#64) 904).Contains p ∨
        (Region.mk (initial.regs.get .rsp - 248#64 + 160#64) 32).Contains p⟩ := by
  simp only [scope, originalInput, callerLink, hashLinkRegion, writableStack, digestOutput, args.source, args.stack, args.output]

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (wordAddress)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)
open Discv5.Hash.X86_64 (imageLoaded readImage CallRelocation)

structure HashResident (base sha keccak : Val) (shaWord keccakWord : UInt32) (s : Cpu) : Prop where
  wrapper : imageLoaded base s.mem shaWord keccakWord
  shaCode : Crypto.X86_64.ImageLoaded sha s.mem
  keccakCode : Crypto.Keccak256.X86_64.loaded keccak s
  keccakTable : ∀ i : Fin ROUNDS,
    s.mem.readSize .q (wordAddress (keccak + 0x700#64) i.val) = RC[i].toBitVec

def hashResidentByte (base sha keccak p : Val) : Prop :=
  (wrapperBytes base).Contains p ∨ (shaBytes sha).Contains p ∨ (keccakBytes keccak).Contains p

private theorem hash_resident_copied {base sha keccak : Val} {shaWord keccakWord : UInt32} {initial out : Cpu}
    (source : HashResident base sha keccak shaWord keccakWord initial)
    (wrapperValid : (wrapperBytes base).Valid) (shaValid : (shaBytes sha).Valid)
    (keccakValid : (keccakBytes keccak).Valid)
    (same : ∀ p, hashResidentByte base sha keccak p → out.mem.read p = initial.mem.read p) :
    HashResident base sha keccak shaWord keccakWord out := by
  have wrapper {i : Nat} (hi : i < Discv5.Hash.X86_64.extent) : (wrapperBytes base).Contains (base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ wrapperValid _ hi
  have shaImage {i : Nat} (hi : i < Crypto.X86_64.image.size) : (shaBytes sha).Contains (sha + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ shaValid _ hi
  have keccakImage {i : Nat} (hi : i < 1984) : (keccakBytes keccak).Contains (keccak + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ keccakValid _ hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · change readImage base out.mem = _
    rw [← source.wrapper]
    unfold readImage
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [same _ (.inl (wrapper hi))]
  · intro i hi
    rw [same _ (.inr (.inl (shaImage hi)))]
    exact source.shaCode i hi
  · intro i hi
    change UInt8.ofBitVec (out.mem.read (keccak + BitVec.ofNat 64 i)) = _
    have bound : Crypto.Keccak256.byteLength Crypto.Keccak256.X86_64.instructions ≤ 1984 := by decide +kernel
    rw [same _ (.inr (.inr (keccakImage (by omega))))]
    exact source.keccakCode i hi
  · intro i
    rw [← source.keccakTable i]
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    have rounds : i.val < 24 := i.isLt
    apply same
    apply Or.inr
    apply Or.inr
    rw [wordAddress, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← show BitVec.ofNat 64 1792 = 0x700#64 from rfl, ← BitVec.ofNat_add]
    apply keccakImage
    omega

open Crypto.HMACSHA256.X86_64 (savedBase)

theorem hash_bytes_after_copies {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {authority : Authority} {t td tc te tf : Nat}
    {initial domain challenge ephemeral before : Cpu}
    (live : initial.ms = none)
    (first : CopyStage env base layout authority .domain t td initial domain)
    (second : CopyStage env base layout authority .challenge td tc domain challenge)
    (third : CopyStage env base layout authority .ephemeral tc te challenge ephemeral)
    (last : CopyStage env base layout authority .destination te tf ephemeral before)
    (p : Val) (held : outer.protected p)
    (offSaved : 48 ≤ (p - savedBase initial).toNat)
    (offPayload : ∀ i < 155, p ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
    (offLink : ∀ i < 8, p ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i) :
    (Edge.digest.enter layout base (execute digestSetup before)).mem.read p = initial.mem.read p := by
  have frames := copy_window_frames live first second third last
  have unchanged := (frames.original live p held offSaved offPayload offLink).2.2.2.2
  have previous := CopyPrefix.destination (CopyPrefix.ephemeral (CopyPrefix.challenge first) second) third
  have stack := last.result.stack.trans (previous.call_stack live)
  have args := digest_setup_effect before last.result.live
  have stack := (args.retained .rsp (by decide) (by decide) (by decide) (by decide)).trans stack
  change ((execute digestSetup before).mem.writeSize .q _ _).read p = _
  rw [args.memory, stack, Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  · exact unchanged
  · exact offLink

def hashBorrow (base sha keccak : Val) (initial : Cpu) : BorrowScope :=
  ⟨fun p => (Region.mk (initial.regs.get .rsp - 248#64) 155).Contains p ∨
      (hashLinkRegion initial).Contains p ∨ hashResidentByte base sha keccak p,
    fun p => (Region.mk (initial.regs.get .rsp - 256#64 - 904#64) 904).Contains p ∨
      (Region.mk (initial.regs.get .rsp - 248#64 + 160#64) 32).Contains p⟩

structure DigestLoader (outer : BorrowScope) (callee : Authority) (base sha keccak resume : Val)
    (shaWord keccakWord : UInt32) (initial : Cpu) : Prop where
  resident : HashResident base sha keccak shaWord keccakWord initial
  relocated : CallRelocation base sha keccak shaWord keccakWord
  savedApart : ∀ p, hashResidentByte base sha keccak p → 48 ≤ (p - savedBase initial).toNat
  payloadApart : ∀ p, hashResidentByte base sha keccak p →
    ∀ i < 155, p ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i
  linkApart : ∀ p, hashResidentByte base sha keccak p →
    ∀ i < 8, p ≠ (hashLinkRegion initial).base + BitVec.ofNat 64 i
  room : 904 ≤ (hashLinkRegion initial).base.toNat
  aligned : initial.regs.rsp.toNat % 16 = 8
  linkValid : (hashLinkRegion initial).Valid
  inputValid : (Region.mk (initial.regs.get .rsp - 248#64) 155).Valid
  outputValid : (Region.mk (initial.regs.get .rsp - 248#64 + 160#64) 32).Valid
  wrapperValid : (wrapperBytes base).Valid
  shaValid : (shaBytes sha).Valid
  keccakValid : (keccakBytes keccak).Valid
  separate : ∀ p, (hashBorrow base sha keccak initial).exclusive p → ¬(hashBorrow base sha keccak initial).shared p
  distinctWrites : (Region.mk (initial.regs.get .rsp - 256#64 - 904#64) 904).Disjoint
    (Region.mk (initial.regs.get .rsp - 248#64 + 160#64) 32)
  canonicalData : ∀ p, (hashBorrow base sha keccak initial).protected p → canonical p = true
  resumeCanonical : canonical resume = true
  held : ∀ p, (hashBorrow base sha keccak initial).protected p → outer.protected p
  owned : ∀ p, (hashBorrow base sha keccak initial).exclusive p → outer.exclusive p
  readable : ∀ p, (hashBorrow base sha keccak initial).protected p → callee.readable p
  writable : ∀ p, (hashBorrow base sha keccak initial).exclusive p → callee.writable p
  executeWrapper : ∀ p, (wrapperBytes base).Contains p → callee.executable p
  executeSHA : ∀ p, (shaBytes sha).Contains p → callee.executable p
  executeKeccak : ∀ p, (keccakBytes keccak).Contains p → callee.executable p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem digest_loader_entry {outer : BorrowScope} {env : Environment outer} {base sha keccak : Val} {layout : LinkLayout}
    {caller callee : Authority} {shaWord keccakWord : UInt32} {t td tc te tf : Nat}
    {initial domain challenge ephemeral before : Cpu}
    (live : initial.ms = none)
    (first : CopyStage env base layout caller .domain t td initial domain)
    (second : CopyStage env base layout caller .challenge td tc domain challenge)
    (third : CopyStage env base layout caller .ephemeral tc te challenge ephemeral)
    (last : CopyStage env base layout caller .destination te tf ephemeral before)
    (loader : DigestLoader outer callee (hashAddress layout base) sha keccak (base + 0x7b#64)
      shaWord keccakWord initial) :
    let child := Edge.digest.enter layout base (execute digestSetup before)
    (∀ m : Mem, KeepsBorrowed outer child.mem.read m.read →
      Entry (hashAddress layout base) sha keccak shaWord keccakWord {child with mem := m} 155 callee) ∧
    (∀ p, (scope child 155 (hashAddress layout base) sha keccak).protected p → outer.protected p) ∧
    (∀ p, (scope child 155 (hashAddress layout base) sha keccak).exclusive p → outer.exclusive p) := by
  let h := hashAddress layout base
  let child := Edge.digest.enter layout base (execute digestSetup before)
  have previous := CopyPrefix.destination (CopyPrefix.ephemeral (CopyPrefix.challenge first) second) third
  have args := digest_boundary_after_copies previous last live
  have footprint : scope child 155 h sha keccak = hashBorrow h sha keccak initial :=
    hash_scope_from_arguments (base := h) args
  have linkRegion : callerLink child = hashLinkRegion initial := by
    unfold callerLink hashLinkRegion
    rw [show child.regs.get .rsp = _ from args.stack]
  have protects : ∀ p, hashResidentByte h sha keccak p → outer.protected p :=
    fun p seen => loader.held p (.inl (.inr (.inr seen)))
  have afterCopies : HashResident h sha keccak shaWord keccakWord child :=
    hash_resident_copied loader.resident loader.wrapperValid loader.shaValid loader.keccakValid
      (fun p seen => by
        exact hash_bytes_after_copies live first second third last p (protects p seen)
          (loader.savedApart p seen) (loader.payloadApart p seen)
          (by simpa only [hashLinkRegion, BitVec.sub_sub] using loader.linkApart p seen))
  refine ⟨?_, footprint.symm ▸ loader.held, footprint.symm ▸ loader.owned⟩
  intro m kept
  let childAtPeer := {child with mem := m}
  have atPeer : HashResident h sha keccak shaWord keccakWord childAtPeer :=
    hash_resident_copied afterCopies loader.wrapperValid loader.shaValid loader.keccakValid
      (fun p seen => kept p (protects p seen))
  have linkValue : m.readSize .q (child.regs.get .rsp) = child.mem.readSize .q (child.regs.get .rsp) := by
    apply Mem.readN_congr
    intro i inside
    have seen := caller_region_contains_offset (hashLinkRegion initial) loader.linkValid i inside
    apply kept
    apply loader.held
    apply Or.inl
    apply Or.inr
    apply Or.inl
    rw [args.stack]
    exact seen
  have regions : WrapperRegions h sha keccak childAtPeer 155 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, loader.wrapperValid, loader.shaValid, loader.keccakValid, ?_, ?_, ?_⟩
    · change 904 ≤ (child.regs.get .rsp).toNat
      rw [args.stack]
      exact loader.room
    · change (callerLink child).Valid
      rw [linkRegion]
      exact loader.linkValid
    · change (child.regs.get .rsp).toNat % 16 = 8
      have aligned : (initial.regs.get .rsp).toNat % 16 = 8 := loader.aligned
      rw [args.stack, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, aligned]
      decide
    · change (Region.mk (child.regs.get .rdi) 155).Valid
      rw [args.source]
      exact loader.inputValid
    · change (Region.mk (child.regs.get .rdx) 32).Valid
      rw [args.output]
      exact loader.outputValid
    · change ∀ p, (scope child 155 h sha keccak).exclusive p → ¬(scope child 155 h sha keccak).shared p
      rw [footprint]
      exact loader.separate
    · change (writableStack child).Disjoint (digestOutput child)
      rw [writableStack, digestOutput, args.stack, args.output]
      exact loader.distinctWrites
    · change ∀ p, (scope child 155 h sha keccak).protected p → canonical p = true
      rw [footprint]
      exact loader.canonicalData
  refine ⟨regions, args.live, rfl, args.forward, args.count, by decide, ?_, atPeer.wrapper, loader.relocated,
    atPeer.shaCode, atPeer.keccakCode, atPeer.keccakTable, ?_, ?_,
    loader.executeWrapper, loader.executeSHA, loader.executeKeccak⟩
  · change canonical (m.readSize .q (child.regs.get .rsp)) = true
    rw [linkValue, args.link]
    exact loader.resumeCanonical
  · change ∀ p, (scope child 155 h sha keccak).protected p → callee.readable p
    rw [footprint]
    exact loader.readable
  · change ∀ p, (scope child 155 h sha keccak).exclusive p → callee.writable p
    rw [footprint]
    exact loader.writable

open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open AES128GHASH.RV64 (octets)

private theorem digest_setup_data (s : Cpu) (caller : Authority) : DataGrants caller digestSetup s := by
  simp only [digestSetup, DataGrants]
  exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem hash_after_copies_from_loader {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {caller callee : Authority} {shaWord keccakWord : UInt32}
    {t td tc te tf : Nat} {initial domain challenge ephemeral before : Cpu}
    (live : initial.ms = none)
    (first : CopyStage env base layout caller .domain t td initial domain)
    (second : CopyStage env base layout caller .challenge td tc domain challenge)
    (third : CopyStage env base layout caller .ephemeral tc te challenge ephemeral)
    (last : CopyStage env base layout caller .destination te tf ephemeral before)
    (image : loaded (chunks layout) base initial) (code : CodeAuthority (chunks layout) base caller)
    (rights : ScopedAuthority outer caller)
    (domainLoaded : octets (byteView initial.mem) (initial.rip - 0x1f8#64) 27 =
      "discovery v5 identity proof".toUTF8.data.toList)
    (payloadVisible : ∀ i < 155, outer.protected (initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i))
    (heldSources : ∀ a, preimageAddress initial a ∨
      (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) → outer.protected a)
    (offSaved : ∀ a, preimageAddress initial a ∨
      (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) →
      48 ≤ (a - savedBase initial).toNat)
    (offPayload : ∀ a, preimageAddress initial a ∨
      (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) →
      ∀ i < 155, a ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
    (offLink : ∀ a, preimageAddress initial a ∨
      (∃ i < Crypto.Keccak256.byteLength (chunks layout), a = base + BitVec.ofNat 64 i) →
      ∀ i < 8, a ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i)
    (outsideHashWrites : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      ¬(hashBorrow (hashAddress layout base) sha keccak initial).exclusive (base + BitVec.ofNat 64 i))
    (linkWrite : ∀ i < 8, let p := (hashLinkRegion initial).base + BitVec.ofNat 64 i
      canonical p = true ∧ caller.writable p)
    (target : canonical (hashAddress layout base) = true)
    (loader : DigestLoader outer callee (hashAddress layout base) sha keccak (base + 0x7b#64)
      shaWord keccakWord initial) :
    ∃ out, HashStage env base layout caller sha keccak shaWord keccakWord tf initial before out := by
  let child := Edge.digest.enter layout base (execute digestSetup before)
  obtain ⟨opened, held, owned⟩ := digest_loader_entry live first second third last loader
  have prior := CopyPrefix.destination (CopyPrefix.ephemeral (CopyPrefix.challenge first) second) third
  have args := digest_boundary_after_copies prior last live
  have footprint : scope child 155 (hashAddress layout base) sha keccak = hashBorrow (hashAddress layout base) sha keccak initial :=
    hash_scope_from_arguments (base := hashAddress layout base) args
  have spill : ∀ p, DataByte ⟨true, (execute digestSetup before).regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ caller.writable p := by
    rintro p ⟨i, inside, rfl⟩
    change i < 8 at inside
    change canonical (child.regs.get .rsp + BitVec.ofNat 64 i) = true ∧
      caller.writable (child.regs.get .rsp + BitVec.ofNat 64 i)
    rw [args.stack]
    exact linkWrite i inside
  apply hash_after_copies live first second third last image code rights
    (fun i inside => heldSources _ (.inr ⟨i, inside, rfl⟩)) domainLoaded payloadVisible heldSources offSaved offPayload offLink _
    (digest_setup_data before caller) spill target opened held owned
  intro i inside
  have outside : ¬(scope child 155 (hashAddress layout base) sha keccak).exclusive (base + BitVec.ofNat 64 i) :=
    footprint.symm ▸ outsideHashWrites i inside
  exact ⟨fun hit => outside (.inl hit), fun hit => outside (.inr hit)⟩

end Discv5.IDSign.X86_64
