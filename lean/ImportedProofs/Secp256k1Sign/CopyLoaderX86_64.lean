import ImportedProofs.Secp256k1Sign.CopiesX86_64
import Proofs.HMACSHA256.X86FrameMemory

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (copyGrants PayloadPart copySetup copy_setup_effect digestSetup digest_setup_effect)


open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (enteredFrame savedBase savedOffset frame_saved_memory
  frame_saved_outside frame_saved_word)

theorem entered_saved_slots (s : Cpu) (live : s.ms = none) (slot : Fin 6) :
    (execute entry s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset slot)) =
      s.regs.get (savedReg slot) := by
  rw [(entry_effect s live).memory, ← frame_saved_memory .entry s]
  exact frame_saved_word .entry s slot

theorem entered_frame_keeps (s : Cpu) (live : s.ms = none) (p : Val)
    (outside : 48 ≤ (p - savedBase s).toNat) :
    (execute entry s).mem.read p = s.mem.read p := by
  rw [(entry_effect s live).memory, ← frame_saved_memory .entry s]
  exact frame_saved_outside .entry s p outside

theorem entered_return_slot (s : Cpu) (live : s.ms = none) :
    (execute entry s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  apply Mem.readN_congr
  intro i within
  change i < 8 at within
  apply entered_frame_keeps s live
  simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have same : s.regs.get .rsp + BitVec.ofNat 64 i + (-(s.regs.get .rsp) + 48#64) = BitVec.ofNat 64 (48 + i) := by
    rw [BitVec.ofNat_add]
    bv_omega
  rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega



open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution execute_append move_effect)
open Crypto.X86_64 (Environment)
open Discv5.Copy.X86_64 (ImageLoaded)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem entry_forward (s : Cpu) (live : s.ms = none) :
    (execute entry s).flags.df = s.flags.df := by
  rw [entry, execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 200 7
  have stillLive : framed.ms = none := live
  change (execute arguments framed).flags.df = s.flags.df
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi stillLive, move_effect _ .r12 .rsi (by exact stillLive),
    move_effect _ .r13 .rdx (by exact stillLive),
    move_effect _ .r14 .rcx (by exact stillLive), move_effect _ .r15 .r8 (by exact stillLive),
    move_effect _ .rdi .rsp (by exact stillLive), step_lea .q .rsi _ (by exact stillLive) rfl,
    step_mov_reg_imm .d .rdx 27 (by exact stillLive)]
  rfl

private theorem arguments_forward (part : PayloadPart) (s : Cpu) (live : s.ms = none) :
    (execute (copySetup part) s).flags.df = s.flags.df := by
  simp only [copySetup, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdi .rax live, move_effect _ .rsi _ (by exact live),
    step_mov_reg_imm .d .rdx _ (by exact live)]

theorem Piece.setup_forward (part : Piece) (s : Cpu) (live : s.ms = none) :
    (execute part.setup s).flags.df = s.flags.df := by
  cases part
  · exact entry_forward s live
  · exact arguments_forward .challenge s live
  · exact arguments_forward .ephemeral s live
  · exact arguments_forward .destination s live

theorem CopyPrefix.forward {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {authority : Authority} {tick atTick : Nat} {initial s : Cpu} {part : Piece}
    (ran : CopyPrefix env base layout authority tick initial part atTick s)
    (initialLive : initial.ms = none) (initialForward : initial.flags.df = false) :
    (part.edge.enter layout base (execute part.setup s)).flags.df = false := by
  change (execute part.setup s).flags.df = false
  cases ran with
  | start => exact (Piece.setup_forward _ _ initialLive).trans initialForward
  | challenge first => exact (Piece.setup_forward _ _ first.result.live).trans first.result.forward
  | ephemeral _ previous => exact (Piece.setup_forward _ _ previous.result.live).trans previous.result.forward
  | destination _ previous => exact (Piece.setup_forward _ _ previous.result.live).trans previous.result.forward

theorem CopyPrefix.live {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {authority : Authority} {tick atTick : Nat} {initial s : Cpu} {part : Piece}
    (ran : CopyPrefix env base layout authority tick initial part atTick s)
    (initialLive : initial.ms = none) : s.ms = none := by
  cases ran
  · exact initialLive
  · exact ‹CopyStage _ _ _ _ .domain _ _ _ _›.result.live
  · exact ‹CopyStage _ _ _ _ .challenge _ _ _ _›.result.live
  · exact ‹CopyStage _ _ _ _ .ephemeral _ _ _ _›.result.live

private theorem prep_stack {part : PayloadPart} {s : Cpu} (live : s.ms = none) :
    (execute (copySetup part) s).regs.get .rsp = s.regs.get .rsp :=
  (copy_setup_effect part s live).retained .rsp (by decide) (by decide) (by decide)

theorem CopyPrefix.call_stack {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {authority : Authority} {tick atTick : Nat} {initial s : Cpu} {part : Piece}
    (ran : CopyPrefix env base layout authority tick initial part atTick s)
    (initialLive : initial.ms = none) :
    (execute part.setup s).regs.get .rsp = initial.regs.get .rsp - 248#64 := by
  induction ran with
  | start => exact (entry_effect initial initialLive).stack
  | challenge first =>
    exact (prep_stack (part := .challenge) first.result.live).trans
      (first.result.stack.trans (entry_effect initial initialLive).stack)
  | ephemeral _ last ih =>
    exact (prep_stack (part := .ephemeral) last.result.live).trans (last.result.stack.trans ih)
  | destination _ last ih =>
    exact (prep_stack (part := .destination) last.result.live).trans (last.result.stack.trans ih)

def Piece.payloadOffset : Piece → Nat
  | .domain => 0
  | .challenge => 27
  | .ephemeral => 90
  | .destination => 123

def Piece.byteCount : Piece → Nat
  | .domain => 27
  | .challenge => 63
  | .ephemeral => 33
  | .destination => 32

def Piece.sourceAddress (part : Piece) (s : Cpu) : Val :=
  match part with
  | .domain => s.rip - 0x1f8#64
  | .challenge => s.regs.get .rsi
  | .ephemeral => s.regs.get .rdx
  | .destination => s.regs.get .rcx

def Piece.payloadAddress (part : Piece) (s : Cpu) : Val :=
  s.regs.get .rsp - 248#64 + BitVec.ofNat 64 part.payloadOffset

structure CopyPointers (initial ready : Cpu) (part : Piece) : Prop where
  source : ready.regs.get .rsi = part.sourceAddress initial
  dest : ready.regs.get .rdi = part.payloadAddress initial
  count : ready.regs.get .rdx = BitVec.ofNat 64 part.byteCount
  challenge : ready.regs.get .r12 = initial.regs.get .rsi
  ephemeral : ready.regs.get .r13 = initial.regs.get .rdx
  destination : ready.regs.get .r14 = initial.regs.get .rcx

private theorem next_pointers {base : Val} {initial prior out : Cpu} {current : Piece}
    (next : PayloadPart) (part : Piece)
    (ready : CopyPointers initial prior current) (result : CopyResult current base prior out)
    (advance : current.payloadOffset + current.byteCount = part.payloadOffset)
    (sourceReg : (match next with
      | .challenge => initial.regs.get .rsi
      | .ephemeral => initial.regs.get .rdx
      | .destination => initial.regs.get .rcx) = part.sourceAddress initial)
    (size : next.size = part.byteCount) :
    CopyPointers initial (execute (copySetup next) out) part := by
  have prep := copy_setup_effect next out result.live
  have challenge := (prep.retained .r12 (by decide) (by decide) (by decide)).trans
    ((result.saved .r12 (by decide)).trans ready.challenge)
  have ephemeral := (prep.retained .r13 (by decide) (by decide) (by decide)).trans
    ((result.saved .r13 (by decide)).trans ready.ephemeral)
  have destination := (prep.retained .r14 (by decide) (by decide) (by decide)).trans
    ((result.saved .r14 (by decide)).trans ready.destination)
  refine ⟨?_, ?_, ?_, challenge, ephemeral, destination⟩
  · rw [prep.source, ← sourceReg]
    cases next
    · exact (result.saved .r12 (by decide)).trans ready.challenge
    · exact (result.saved .r13 (by decide)).trans ready.ephemeral
    · exact (result.saved .r14 (by decide)).trans ready.destination
  · rw [prep.destination]
    change out.regs.rax = part.payloadAddress initial
    have endpoint : out.regs.rax = prior.regs.get .rdi + prior.regs.get .rdx := result.endPointer
    rw [endpoint, ready.dest, ready.count,
      Piece.payloadAddress, Piece.payloadAddress, BitVec.add_assoc, ← BitVec.ofNat_add, advance]
  · exact prep.size.trans (congrArg (BitVec.ofNat 64) size)

theorem CopyPrefix.pointers {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {authority : Authority} {tick atTick : Nat} {initial s : Cpu} {part : Piece}
    (ran : CopyPrefix env base layout authority tick initial part atTick s)
    (initialLive : initial.ms = none) : CopyPointers initial (execute part.setup s) part := by
  have e := entry_effect initial initialLive
  have first : CopyPointers initial (execute entry initial) .domain := by
    refine ⟨e.domain, ?_, e.count, e.challenge, e.ephemeral, e.destination⟩
    change (execute entry initial).regs.get .rdi = initial.regs.get .rsp - 248#64 + 0#64
    simpa only [BitVec.add_zero] using e.payload
  induction ran with
  | start => exact first
  | challenge stage => exact next_pointers .challenge .challenge first stage.result rfl rfl rfl
  | ephemeral _ stage ih => exact next_pointers .ephemeral .ephemeral ih stage.result rfl rfl rfl
  | destination _ stage ih => exact next_pointers .destination .destination ih stage.result rfl rfl rfl

set_option maxHeartbeats 3000000 in
theorem copy_image_from_linked_bytes {layout : LinkLayout} {base : Val} {s : Cpu} {part : Piece}
    (image : ImageLoaded (base - 0x1300#64) s.mem)
    (spillApart : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
      base - 0x1300#64 + BitVec.ofNat 64 i ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) :
    let child := part.edge.enter layout base s
    ImageLoaded child.rip child.mem := by
  have atCopy : (part.edge.enter layout base s).rip = base - 0x1300#64 := by
    cases part <;> change base + BitVec.ofInt 64 (-0x1300) = base - 0x1300#64 <;> bv_omega
  dsimp only [ImageLoaded, Discv5.Copy.X86_64.memoryImage] at image ⊢
  rw [atCopy, ← image]
  apply List.map_congr_left
  intro i member
  rw [List.mem_range] at member
  congr 1
  change (s.mem.writeSize .q _ _).read _ = _
  rw [Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  exact spillApart i member

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (Entry code source stack)

def linkedCopyCode (base : Val) : Region :=
  ⟨base - 0x1300#64, Discv5.Copy.Image.x86_64.length⟩

def copyLinkSlot (initial : Cpu) : Region := ⟨initial.regs.rsp - 256#64, 8⟩

def Piece.sourceRegion (part : Piece) (initial : Cpu) : Region :=
  ⟨part.sourceAddress initial, part.byteCount⟩

def Piece.payloadRegion (part : Piece) (initial : Cpu) : Region :=
  ⟨part.payloadAddress initial, part.byteCount⟩

structure CopyFootprint (base : Val) (authority : Authority) (outer : BorrowScope)
    (initial : Cpu) (part : Piece) : Prop where
  codeValid : (linkedCopyCode base).Valid
  sourceValid : (part.sourceRegion initial).Valid
  payloadValid : (part.payloadRegion initial).Valid
  stackValid : (copyLinkSlot initial).Valid
  sourceApart : (part.sourceRegion initial).Disjoint (part.payloadRegion initial)
  codeApart : (linkedCopyCode base).Disjoint (part.payloadRegion initial)
  stackApart : (copyLinkSlot initial).Disjoint (part.payloadRegion initial)
  returnCanonical : canonical (part.next base) = true
  returnOutside : ¬(linkedCopyCode base).Contains (part.next base)
  returnExec : authority.executable (part.next base)
  fetch : ∀ a, (linkedCopyCode base).Contains a → authority.executable a
  inputRead : ∀ a, (part.sourceRegion initial).Contains a → authority.readable a
  stackRead : ∀ a, (copyLinkSlot initial).Contains a → authority.readable a
  payloadWrite : ∀ a, (part.payloadRegion initial).Contains a → authority.writable a
  held : ∀ a,
    (linkedCopyCode base).Contains a ∨ (part.sourceRegion initial).Contains a ∨
      (copyLinkSlot initial).Contains a ∨ (part.payloadRegion initial).Contains a → outer.protected a
  stackNoCode : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
    base - 0x1300#64 + BitVec.ofNat 64 i ≠ initial.regs.rsp - 256#64 + BitVec.ofNat 64 j

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem CopyPrefix.admit_copy {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {authority : Authority} {tick atTick : Nat}
    {initial s : Cpu} {part : Piece}
    (ran : CopyPrefix env base layout authority tick initial part atTick s)
    (live : initial.ms = none) (forward : initial.flags.df = false)
    (align : initial.regs.rsp.toNat % 16 = 8)
    (footprint : CopyFootprint base authority outer initial part)
    (image : ImageLoaded (base - 0x1300#64) (execute part.setup s).mem) :
    let child := part.edge.enter layout base (execute part.setup s)
    Entry (copyGrants authority) child ∧
      (∀ p, (code child).Contains p ∨ (source child).Contains p ∨ (stack child).Contains p ∨
        (Discv5.Copy.X86_64.destination child).Contains p → outer.protected p) := by
  let ready := execute part.setup s
  let child := part.edge.enter layout base ready
  obtain ⟨src, dst, count, _, _, _⟩ := ran.pointers live
  have length : ready.regs.rdx.toNat = part.byteCount := by
    change (ready.regs.get .rdx).toNat = _
    rw [count]
    cases part <;> decide
  have spill : child.regs.rsp = initial.regs.rsp - 256#64 := by
    change ready.regs.get .rsp - 8#64 = _
    rw [ran.call_stack live, BitVec.sub_sub]
    rfl
  have codeMatch : code child = linkedCopyCode base := by
    change Region.mk (base + BitVec.ofInt 64 (part.edge.destinationOffset layout)) _ = _
    have target : base + BitVec.ofInt 64 (part.edge.destinationOffset layout) = base - 0x1300#64 := by
      cases part <;> change base + BitVec.ofInt 64 (-0x1300) = base - 0x1300#64 <;> bv_omega
    rw [target]
    rfl
  have srcMatch : source child = part.sourceRegion initial := by
    change Region.mk (ready.regs.get .rsi) ready.regs.rdx.toNat = _
    rw [src, length]
    rfl
  have dstMatch : Discv5.Copy.X86_64.destination child = part.payloadRegion initial := by
    change Region.mk (ready.regs.get .rdi) ready.regs.rdx.toNat = _
    rw [dst, length]
    rfl
  have stackMatch : stack child = copyLinkSlot initial := by
    change Region.mk child.regs.rsp 8 = _
    rw [spill]
    rfl
  have loaded : ImageLoaded child.rip child.mem := by
    apply copy_image_from_linked_bytes image
    intro i hi j hj
    change base - 0x1300#64 + BitVec.ofNat 64 i ≠ child.regs.rsp + BitVec.ofNat 64 j
    rw [spill]
    exact footprint.stackNoCode i hi j hj
  have childLive : child.ms = none := by
    cases ran with
    | start => exact (entry_effect _ live).live
    | challenge first => exact (copy_setup_effect .challenge _ first.result.live).live
    | ephemeral _ last => exact (copy_setup_effect .ephemeral _ last.result.live).live
    | destination _ last => exact (copy_setup_effect .destination _ last.result.live).live
  refine ⟨⟨loaded, childLive, ran.forward live forward, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [codeMatch]; exact footprint.codeValid
  · rw [srcMatch]; exact footprint.sourceValid
  · rw [dstMatch]; exact footprint.payloadValid
  · rw [stackMatch]; exact footprint.stackValid
  · rw [srcMatch, dstMatch]; exact footprint.sourceApart
  · rw [codeMatch, dstMatch]; exact footprint.codeApart
  · rw [stackMatch, dstMatch]; exact footprint.stackApart
  · rw [spill, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),
      Nat.add_mod, align]
    decide
  · rw [part.return_slot]; exact footprint.returnCanonical
  · rw [part.return_slot, codeMatch]; exact footprint.returnOutside
  · rw [part.return_slot]; exact footprint.returnExec
  · rw [codeMatch]; exact footprint.fetch
  · rw [srcMatch]; exact footprint.inputRead
  · rw [stackMatch]; exact footprint.stackRead
  · rw [dstMatch]; exact footprint.payloadWrite
  · rw [codeMatch, srcMatch, stackMatch, dstMatch]; exact footprint.held

open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64.FieldReplay (loaded)

structure OutsideCopyWrites (initial : Cpu) (a : Val) : Prop where
  saved : 48 ≤ (a - savedBase initial).toNat
  link : ∀ j < 8, a ≠ (copyLinkSlot initial).base + BitVec.ofNat 64 j
  payload : ∀ part : Piece, ¬(part.payloadRegion initial).Contains a

private theorem CopyPrefix.next_byte {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {authority : Authority} {tick atTick next : Nat}
    {initial s out : Cpu} {part : Piece} {a : Val}
    (ran : CopyPrefix env base layout authority tick initial part atTick s)
    (stage : CopyStage env base layout authority part atTick next s out)
    (live : initial.ms = none) (held : outer.protected a) (off : OutsideCopyWrites initial a) :
    out.mem.read a = (execute part.setup s).mem.read a := by
  have ptrs := ran.pointers live
  have length : (execute part.setup s).regs.rdx.toNat = part.byteCount := by
    change ((execute part.setup s).regs.get .rdx).toNat = _
    rw [ptrs.count]
    cases part <;> decide
  apply stage.frame a held
  · change ¬(Region.mk ((execute part.setup s).regs.get .rdi) ((execute part.setup s).regs.rdx.toNat)).Contains a
    rw [ptrs.dest, length]
    exact off.payload part
  · intro j hj
    change a ≠ (execute part.setup s).regs.get .rsp - 8#64 + BitVec.ofNat 64 j
    rw [ran.call_stack live, BitVec.sub_sub]
    exact off.link j hj

private theorem CopyPrefix.ready_byte {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {authority : Authority} {tick atTick : Nat}
    {initial s : Cpu} {part : Piece} {a : Val}
    (ran : CopyPrefix env base layout authority tick initial part atTick s)
    (live : initial.ms = none) (held : outer.protected a) (off : OutsideCopyWrites initial a) :
    (execute part.setup s).mem.read a = initial.mem.read a := by
  induction ran with
  | start => exact entered_frame_keeps initial live a off.saved
  | challenge first =>
    rw [Piece.setup, (copy_setup_effect .challenge _ first.result.live).memory]
    exact ((CopyPrefix.start (env := env)).next_byte first live held off).trans
      (entered_frame_keeps initial live a off.saved)
  | ephemeral prior stage ih =>
    rw [Piece.setup, (copy_setup_effect .ephemeral _ stage.result.live).memory]
    exact (prior.next_byte stage live held off).trans ih
  | destination prior stage ih =>
    rw [Piece.setup, (copy_setup_effect .destination _ stage.result.live).memory]
    exact (prior.next_byte stage live held off).trans ih

theorem CopyPrefix.resident {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {authority : Authority} {tick atTick : Nat}
    {initial s : Cpu} {part : Piece}
    (ran : CopyPrefix env base layout authority tick initial part atTick s) (live : initial.ms = none)
    (wrapperLoaded : loaded (chunks layout) base initial)
    (copyLoaded : ImageLoaded (base - 0x1300#64) initial.mem)
    (wrapperScope : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      let a := base + BitVec.ofNat 64 i
      outer.protected a ∧ OutsideCopyWrites initial a)
    (copyScope : ∀ i < Discv5.Copy.Image.x86_64.length,
      let a := base - 0x1300#64 + BitVec.ofNat 64 i
      outer.protected a ∧ OutsideCopyWrites initial a) :
    loaded (chunks layout) base s ∧
      ImageLoaded (base - 0x1300#64) (execute part.setup s).mem := by
  constructor
  · intro i hi
    obtain ⟨held, off⟩ := wrapperScope i hi
    have ready := ran.ready_byte live held off
    have retained : s.mem.read (base + BitVec.ofNat 64 i) = initial.mem.read (base + BitVec.ofNat 64 i) := by
      cases ran with
      | start => rfl
      | challenge first => simpa only [Piece.setup, (copy_setup_effect .challenge _ first.result.live).memory] using ready
      | ephemeral _ last => simpa only [Piece.setup, (copy_setup_effect .ephemeral _ last.result.live).memory] using ready
      | destination _ last => simpa only [Piece.setup, (copy_setup_effect .destination _ last.result.live).memory] using ready
    change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i)) = _
    rw [retained]
    exact wrapperLoaded i hi
  · dsimp only [ImageLoaded, Discv5.Copy.X86_64.memoryImage] at copyLoaded ⊢
    rw [← copyLoaded]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    obtain ⟨held, off⟩ := copyScope i hi
    rw [ran.ready_byte live held off]

open Crypto.Poly1305.X86_64 (DataGrants move)
open Crypto.X86_64 (DataByte)

private theorem copy_setup_data (part : PayloadPart) (s : Cpu) (a : Authority) :
    DataGrants a (copySetup part) s := by
  cases part <;> simp only [copySetup, DataGrants]
  all_goals
    exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

theorem copies_from_loader {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {authority : Authority} {tick : Nat} {initial : Cpu}
    (pc : initial.rip = base) (live : initial.ms = none)
    (forward : initial.flags.df = false) (align : initial.regs.rsp.toNat % 16 = 8)
    (image : Crypto.Poly1305.X86_64.CodeAuthority (chunks layout) base authority)
    (rights : Crypto.HMACSHA256.X86_64.ScopedAuthority outer authority)
    (wrapperLoaded : loaded (chunks layout) base initial)
    (copyLoaded : ImageLoaded (base - 0x1300#64) initial.mem)
    (wrapperScope : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      let a := base + BitVec.ofNat 64 i
      outer.protected a ∧ OutsideCopyWrites initial a)
    (copyScope : ∀ i < Discv5.Copy.Image.x86_64.length,
      let a := base - 0x1300#64 + BitVec.ofNat 64 i
      outer.protected a ∧ OutsideCopyWrites initial a)
    (footprints : ∀ part : Piece, CopyFootprint base authority outer initial part)
    (entryData : DataGrants authority entry initial)
    (copyCanonical : canonical (base - 0x1300#64) = true)
    (linkWrite : ∀ j < 8, let a := (copyLinkSlot initial).base + BitVec.ofNat 64 j
      canonical a = true ∧ authority.writable a)
    (offLink : ∀ part : Piece, ∀ i < part.byteCount, ∀ j < 8,
      part.sourceAddress initial + BitVec.ofNat 64 i ≠ (copyLinkSlot initial).base + BitVec.ofNat 64 j) :
    ∃ td tc te tf domain challenge ephemeral destination,
      CopyStage env base layout authority .domain tick td initial domain ∧
      CopyStage env base layout authority .challenge td tc domain challenge ∧
      CopyStage env base layout authority .ephemeral tc te challenge ephemeral ∧
      CopyStage env base layout authority .destination te tf ephemeral destination ∧
      CopySequence base initial domain challenge ephemeral destination := by
  apply copies_from_entry pc live image rights (fun i hi => (wrapperScope i hi).1)
  intro part atTick s ran
  obtain ⟨wrapper, resident⟩ := ran.resident live wrapperLoaded copyLoaded wrapperScope copyScope
  obtain ⟨callee, protectedAccess⟩ := ran.admit_copy live forward align (footprints part) resident
  have link : (execute part.setup s).regs.get .rsp - 8#64 = (copyLinkSlot initial).base := by
    rw [ran.call_stack live, BitVec.sub_sub]
    rfl
  refine ⟨copyGrants authority, ⟨wrapper, ?_, ?_, ?_, ?_, callee, protectedAccess, rights.write⟩⟩
  · cases ran
    · exact entryData
    · exact copy_setup_data .challenge _ _
    · exact copy_setup_data .ephemeral _ _
    · exact copy_setup_data .destination _ _
  · rintro _ ⟨j, inside, rfl⟩
    change j < 8 at inside
    rw [link]
    exact linkWrite j inside
  · cases part <;> change canonical (base + BitVec.ofInt 64 (-0x1300)) = true <;>
      rw [show base + BitVec.ofInt 64 (-0x1300) = base - 0x1300#64 by bv_omega] <;> exact copyCanonical
  · obtain ⟨src, _, count, _, _, _⟩ := ran.pointers live
    dsimp only
    intro i inside j hj
    change i < ((execute part.setup s).regs.get .rdx).toNat at inside
    change (execute part.setup s).regs.get .rsi + BitVec.ofNat 64 i ≠
      (execute part.setup s).regs.get .rsp - 8#64 + BitVec.ofNat 64 j
    rw [src, link]
    apply offLink part i _ j hj
    rw [count] at inside
    cases part <;> exact inside

end Discv5.IDSign.X86_64
