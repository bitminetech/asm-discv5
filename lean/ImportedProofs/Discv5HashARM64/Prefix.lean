import ImportedProofs.Discv5HashARM64.Fetch

namespace Discv5.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (runRoundCode)
open Crypto.HMACSHA256.ARM64 (writeWords_canWrite)

def stackOwned (s : State) : Crypto.Baseline.Region :=
  ⟨s.sp - 848#64, 848⟩

structure StackEntry (s : State) : Prop where
  reserve : 848 ≤ s.sp.toNat
  aligned : s.spAligned = true
  writable : ∀ p, (stackOwned s).Contains p → s.mem.canWrite p 1 = true

theorem stack_address {s : State} (entry : StackEntry s) (below : Nat) (inStack : below ≤ 848) :
    (s.sp - BitVec.ofNat 64 below).toNat = s.sp.toNat - below := by
  have enough := entry.reserve
  have bound := s.sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : below < 2^64)]
  have rest : 2^64 - below + s.sp.toNat = 2^64 + (s.sp.toNat - below) := by omega
  rw [rest, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem stack_mod16 {s : State} (entry : StackEntry s) : s.sp.toNat % 16 = 0 := by
  have masked : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp entry.aligned
  have bits := congrArg BitVec.toNat masked
  rw [BitVec.toNat_and] at bits
  change s.sp.toNat &&& 15 = 0 at bits
  rwa [show (15 : Nat) = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at bits

theorem stack_16 {s : State} (entry : StackEntry s) (below : Nat) (inStack : below ≤ 848)
    (aligned : below % 16 = 0) : (s.sp - BitVec.ofNat 64 below).toNat % 16 = 0 := by
  rw [stack_address entry below inStack]
  have enough := entry.reserve
  have start := stack_mod16 entry
  omega

theorem stack_mask {s : State} (entry : StackEntry s) (below : Nat) (inStack : below ≤ 848)
    (aligned : below % 16 = 0) : (s.sp - BitVec.ofNat 64 below) &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (s.sp - BitVec.ofNat 64 below).toNat &&& 15 = 0
  rw [show (15 : Nat) = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact stack_16 entry below inStack aligned

theorem stack_spot {s : State} (entry : StackEntry s) (below length : Nat)
    (substack : below ≤ 848) (within : length ≤ below) :
    let span : Crypto.Baseline.Region := ⟨s.sp - BitVec.ofNat 64 below, length⟩
    span.Valid ∧ ∀ p, span.Contains p → (stackOwned s).Contains p := by
  let span : Crypto.Baseline.Region := ⟨s.sp - BitVec.ofNat 64 below, length⟩
  have enough := entry.reserve
  have address : (s.sp - BitVec.ofNat 64 below).toNat = s.sp.toNat - below := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : below < 2^64)]
    have bound := s.sp.isLt
    have rest : 2^64 - below + s.sp.toNat = 2^64 + (s.sp.toNat - below) := by omega
    rw [rest, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have bottom : (s.sp - 848#64).toNat = s.sp.toNat - 848 := by
    rw [BitVec.toNat_sub, show (848#64 : Address).toNat = 848 by decide]
    have bound := s.sp.isLt
    have rest : 2^64 - 848 + s.sp.toNat = 2^64 + (s.sp.toNat - 848) := by omega
    rw [rest, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have bound : span.base.toNat + length ≤ 2^64 := by
    change (s.sp - BitVec.ofNat 64 below).toNat + length ≤ 2^64
    rw [address]
    have := s.sp.isLt
    omega
  refine ⟨bound, ?_⟩
  intro p inside
  change (s.sp - BitVec.ofNat 64 below).toNat ≤ p.toNat ∧
    p.toNat < (s.sp - BitVec.ofNat 64 below).toNat + length at inside
  change (s.sp - 848#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 848#64).toNat + 848
  rw [address] at inside
  rw [bottom]
  omega

theorem stack_write {s : State} (entry : StackEntry s) (below length off size : Nat)
    (substack : below ≤ 848) (within : length ≤ below) (fits : off + size ≤ length) :
    s.mem.canWrite (s.sp - BitVec.ofNat 64 below + BitVec.ofNat 64 off) size = true := by
  obtain ⟨valid, contained⟩ := stack_spot entry below length substack within
  exact caller_region_write _ _ valid (fun p h => entry.writable p (contained p h)) off size fits

def beforeHeader (s : State) : State :=
  let frame := s.writeReg64 .x29 (savedArea s)
  let stack := frame.writeReg64 .sp (stackInputAddress s)
  (stack.setMem (spill s)).setPC (s.pc + 32#64)

def copyArguments (s : State) : State :=
  let frame := beforeHeader s
  let savedDigest := frame.writeReg64 .x19 (s.readReg64 .x2)
  let savedSelector := savedDigest.writeReg64 .x20 (s.readReg64 .x3)
  let scratch := savedSelector.writeReg64 .x9 24#64
  let length := scratch.writeReg64 .x2 (s.readReg64 .x1)
  let source := length.writeReg64 .x1 (s.readReg64 .x0)
  let dest := source.writeReg64 .x0 (stackPayloadAddress s)
  (dest.setMem (inputHeader frame)).setPC (s.pc + 72#64)

theorem prefix_effect (s : State) (entry : StackEntry s) :
    runRoundCode (prologue ++ prepare) s = copyArguments s := by
  have alignedSave : savedArea s &&& 15#64 = 0#64 := by
    exact stack_mask entry 96 (by decide) (by decide)
  have alignedHeader : (beforeHeader s).spAligned = true := by
    apply beq_iff_eq.mpr
    change stackInputAddress s &&& 15#64 = 0#64
    exact stack_mask entry 432 (by decide) (by decide)
  have saves (i : Nat) (bounds : i < 12) :
      s.mem.canWrite (savedArea s + BitVec.ofNat 64 (8*i)) 8 = true :=
    stack_write entry 96 96 (8*i) 8 (by decide) (by decide) (by omega)
  have writes (off : Nat) (bounds : off + 8 ≤ 24) :
      (beforeHeader s).mem.canWrite (stackInputAddress s + BitVec.ofNat 64 off) 8 = true := by
    change (spill s).canWrite _ _ = _
    unfold spill Crypto.HMACSHA256.ARM64.frameMem
    rw [writeWords_canWrite]
    exact stack_write entry 432 24 off 8 (by decide) (by decide) bounds
  have h0 : (beforeHeader s).mem.canWrite (beforeHeader s).sp 8 = true := by
    change (beforeHeader s).mem.canWrite (stackInputAddress s) 8 = true
    have grant := writes 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at grant
    exact grant
  have h8 : (beforeHeader s).mem.canWrite ((beforeHeader s).sp + 8#64) 8 = true := writes 8 (by decide)
  have h16 : (beforeHeader s).mem.canWrite ((beforeHeader s).sp + 16#64) 8 = true := writes 16 (by decide)
  have left : runRoundCode prologue s = beforeHeader s := prologue_effect s entry.aligned alignedSave saves
  have right := prepare_effect (beforeHeader s) alignedHeader h0 h8 h16
  have split : runRoundCode (prologue ++ prepare) s = runRoundCode prepare (runRoundCode prologue s) := by
    simp only [runRoundCode, List.foldl_append]
  rw [split, left, right]
  simp (config := {decide := true}) [copyArguments, beforeHeader, stackPayloadAddress, State.readReg64,
    State.writeReg64, State.setMem, State.setPC, RegFile.read, RegFile.write,
    BitVec.add_assoc]


def prefixWords (calls : CallWords) : List (BitVec 32) := (words calls).take 18

theorem prefix_identity (calls : CallWords) (i : Nat) (inside : i < (prefixWords calls).length) :
    (prefixWords calls)[i] = (words calls)[0 + i]! := by
  have bound : i < (words calls).length := by
    have len : (prefixWords calls).length = 18 := rfl
    rw [len] at inside
    change i < 33
    omega
  simp only [prefixWords, List.getElem_take, Nat.zero_add]
  rw [getElem!_pos (words calls) i bound]

theorem prefix_sequential (calls : CallWords) : SequentialWords (prefixWords calls) := by
  have fixed : prefixWords calls = prefixWords ⟨0, 0, 0⟩ := rfl
  rw [fixed]
  apply sequentialWords_of_all
  decide +kernel

theorem prefix_decoded (calls : CallWords) :
    (prefixWords calls).mapM decode = some (prologue ++ prepare) := by
  have fixed : prefixWords calls = prefixWords ⟨0, 0, 0⟩ := rfl
  rw [fixed]
  decide +kernel

theorem copy_arguments_step {s : State} {base : Address} {calls : CallWords}
    (entry : StackEntry s) (atBase : s.pc = base)
    (loaded : (program base calls).CodeLoaded s.mem)
    (running : s.status = .Running) :
    Steps (program base calls) s (copyArguments s) ∧
    (program base calls).CodeLoaded (copyArguments s).mem := by
  have evaluated : runWords (prefixWords calls) s = some (copyArguments s) := by
    rw [runWords_decode, prefix_decoded]
    change some (runRoundCode (prologue ++ prepare) s) = _
    rw [prefix_effect s entry]
  have ordinal : (prefixWords calls).length ≤ 33 := by change 18 ≤ 33; decide
  exact ⟨(wrapper_sequential base calls (prefixWords calls) s (copyArguments s) 0
      (prefix_sequential calls) ordinal (prefix_identity calls) (by simpa using atBase) loaded
      evaluated running).1,
    runWords_codeLoaded (prefixWords calls) s (copyArguments s) (prefix_sequential calls).permitted
      loaded evaluated⟩

end Discv5.Hash.ARM64
