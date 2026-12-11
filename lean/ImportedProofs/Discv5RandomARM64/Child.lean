import ImportedProofs.Discv5RandomARM64.Iteration
import ImportedProofs.Discv5RandomARM64.Message

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word linkState writeWords_canRead)
open Discv5.ARM64.SHA256 (modelAuthority)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem prepared_read (s : State) (key : KeyAccess s) (counter : CounterAccess s)
    (p : Word) (read : s.mem.canRead p 1 = true) : (prepared s).mem.canRead p 1 = true := by
  rw [prepared_mem s key counter]
  exact canRead_write64 _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ read)

theorem prepared_write (s : State) (key : KeyAccess s) (counter : CounterAccess s)
    (p : Word) (write : s.mem.canWrite p 1 = true) : (prepared s).mem.canWrite p 1 = true := by
  simpa only [prepared_mem s key counter, canWrite_write64, Discv5.Reseed.ARM64.writeWords_canWrite]
    using write

def scratch (s : State) : Region := ⟨s.sp - 416#64, 512⟩
def stashed (s : State) : Region := ⟨s.sp,64⟩
def digest (s : State) : Region := ⟨s.sp + 64#64,32⟩
def counterRegion (s : State) : Region := ⟨counterAddress s,8⟩
def shaStack (s : State) : Region := ⟨s.sp - 416#64,416⟩

structure ChildAuthority (s : State) (sha : Word) : Prop where
  aligned : s.sp.toNat % 16 = 0
  reserve : 416 ≤ s.sp.toNat
  room : s.sp.toNat + 96 ≤ 2 ^ 64
  readable : ∀ p, (scratch s).Contains p → s.mem.canRead p 1 = true
  writable : ∀ p, (scratch s).Contains p → s.mem.canWrite p 1 = true
  separateCounter : (scratch s).Disjoint (counterRegion s)
  validCounter : (counterRegion s).Valid
  separateSHA : (scratch s).Disjoint (callerImage sha)
  validSHA : (callerImage sha).Valid

theorem child_setup (s : State) (target : Word) (key : KeyAccess s) :
    let t := linkState (prepared s) target
    t.sp = s.sp ∧ t.readReg64 .x0 = s.sp ∧ t.readReg64 .x1 = s.sp + 64#64 ∧
      t.status = s.status ∧ t.pc = target ∧ t.mem = (prepared s).mem := by
  have h := prepared_registers s key
  refine ⟨h.sp, ?_, ?_, h.status, rfl, rfl⟩
  · simpa (config := {decide := true}) [linkState, Reg.x30, Reg.x0] using h.input
  · simpa (config := {decide := true}) [linkState, Reg.x30, Reg.x1] using h.digest

theorem local_geometry (s : State) (sha : Word) (a : ChildAuthority s sha) :
    (s.sp - 416#64).toNat = s.sp.toNat - 416 ∧
    (s.sp + 64#64).toNat = s.sp.toNat + 64 ∧
    (s.sp + 24#64).toNat = s.sp.toNat + 24 := by
  have bound := a.room
  exact ⟨BitVec.toNat_sub_of_le a.reserve,
    by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change s.sp.toNat + 64 < 2^64; omega)]; rfl,
    by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change s.sp.toNat + 24 < 2^64; omega)]; rfl⟩

theorem stash_valid (s : State) (sha : Word) (a : ChildAuthority s sha) : (stashed s).Valid := by
  have := a.room
  change s.sp.toNat + 64 ≤ 2^64
  omega

theorem stash_in_scratch (s : State) (sha : Word) (a : ChildAuthority s sha) {p : Word}
    (h : (stashed s).Contains p) : (scratch s).Contains p := by
  change s.sp.toNat ≤ p.toNat ∧ p.toNat < s.sp.toNat + 64 at h
  change (s.sp - 416#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 416#64).toNat + 512
  rw [(local_geometry s sha a).1]
  have := a.reserve
  omega

theorem digest_in_scratch (s : State) (sha : Word) (a : ChildAuthority s sha) {p : Word}
    (h : (digest s).Contains p) : (scratch s).Contains p := by
  obtain ⟨stack, output, _⟩ := local_geometry s sha a
  change (s.sp + 64#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp + 64#64).toNat + 32 at h
  change (s.sp - 416#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 416#64).toNat + 512
  rw [stack]
  rw [output] at h
  have := a.reserve
  omega

theorem childStack_in_scratch {s : State} {p : Word}
    (h : (shaStack s).Contains p) : (scratch s).Contains p := by
  change (s.sp - 416#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 416#64).toNat + 416 at h
  change (s.sp - 416#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 416#64).toNat + 512
  omega

theorem stash_away_counter (s : State) (sha : Word) (a : ChildAuthority s sha) (i : Nat)
    (inside : i < 64) : 8 ≤ (s.sp + BitVec.ofNat 64 i - counterAddress s).toNat := by
  apply caller_outside_delta (counterRegion s) a.validCounter
  intro hc
  exact a.separateCounter _ ⟨stash_in_scratch s sha a
    (caller_region_contains_offset (stashed s) (stash_valid s sha a) i inside), hc⟩

theorem child_permissions (s : State) (sha : Word) (a : ChildAuthority s sha)
    (key : KeyAccess s) (counter : CounterAccess s) (live : s.status = .Running)
    (loaded : (Crypto.ARM64.Imported.program sha).CodeLoaded (linkState (prepared s) sha).mem) :
    let t := linkState (prepared s) sha
    PermissionViewInputs sha t (message s) 64 (modelAuthority t.mem) := by
  let t := linkState (prepared s) sha
  obtain ⟨sp, x0, x1, status, pc, mem⟩ := child_setup s sha key
  change t.sp = s.sp at sp
  change t.readReg64 .x0 = s.sp at x0
  change t.readReg64 .x1 = s.sp + 64#64 at x1
  change t.mem = (prepared s).mem at mem
  obtain ⟨stackNat, digestNat, payloadNat⟩ := local_geometry s sha a
  have aligned := a.aligned
  have room := a.room
  have reserve := a.reserve
  have hInput : callerInput t 64 = stashed s := by simp only [callerInput,x0,stashed]
  have hOutput : callerOutput t = digest s := by simp only [callerOutput,x1,digest]
  have hStack : callerStack t = shaStack s := by simp only [callerStack,entryStack,sp,shaStack]
  have inputRead : ∀ p, (stashed s).Contains p → t.mem.canRead p 1 = true := by
    intro p hp
    rw [mem]
    exact prepared_read s key counter p (a.readable p (stash_in_scratch s sha a hp))
  obtain ⟨codeAlign, _, cells⟩ := codeLoaded_iff.mp loaded
  have codePerm : ∀ p, (callerImage sha).Contains p → t.mem.perm p = some Perm.rx ∧ t.mem.isLazyFree p = false := by
    intro p hp
    let i := (p - sha).toNat
    have fit : i < (Crypto.ARM64.Imported.program sha).code.length := by
      change sha.toNat ≤ p.toNat ∧ p.toNat < sha.toNat + 896 at hp
      change (p - sha).toNat < 896
      rw [BitVec.toNat_sub_of_le hp.1]
      omega
    have address : sha + BitVec.ofNat 64 i = p := address_reconstruct _ _
    simpa only [show (Crypto.ARM64.Imported.program sha).base = sha from rfl, address] using
      (cells i fit).2
  have header (slot : Fin 3) :
      t.mem.read64 (s.sp + BitVec.ofNat 64 (8 * slot.val)) = headerWord slot := by
    rw [mem, prepared_input_word s key counter ⟨slot.val, by have := slot.isLt; omega⟩]
    · have := slot.isLt
      simp only [inputWord, if_neg (show slot.val ≠ 7 by omega),
        messageWord, if_pos slot.isLt]
    · intro k
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stash_away_counter s sha a _ (by have := slot.isLt; have := k.isLt; omega)
  refine
    { layout := message_layout s
      size64 := by change 64 < 2^64; decide
      accessible := by change 64 ≤ 64; decide
      headerFits := by decide
      length := by rw [message_size]; decide
      messageAligned := by rw [x0]; omega
      digestAligned := by rw [x1, digestNat]; omega
      stackAligned := by rw [sp]; exact aligned
      stackAvailable := by rw [sp]; exact reserve
      inputValid := hInput.symm ▸ stash_valid s sha a
      outputValid := ?_
      stackValid := ?_
      imageValid := a.validSHA
      outputInput := ?_
      outputStack := ?_
      outputImage := ?_
      stackInput := ?_
      stackImage := ?_
      inputAccessible := hInput.symm ▸ inputRead
      headerRead := ?_
      payloadRead := ?_
      stackRead := ?_
      stackWrite := ?_
      outputWrite := ?_
      imageRead := ?_
      imageExec := ?_
      sizeValue := ?_
      offsetValue := ?_
      countValue := ?_
      bytes := ?_
      pc := pc
      running := status.trans live
      codeAligned := codeAlign
      codeBytes := fun i hi => (cells i hi).1 }
  · rw [hOutput]
    change (s.sp + 64#64).toNat + 32 ≤ 2^64
    rw [digestNat]
    omega
  · rw [hStack]
    change (s.sp - 416#64).toNat + 416 ≤ 2^64
    rw [stackNat]
    have := s.sp.isLt
    omega
  · rw [hOutput, hInput]
    intro p ⟨o, i⟩
    change (s.sp + 64#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp + 64#64).toNat + 32 at o
    change s.sp.toNat ≤ p.toNat ∧ p.toNat < s.sp.toNat + 64 at i
    rw [digestNat] at o
    omega
  · rw [hOutput, hStack]
    intro p ⟨o, k⟩
    change (s.sp + 64#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp + 64#64).toNat + 32 at o
    change (s.sp - 416#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 416#64).toNat + 416 at k
    rw [digestNat] at o
    rw [stackNat] at k
    omega
  · rw [hOutput]
    exact fun p h => a.separateSHA p ⟨digest_in_scratch s sha a h.1, h.2⟩
  · rw [hStack, hInput]
    intro p ⟨k, i⟩
    change (s.sp - 416#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 416#64).toNat + 416 at k
    change s.sp.toNat ≤ p.toNat ∧ p.toNat < s.sp.toNat + 64 at i
    rw [stackNat] at k
    omega
  · rw [hStack]
    exact fun p h => a.separateSHA p ⟨childStack_in_scratch h.1, h.2⟩
  · intro p hp
    apply inputRead
    change (t.readReg64 .x0).toNat ≤ p.toNat ∧ p.toNat < (t.readReg64 .x0).toNat + 24 at hp
    rw [x0] at hp
    change s.sp.toNat ≤ p.toNat ∧ p.toNat < s.sp.toNat + 64
    omega
  · intro p hp
    apply inputRead
    have off : BitVec.ofNat 64 (message s).offset = 24#64 := rfl
    simp only [callerPayload, Region.Contains, off, message_size] at hp
    change (t.readReg64 .x0 + 24#64).toNat ≤ p.toNat ∧
      p.toNat < (t.readReg64 .x0 + 24#64).toNat + 40 at hp
    rw [x0, payloadNat] at hp
    change s.sp.toNat ≤ p.toNat ∧ p.toNat < s.sp.toNat + 64
    omega
  · intro p hp
    rw [hStack] at hp
    change t.mem.canRead p 1 = true
    rw [mem]
    exact prepared_read s key counter p (a.readable p (childStack_in_scratch hp))
  · intro p hp
    rw [hStack] at hp
    change t.mem.canWrite p 1 = true
    rw [mem]
    exact prepared_write s key counter p (a.writable p (childStack_in_scratch hp))
  · intro p hp
    rw [hOutput] at hp
    change t.mem.canWrite p 1 = true
    rw [mem]
    exact prepared_write s key counter p (a.writable p (digest_in_scratch s sha a hp))
  · intro p hp
    obtain ⟨perm, noLazy⟩ := codePerm p hp
    change t.mem.canRead p 1 = true
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, perm, noLazy, Perm.rx]
    decide
  · intro p hp
    obtain ⟨perm, _⟩ := codePerm p hp
    change t.mem.canExec p 1 = true
    simp only [Memory.canExec, Memory.allPerm, perm, Perm.rx]
    decide
  · rw [x0]
    simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 3).val) = 0#64 from rfl, BitVec.add_zero]
      using header 0
  · rw [x0]
    exact header 1
  · rw [x0, message_size]
    exact header 2
  · intro i
    rw [x0, mem]
    exact prepared_has_message s key counter
      (fun j => stash_away_counter s sha a _ (by have := j.isLt; omega))
      ⟨i.val, by simpa only [message_size] using i.isLt⟩

end Discv5.Random.ARM64
