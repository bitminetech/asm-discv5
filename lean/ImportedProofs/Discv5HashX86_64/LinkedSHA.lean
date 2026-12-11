import ImportedProofs.Discv5HashX86_64.ByteList
import Proofs.X86_64.NativeEqual

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read byteView_read64 Event PermissionEntry NativeSerial
  ScheduledExecution Environment inputRegion outputRegion stackRegion imageRegion callBorrow callRead
  ImageLoaded read64_write64 headerOffset headerLength ReportedAccess callEvents savedReg platformState)
open Crypto.ARM64.Imported (memoryBytes32 caller_region_contains_offset)

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

private theorem bytes_get (bytes : ByteArray) (i : Fin bytes.size) : bytes[i.val]! = bytes.get! i.val := by
  obtain ⟨data⟩ := bytes
  have fit : i.val < data.size := i.isLt
  rw [getElem!_pos (ByteArray.mk data) i.val i.isLt]
  change data[i.val]'fit = data[i.val]!
  rw [getElem!_pos data i.val fit]

def shaEntry (wrapper sha : Val) (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
          mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (wrapper + 74#64)
          rip := sha}

theorem sha_child_state (wrapper sha keccak : Val) (s : Cpu)
    (selected : selector s = 0#64) : childState wrapper s sha keccak = shaEntry wrapper sha s := by
  simp [childState, shaEntry, digestTarget, resumeOffset, callOffset, selected]

structure SHAPlacement (base : Val) (s : Cpu) (message : Crypto.Reference.ByteList) (extent : Nat)
    (authority : Authority) : Prop where
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  inputAligned : (s.regs.get .rdi).toNat % 8 = 0
  inputValid : (inputRegion s extent).Valid
  outputValid : (outputRegion s).Valid
  stackValid : (stackRegion s).Valid
  imageValid : (imageRegion base).Valid
  inputStack : (inputRegion s extent).Disjoint (stackRegion s)
  imageStack : (imageRegion base).Disjoint (stackRegion s)
  stackOutput : (stackRegion s).Disjoint (outputRegion s)
  imageOutput : (imageRegion base).Disjoint (outputRegion s)
  inputOutput : (inputRegion s extent).Disjoint (outputRegion s)
  imageCanonical : ∀ p, (imageRegion base).Contains p → canonical p = true
  canonicalData : ∀ p, (callBorrow base s extent).protected p → canonical p = true
  readable : ∀ p, callRead base s message extent p → authority.readable p
  writable : ∀ p, (callBorrow base s extent).exclusive p → authority.writable p
  executable : ∀ j < Crypto.X86_64.codeEnd, authority.executable (base + BitVec.ofNat 64 j)

structure RawSHAResult (s out : Cpu) (message : Crypto.Reference.ByteList) (scope : BorrowScope) : Prop where
  status : out.regs.get .rax = BitVec.ofNat 64 (Crypto.Reference.sha256 message).1
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  running : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s
  digest : memoryBytes32 (byteView out.mem) (s.regs.get .rsi) =
    (Crypto.Reference.sha256 message).2.map UInt8.toBitVec
  preservesBorrowed : ∀ p, scope.protected p → ¬(stackRegion s).Contains p →
    ¬(outputRegion s).Contains p → out.mem.read p = s.mem.read p

theorem actual_sha
    (base sha keccak : Val) (shaWord keccakWord : UInt32) (s dispatched : Cpu)
    (n : Nat) (bound : n ≤ 304)
    (live : s.ms = none) (count : s.regs.get .rsi = BitVec.ofNat 64 n)
    (sourceOutside : ∀ i < n, 392 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i - localBase s).toNat)
    (dispatchLive : dispatched.ms = none) (atCall : dispatched.rip = base + 69#64)
    (select : selector dispatched = 0#64)
    (stack : dispatched.regs.get .rsp = localBase s) (inputReg : dispatched.regs.get .rdi = localBase s)
    (memory : dispatched.mem = copiedMemory s n)
    (target : canonical sha = true) (link : canonical (base + 74#64) = true)
    (relocation : CallRelocation base sha keccak shaWord keccakWord)
    (wrapperImage : imageLoaded base dispatched.mem shaWord keccakWord)
    (authority : Authority) (placement : SHAPlacement sha (shaEntry base sha dispatched) (messageAt s n) 328 authority)
    (image : ImageLoaded sha (shaEntry base sha dispatched).mem)
    {scope : BorrowScope}
    (reads : ∀ p, (callBorrow sha (shaEntry base sha dispatched) 328).protected p → scope.protected p)
    (writes : ∀ p, (callBorrow sha (shaEntry base sha dispatched) 328).exclusive p → scope.exclusive p)
    (env : Environment scope) (tick : Nat) (startMemory : Mem)
    (same : KeepsBorrowed scope (shaEntry base sha dispatched).mem.read startMemory.read) :
    ∃ (i : Instr) (out : Cpu) (events : List Event),
      fetch base dispatched = some i ∧ step i dispatched = shaEntry base sha dispatched ∧
      ScheduledExecution sha env tick {shaEntry base sha dispatched with mem := startMemory} events out ∧
      RawSHAResult (shaEntry base sha dispatched) out (messageAt s n) scope ∧
      (∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      events = callEvents sha (shaEntry base sha dispatched) (messageAt s n) := by
  let child := shaEntry base sha dispatched
  have atSelected : dispatched.rip = base + BitVec.ofNat 64 (callOffset dispatched) := by
    simpa only [callOffset, if_pos select] using atCall
  have targetSelected : canonical (digestTarget dispatched sha keccak) = true := by
    simpa only [digestTarget, if_pos select] using target
  obtain ⟨i, fetched, transitioned⟩ := fetched_digest_entry base sha keccak shaWord keccakWord
    dispatched dispatchLive atSelected targetSelected relocation wrapperImage
  rw [sha_child_state base sha keccak dispatched select] at transitioned
  have arg : child.regs.get .rdi = localBase s := by
    simpa only [child, shaEntry, Regs.get_set_ne dispatched.regs .rsp .rdi _ (by decide)] using inputReg
  have written : child.mem = (copiedMemory s n).writeSize .q (localBase s - 8#64) (base + 74#64) := by
    simp only [child, shaEntry, stack, memory]
  have inputValid : (⟨localBase s, 328⟩ : Region).Valid := by
    have valid := placement.inputValid
    change (⟨child.regs.get .rdi, 328⟩ : Region).Valid at valid
    rwa [arg] at valid
  have input : Crypto.HMACSHA256.EncodedByteList (byteView child.mem) (child.regs.get .rdi) (messageAt s n) := by
    rw [arg, written]
    exact pushed_byte_list (prepared_byte_list s n bound live count sourceOutside)
      (message_layout s n bound) (Nat.le_refl 328) inputValid
  have pushedLink : canonical (child.mem.readSize .q (child.regs.get .rsp)) = true := by
    rw [written]
    have stackChild : child.regs.get .rsp = localBase s - 8#64 := by
      simp [child, shaEntry, stack]
    rw [stackChild, read64_write64]
    exact link
  have entry : PermissionEntry sha child (messageAt s n) 328 authority := by
    refine
      { live := dispatchLive, pc := rfl, loaded := image, layout := message_layout s n bound,
        size64 := by change 328 < 2^64; decide, accessible := Nat.le_refl 328,
        bound := by rw [message_size]; omega, stackAligned := placement.stackAligned,
        inputAligned := placement.inputAligned, inputValid := placement.inputValid,
        outputValid := placement.outputValid, stackValid := placement.stackValid,
        imageValid := placement.imageValid, inputStack := placement.inputStack,
        imageStack := placement.imageStack, stackOutput := placement.stackOutput,
        imageOutput := placement.imageOutput, inputOutput := placement.inputOutput,
        imageCanonical := placement.imageCanonical, returnCanonical := pushedLink,
        sizeWord := ?_, offsetWord := ?_, countWord := ?_, bytes := ?_,
        canonicalData := placement.canonicalData, readable := placement.readable,
        writable := placement.writable, executable := placement.executable }
    · exact (byteView_read64 _ _).trans input.size
    · unfold headerOffset
      exact (byteView_read64 _ _).trans input.offset
    · unfold headerLength
      rw [byteView_read64]
      change ((byteView child.mem).read64 (child.regs.get .rdi + 16#64)).toNat = _
      rw [input.count, BitVec.toNat_ofNat, message_size, Nat.mod_eq_of_lt (by omega)]
    · intro k
      have eq := (byteView_read _ _).symm.trans (input.bytes k)
      exact eq.trans (congrArg UInt8.toBitVec (bytes_get _ k))
  obtain ⟨serial, events, run⟩ := Crypto.X86_64.sha256.equal.referenceAndSafety.2 sha child
    (messageAt s n) 328 authority entry
  have access : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
    intro e member
    have granted := run.owned e member
    exact ⟨fun p seen => reads p (granted.1 p seen), fun p seen => writes p (granted.2.1 p seen),
      granted.2.2.1, granted.2.2.2⟩
  obtain ⟨finalMem, schedule, agrees⟩ := run.execution.schedule env access tick startMemory same
  let out := {serial with mem := finalMem}
  have result : RawSHAResult child out (messageAt s n) scope := by
    refine ⟨run.result.status, run.result.pc, run.result.live, run.result.stack,
      run.result.saved, run.platform, ?_, ?_⟩
    · rw [← run.result.digest]
      apply Vector.ext
      intro i inside
      have point := caller_region_contains_offset _ entry.outputValid i inside
      simp only [out, memoryBytes32, Vector.getElem_ofFn, byteView_read]
      exact agrees _ (reads _ (.inr (.inl point)))
    · intro p kept notStack notOutput
      exact (agrees _ kept).trans (run.result.frame p notOutput notStack)
  exact ⟨i, out, events, fetched, transitioned, schedule, result, access, run.publicTrace⟩

end Discv5.Hash.X86_64
