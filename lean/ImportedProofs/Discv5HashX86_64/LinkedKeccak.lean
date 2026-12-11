import ImportedProofs.Discv5HashX86_64.KeccakEntry
import ImportedProofs.Discv5HashX86_64.Keccak

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline Crypto.Keccak256
open Crypto.Keccak256.X86_64
open Crypto.X86_64 (byteView Environment Event ReportedAccess read64_write64)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
set_option profiler true

theorem actual_keccak_unaligned
    (base sha keccak : Val) (shaWord keccakWord : UInt32) (s dispatch : Cpu)
    (n : Nat) (bound : n ≤ 304)
    (live : s.ms = none) (count : s.regs.get .rsi = BitVec.ofNat 64 n)
    (sourceOutside : ∀ i < n, 392 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i - localBase s).toNat)
    (dispatchLive : dispatch.ms = none) (df : dispatch.flags.df = false)
    (atCall : dispatch.rip = base + 76#64) (select : selector dispatch ≠ 0#64)
    (stack : dispatch.regs.get .rsp = localBase s) (inputReg : dispatch.regs.get .rdi = localBase s)
    (memory : dispatch.mem = copiedMemory s n)
    (target : canonical keccak = true) (link : canonical (base + 81#64) = true)
    (relocation : CallRelocation base sha keccak shaWord keccakWord)
    (wrapperImage : imageLoaded base dispatch.mem shaWord keccakWord)
    (placement : KeccakPlacement keccak (keccakEntry base keccak dispatch) (messageAt s n) 328)
    (image : loaded keccak (keccakEntry base keccak dispatch))
    (constants : ∀ i : Fin ROUNDS, (keccakEntry base keccak dispatch).mem.readSize .q
      (wordAddress (keccak + 0x700#64) i.val) = RC[i].toBitVec)
    {scope : BorrowScope}
    (reads : ∀ p, (callMemory keccak (keccakEntry base keccak dispatch) 328).scope.protected p → scope.protected p)
    (writes : ∀ p, (callMemory keccak (keccakEntry base keccak dispatch) 328).scope.exclusive p → scope.exclusive p)
    (env : Environment scope) (tick : Nat) (startMemory : Mem)
    (same : KeepsBorrowed scope (keccakEntry base keccak dispatch).mem.read startMemory.read) :
    ∃ (i : Instr) (out : Cpu) (events : List Event),
      fetch base dispatch = some i ∧ step i dispatch = keccakEntry base keccak dispatch ∧
      ScheduledExecution keccak (logicalAuthority keccak (callMemory keccak (keccakEntry base keccak dispatch) 328)
        (messageAt s n)) env tick {keccakEntry base keccak dispatch with mem := startMemory} events out ∧
      RawKeccakResult keccak (keccakEntry base keccak dispatch) out (messageAt s n) 328 scope ∧
      (∀ e ∈ events, CallAccess scope
        (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      RawKeccakEntry keccak (keccakEntry base keccak dispatch) (messageAt s n) 328 ∧
      events = observations (callCode roundBody (messageAt s n).bytes)
        (keccakEntry base keccak dispatch) := by
  let child := keccakEntry base keccak dispatch
  have atSelected : dispatch.rip = base + BitVec.ofNat 64 (callOffset dispatch) := by
    simpa only [callOffset, if_neg select] using atCall
  have targetSelected : canonical (digestTarget dispatch sha keccak) = true := by
    simpa only [digestTarget, if_neg select] using target
  obtain ⟨i, fetched, transitioned⟩ := fetched_digest_entry base sha keccak shaWord keccakWord
    dispatch dispatchLive atSelected targetSelected relocation wrapperImage
  rw [keccak_child_state base sha keccak dispatch select] at transitioned
  have arg : child.regs.get .rdi = localBase s := by
    simpa only [child, keccakEntry, Regs.get_set_ne dispatch.regs .rsp .rdi _ (by decide)] using inputReg
  have written : child.mem = (copiedMemory s n).writeSize .q (localBase s - 8#64) (base + 81#64) := by
    simp only [child, keccakEntry, stack, memory]
    rfl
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
      simp [child, keccakEntry, stack]
    rw [stackChild, read64_write64]
    exact link
  have entry := keccak_from_placement placement rfl dispatchLive df input image constants pushedLink
  obtain ⟨out, events, run, result, access, trace⟩ := raw_keccak_call_in_scope entry reads writes env tick startMemory same
  exact ⟨i, out, events, fetched, transitioned, run, result, access, entry, trace⟩

end Discv5.Hash.X86_64
