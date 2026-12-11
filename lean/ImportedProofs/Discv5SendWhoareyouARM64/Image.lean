import Proofs.ARM64.ImportedLinearFetch
import Proofs.Poly1305.ARM64Replay

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ChaCha20.ARM64 (execute)

abbrev Address := BitVec 64

structure CallWords where
  copyHeader : BitVec 32
  maskHeader : BitVec 32
  copyIV : BitVec 32
  copyMasked : BitVec 32
  enqueue : BitVec 32

def objectCalls : CallWords := ⟨0x94000000, 0x94000000, 0x94000000, 0x94000000, 0x94000000⟩

def words (calls : CallWords) : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xaa0003fc, 0xaa0103f3, 0xd2856114, 0x8b140394, 0x91014295,
   0xd28005e9, 0xf9000a89, 0xd2800911, 0xf9000291, 0xd2800311, 0xf9000691,
   0xf9000abf, 0xd2800911, 0xf90002b1, 0xd2800311, 0xf90006b1, 0x91006280,
   0x91016261, 0xd28005e2, calls.copyHeader, 0xaa1303e0, 0x91012261, 0xaa1403e2,
   0xaa1503e3, calls.maskHeader, 0xd2834f16, 0x8b160396, 0xd28007e9, 0xf9000ac9,
   0xd280a311, 0xf90002d1, 0xd2800311, 0xf90006d1, 0x910062c0, 0x91012261,
   0xd2800202, calls.copyIV, 0x910062a1, 0xd28005e2, calls.copyMasked, 0xaa1c03e0,
   0x91008261, calls.enqueue, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5,
   0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def bytes (calls : CallWords) : List (Array UInt8) :=
  (words calls).map fun word => (Program.wordToBytesLE word).toArray.map UInt8.ofBitVec

def program (calls : CallWords) (base : Address) : Program :=
  Program.ofWords base (words calls) [] noSyscalls

structure Relocations (base copy ctr sendPacket : Address) (calls : CallWords) : Prop where
  copyHeader : decode calls.copyHeader = some (.bl (copy - (base + 104#64)))
  maskHeader : decode calls.maskHeader = some (.bl (ctr - (base + 124#64)))
  copyIV : decode calls.copyIV = some (.bl (copy - (base + 172#64)))
  copyMasked : decode calls.copyMasked = some (.bl (copy - (base + 184#64)))
  enqueue : decode calls.enqueue = some (.bl (sendPacket - (base + 196#64)))

inductive Fragment
  | prepareHeader | prepareMask | prepareIV | prepareMasked | prepareSend | restore
  deriving DecidableEq

def Fragment.start : Fragment → Nat
  | .prepareHeader => 0
  | .prepareMask => 27
  | .prepareIV => 32
  | .prepareMasked => 44
  | .prepareSend => 47
  | .restore => 50

def Fragment.count : Fragment → Nat
  | .prepareHeader => 26
  | .prepareMask => 4
  | .prepareIV => 11
  | .prepareMasked => 2
  | .prepareSend => 2
  | .restore => 6

def Fragment.code (fragment : Fragment) (calls : CallWords) : List (BitVec 32) :=
  ((words calls).drop fragment.start).take fragment.count

theorem fragment_code_independent (fragment : Fragment) (calls : CallWords) :
    fragment.code calls = fragment.code objectCalls := by
  cases fragment <;> rfl

theorem fragment_sequential (fragment : Fragment) (calls : CallWords) :
    SequentialWords (fragment.code calls) := by
  rw [fragment_code_independent fragment calls]
  apply sequentialWords_of_all
  cases fragment <;> exact (show _ from by decide +kernel)

def Fragment.operations (fragment : Fragment) : List Instr :=
  (fragment.code objectCalls).filterMap decode

theorem fragment_decoded (fragment : Fragment) (calls : CallWords) :
    (fragment.code calls).mapM decode = some fragment.operations := by
  rw [fragment_code_independent fragment calls]
  cases fragment <;> decide +kernel

private theorem drop_words (code : List (BitVec 32)) (i : Nat) (inside : i < code.length) :
    (code.flatMap Program.wordToBytesLE).drop (4 * i) =
      Program.wordToBytesLE code[i] ++ ((code.drop (i + 1)).flatMap Program.wordToBytesLE) := by
  induction code generalizing i with
  | nil => simp at inside
  | cons word rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have bound : i < rest.length := by simpa using inside
      simp only [List.flatMap_cons, Nat.mul_succ, List.getElem_cons_succ, List.drop_succ_cons]
      rw [Nat.add_comm (4 * i) 4, ← List.drop_drop]
      simpa [Program.wordToBytesLE] using ih i bound

private theorem join_bytes (word : BitVec 32) :
    (word.extractLsb' 24 8 ++ word.extractLsb' 16 8 ++ word.extractLsb' 8 8 ++
      word.extractLsb' 0 8) = word := by bv_decide

theorem fetch_at (base : Address) (calls : CallWords) (i : Fin 57) :
    (program calls base).fetch (base + BitVec.ofNat 64 (4 * i.val)) = decode ((words calls)[i.val]!) := by
  have bound : 4 * i.val < 2 ^ 64 := by have := i.isLt; omega
  have off : (program calls base).base = base := rfl
  have noHooks : (program calls base).externAt? (base + BitVec.ofNat 64 (4 * i.val)) = none := by
    simp [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
  simp only [Program.fetch, noHooks, off, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have inside : i.val < (words calls).length := i.isLt
  have actual : (program calls base).readWordOff (4 * i.val) = some (words calls)[i.val] := by
    unfold Program.readWordOff
    rw [if_neg (by omega : ¬(4 * i.val) % 4 ≠ 0)]
    change (match ((words calls).flatMap Program.wordToBytesLE).drop (4 * i.val) with
      | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
      | _ => none) = _
    rw [drop_words _ _ inside]
    exact congrArg some (join_bytes _)
  rw [actual, Option.bind_some]
  exact congrArg decode (getElem!_pos (words calls) i.val inside).symm

private theorem sequential_replay (base : Address) (calls : CallWords) (part : List (BitVec 32))
    (s out : State) (start : Nat)
    (sequential : SequentialWords part) (bound : start + part.length ≤ 57)
    (identity : ∀ (i : Nat) (hi : i < part.length), part[i] = (words calls)[start + i]!)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * start)) (loaded : (program calls base).CodeLoaded s.mem)
    (executed : runWords part s = some out) (live : out.status = .Running) :
    ∃ operations events, part.mapM decode = some operations ∧
      Replay (program calls base) s operations events out ∧
      out.pc = base + BitVec.ofNat 64 (4 * (start + part.length)) := by
  induction part generalizing s start with
  | nil =>
    simp only [runWords, Option.some.injEq] at executed
    subst out
    exact ⟨[], [], rfl, .nil s live, pc⟩
  | cons word rest ih =>
    cases decoded : decode word with
    | none => simp [runWords, decoded] at executed
    | some operation =>
      rw [runWords, decoded] at executed
      let mid := execute operation s
      change runWords rest mid = some out at executed
      have linear := sequential word (by simp) operation decoded
      have permitted := sequential_permitted operation linear
      have midLive := runWords_running_before rest mid out sequential.tail.permitted executed live
      have midPC : mid.pc = base + BitVec.ofNat 64 (4 * (start + 1)) := by
        rw [show mid.pc = s.pc + 4#64 from sequential_pc operation linear s midLive, pc]
        simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
      have tailIdentity (i : Nat) (within : i < rest.length) :
          rest[i] = (words calls)[(start + 1) + i]! := by
        have before := identity (i + 1) (by simp only [List.length_cons]; omega)
        have add : start + (i + 1) = (start + 1) + i := by omega
        simpa only [List.getElem_cons_succ, add] using before
      obtain ⟨ops, trace, tailDecoded, tail, after⟩ := ih mid (start + 1)
        sequential.tail (by simp only [List.length_cons] at bound; omega) tailIdentity midPC
          (permitted_codeLoaded operation permitted s loaded) executed
      have head : word = (words calls)[start]! := by
        simpa only [List.getElem_cons_zero, Nat.add_zero] using identity 0 (by simp)
      have found : (program calls base).fetch s.pc = some operation := by
        rw [pc, fetch_at base calls ⟨start, by simp only [List.length_cons] at bound; omega⟩, ← head, decoded]
      refine ⟨operation :: ops, _, ?_, .step (permitted_running_before operation permitted s midLive)
        found (loaded_fetch_of_fetch loaded found) tail, ?_⟩
      · simp [List.mapM_cons, decoded, tailDecoded]
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using after

theorem fragment_execution {base : Address} {calls : CallWords} {s : State}
    (fragment : Fragment) (pc : s.pc = base + BitVec.ofNat 64 (4 * fragment.start))
    (loaded : (program calls base).CodeLoaded s.mem)
    (live : (runDecoded fragment.operations s).status = .Running) :
    ∃ events, Replay (program calls base) s fragment.operations events (runDecoded fragment.operations s) ∧
      (runDecoded fragment.operations s).pc =
        base + BitVec.ofNat 64 (4 * (fragment.start + fragment.count)) := by
  have size : (fragment.code calls).length = fragment.count := by cases fragment <;> rfl
  have bound : fragment.start + (fragment.code calls).length ≤ 57 := by
    rw [size]
    cases fragment <;> decide
  have identity (i : Nat) (hi : i < (fragment.code calls).length) :
      (fragment.code calls)[i] = (words calls)[fragment.start + i]! := by
    have within : fragment.start + i < (words calls).length := by
      change fragment.start + i < 57
      omega
    rw [getElem!_pos (words calls) (fragment.start + i) within]
    simp only [Fragment.code, List.getElem_take, List.getElem_drop]
  have executed : runWords (fragment.code calls) s = some (runDecoded fragment.operations s) := by
    rw [runWords_decode, fragment_decoded]
    rfl
  obtain ⟨_, trace, decoded, replay, after⟩ := sequential_replay base calls (fragment.code calls)
    s _ fragment.start (fragment_sequential fragment calls) bound identity pc loaded executed live
  rw [fragment_decoded] at decoded
  cases decoded
  exact ⟨trace, replay, by simpa only [size] using after⟩

end Discv5.SendWhoareyou.ARM64
