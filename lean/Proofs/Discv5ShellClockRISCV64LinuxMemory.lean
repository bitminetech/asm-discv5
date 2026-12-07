import Proofs.Discv5ShellClockRISCV64LinuxNested
import Proofs.Discv5ShellClockRISCV64LinuxScalar
import Proofs.Discv5ENREndpointRISCV64Memory

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ENREndpoint.RISCV64 (writeRAM writeRAM_outside)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private theorem offsets_ne {base : Address} {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) (ne : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro eq
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at values
  exact ne values

private theorem get_writeRAM (s : Machine) (p : Address) (width i : Nat) (bytes : BitVec (8 * width))
    (inside : i < width) (narrow : width ≤ 8) :
    (writeRAM s p width bytes).mem[(p + BitVec.ofNat 64 i).toNat]? =
      some ((bytes >>> (8 * i)).setWidth 8) := by
  unfold writeRAM
  change ((List.range width).foldl _ s.mem)[(p + BitVec.ofNat 64 i).toNat]? = _
  have listed : i ∈ List.range width := List.mem_range.mpr inside
  have small (j : Nat) (member : j ∈ List.range width) : j < 2^64 := by
    have h := List.mem_range.mp member
    omega
  have unique := List.nodup_range (n := width)
  generalize eq : List.range width = indices at listed small unique ⊢
  clear eq inside narrow
  induction indices generalizing s with
  | nil => simp at listed
  | cons j rest ih =>
    simp only [List.foldl_cons]
    let atIndex := fun k => (p + BitVec.ofNat 64 k).toNat
    let b := fun k => (bytes >>> (8 * k)).setWidth 8
    let next : Machine := {s with mem := s.mem.insert (atIndex j) (b j)}
    have tailSmall := fun k member => small k (List.mem_cons_of_mem j member)
    by_cases first : j = i
    · subst j
      have notTail := (List.nodup_cons.mp unique).1
      have same (k : Nat) (member : k ∈ rest) : atIndex k ≠ atIndex i :=
        fun equal => offsets_ne (tailSmall k member) (small i (List.mem_cons_self ..))
          (fun eq => notTail (eq ▸ member)) (BitVec.eq_of_toNat_eq equal)
      have unchanged : ∀ (ls : List Nat) (current : Machine),
          (∀ k ∈ ls, atIndex k ≠ atIndex i) →
          ((ls.foldl (fun mem k => mem.insert (atIndex k) (b k)) current.mem)[atIndex i]?) =
            current.mem[atIndex i]? := by
        intro ls
        induction ls with
        | nil => intro _ _; rfl
        | cons k ks recur =>
          intro current apart
          let after : Machine := {current with mem := current.mem.insert (atIndex k) (b k)}
          refine (recur after (fun n member => apart n (List.mem_cons_of_mem k member))).trans ?_
          change (current.mem.insert (atIndex k) (b k))[atIndex i]? = _
          rw [Std.ExtHashMap.getElem?_insert, if_neg (fun h => apart k (List.mem_cons_self ..) (beq_iff_eq.mp h))]
      refine (unchanged rest next same).trans ?_
      change (s.mem.insert (atIndex i) (b i))[atIndex i]? = _
      rw [Std.ExtHashMap.getElem?_insert, if_pos (beq_self_eq_true _)]
    · have tailListed := (List.mem_cons.mp listed).resolve_left (Ne.symm first)
      exact ih next tailListed tailSmall (List.nodup_cons.mp unique).2

theorem wordBit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem mapped_word (m : LinuxMapping) (p value : Address)
    (bytes : ∀ i < 8, m.byteAt (p + BitVec.ofNat 64 i) = value.extractLsb' (8 * i) 8) :
    mappedBytes m p 8 = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  have within : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have split : 8 * (i / 8) + i % 8 = i := by omega
  have h := wordBit m p 8 (i / 8) (i % 8) within bit
  rw [split, bytes _ within, BitVec.getLsbD_extractLsb'] at h
  simpa only [bit, decide_true, Bool.true_and, split] using h

theorem stackLoan {p : Placement} {initial : Machine} (e : Entry p initial) (off : Nat)
    (fits : off + 8 ≤ 64) (aligned : off % 8 = 0) :
    Span (frame (sp initial)) ((frame (sp initial)).base + BitVec.ofNat 64 off) 8 ∧
    ((frame (sp initial)).base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  refine ⟨region_span e.stackExtent fits, ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, frameBaseNat e]
  have := e.stackAlignment
  have := e.stackRoom
  omega

theorem firstTickWord {p : Placement} {initial : Machine} (e : Entry p initial) :
    Span (tick (destination initial)) (destination initial) 8 := by
  simpa only [BitVec.add_zero] using region_span e.tickExtent (offset := 0) (width := 8) (by change 8 ≤ 40; decide)

theorem writeBorrowed {initial : Machine} {a : Address}
    (loan : Span (frame (sp initial)) a 8 ∨ Span (tick (destination initial)) a 8) (i : Nat) (fits : i < 8) :
    borrowed (sp initial) (destination initial) (a + BitVec.ofNat 64 i) := by
  rcases loan with h | h
  · exact Or.inl (h i fits)
  · exact Or.inr (Or.inr (h i fits))

theorem writeContiguous {p : Placement} {initial : Machine} (e : Entry p initial) (address : Address)
    (loan : Span (frame (sp initial)) address 8 ∨ Span (tick (destination initial)) address 8)
    (align : address.toNat % 8 = 0) :
    ∀ i < 8, p.backing (address + BitVec.ofNat 64 i) = p.backing address + BitVec.ofNat 64 i :=
  e.boundary.dataContiguous address align (loan.imp_right Or.inr)

theorem writeOutside {p : Placement} {initial s : Machine} (e : Entry p initial) (address : Address)
    (loan : Span (frame (sp initial)) address 8 ∨ Span (tick (destination initial)) address 8)
    (align : address.toNat % 8 = 0) (v : Address) (a : Address)
    (outside : ∀ i < 8, p.backing (address + BitVec.ofNat 64 i) ≠ a) :
    (writeRAM s (p.backing address) 8 v).mem[a.toNat]? = s.mem[a.toNat]? := by
  apply writeRAM_outside
  intro i fit
  rw [← writeContiguous e address loan align i fit]
  exact Ne.symm (outside i fit)

theorem writeStable {p : Placement} {initial s : Machine} (e : Entry p initial)
    (address value : Address)
    (loan : Span (frame (sp initial)) address 8 ∨ Span (tick (destination initial)) address 8)
    (align : address.toNat % 8 = 0) :
    Stable p (pc initial) s (writeRAM s (p.backing address) 8 value) := by
  refine ⟨⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · intro a metadata
    apply writeOutside e address loan align value a
    intro i fits same
    exact metadata (same ▸ e.boundary.ordinaryData _ (writeBorrowed loan i fits))
  · intro v pin
    exact writeOutside e address loan align value _ fun i fits =>
      e.boundary.codeSeparate _ v (writeBorrowed loan i fits) pin

theorem storedWord {p : Placement} {initial s : Machine} (e : Entry p initial)
    (address value : Address)
    (loan : Span (frame (sp initial)) address 8 ∨ Span (tick (destination initial)) address 8)
    (align : address.toNat % 8 = 0) :
    mappedBytes (dataView p (writeRAM s (p.backing address) 8 value)) address 8 = value := by
  apply mapped_word
  intro i fit
  unfold dataView
  simp only
  rw [writeContiguous e address loan align i fit, get_writeRAM s (p.backing address) 8 i (show BitVec (8 * 8) from value) fit (by decide), Option.getD_some]
  exact BitVec.setWidth_ushiftRight_eq_extractLsb

end Discv5.ShellClock.RISCV64.Linux
