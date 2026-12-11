import Proofs.Discv5ShellSendRISCV64LinuxChildBoundary

namespace Discv5.ShellSend.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.ShellSockaddr.RISCV64.Linux (writeRAM_outside)
private theorem mapped_word_bit (m : LinuxMapping) (p : Address) (n byte i : Nat)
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

private theorem mapped_octet (m : LinuxMapping) (p : Address) (byte : Nat) (within : byte < 8) :
    (mappedBytes m p 8).extractLsb' (8 * byte) 8 = m.byteAt (p + BitVec.ofNat 64 byte) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', mapped_word_bit m p 8 byte i within hi]
  simp [hi]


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


def WordAt (place : Placement) (s : Machine) (address value : Address) : Prop :=
  mappedBytes (currentView place s) address 8 = value

theorem WordAt.transfer {place : Placement} {s t : Machine} {address value : Address}
    (old : WordAt place s address value)
    (same : ∀ i < 8, t.mem[(place.backing (address + BitVec.ofNat 64 i)).toNat]? =
      s.mem[(place.backing (address + BitVec.ofNat 64 i)).toNat]?) :
    WordAt place t address value := by
  unfold WordAt at old ⊢
  rw [← old]
  apply bytesViewSame
  intro i inside
  exact congrArg (fun b => b.getD 0) (same i inside)

theorem WordAt.sameMemory {place : Placement} {s t : Machine} {address value : Address}
    (old : WordAt place s address value) (same : t.mem = s.mem) :
    WordAt place t address value :=
  old.transfer (fun _ _ => by rw [same])

theorem WordAt.immutable {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial s : Machine} {address value : Address} {region : Region}
    (entry : Entry place table socket action initial) (member : region ∈ immutable initial action)
    (kept : Kept place initial initial s) (inside : Span region address 8)
    (old : WordAt place initial address value) : WordAt place s address value :=
  old.transfer fun i bound =>
    kept.memory _ (entry.stableAliases region member _ ⟨_, inside i bound, rfl⟩)

theorem writeWord {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial before after : Machine} {address value : Address}
    (entry : Entry place table socket action initial)
    (grant : StoreGranted initial (some address))
    (memory : after.mem = (writeRAM before (place.backing address) 8 value).mem) :
    WordAt place after address value := by
  have access := grant address rfl
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (currentView place after) address (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change ((after.mem[(place.backing (address + BitVec.ofNat 64 (bit/8))).toNat]?).getD 0).getLsbD _ = _
  rw [memory, entry.granuleContiguous address 8 (by simp) access.1
    (fun i hi => .inr (.inr (access.2 i hi))) _ byteFits,
    get_writeRAM _ _ _ _ _ byteFits (by decide)]
  simp [BitVec.getLsbD_ushiftRight, inside, bitSplit]

theorem WordAt.otherWrite {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial before after : Machine} {address target value stored : Address}
    (entry : Entry place table socket action initial)
    (grant : StoreGranted initial (some target))
    (word : WordAt place before address value)
    (readable : ∀ i < 8, Writable initial (address + BitVec.ofNat 64 i))
    (distinct : ∀ i < 8, ∀ j < 8, address + BitVec.ofNat 64 i ≠ target + BitVec.ofNat 64 j)
    (memory : after.mem = (writeRAM before (place.backing target) 8 stored).mem) :
    WordAt place after address value := by
  have access := grant target rfl
  apply word.transfer
  intro i hi
  rw [memory]
  apply writeRAM_outside
  intro j hj
  rw [← entry.granuleContiguous target 8 (by simp) access.1
    (fun k hk => .inr (.inr (access.2 k hk))) j hj]
  exact entry.scratchAliases _ _ (readable i hi) (access.2 j hj) (distinct i hi j hj)

theorem wordOffsetApart (base : Address) {left right : Nat}
    (leftBound : left + 8 ≤ 192) (rightBound : right + 8 ≤ 192)
    (apart : left + 8 ≤ right ∨ right + 8 ≤ left) :
    ∀ i < 8, ∀ j < 8, base + BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠
      base + BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
  intro i hi j hj
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact offsets_ne (by omega) (by omega) (by omega)

theorem frameEventApart {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    {left right : Nat} (leftBound : left + 8 ≤ 192) (rightBound : right + 8 ≤ 24) :
    ∀ i < 8, ∀ j < 8, (frame initial).base + BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠
      eventAddress initial + BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
  intro i hi j hj eq
  have frameValid := entry.valid (frame initial) (by simp [scratch])
  have eventValid := entry.valid (eventStorage initial) (by simp [scratch])
  have frameInside := wordSpan frameValid (offset := left) leftBound i hi
  have eventInside := wordSpan eventValid (offset := right) rightBound j hj
  exact entry.distinctScratch _ frameInside (eq.symm ▸ eventInside)

end Discv5.ShellSend.RISCV64.Linux
