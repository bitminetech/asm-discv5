import Proofs.Discv5ShellOpenRISCV64LinuxGrants
import Proofs.Discv5ShellSendRISCV64LinuxFetch

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.ShellSockaddr.RISCV64.Linux (writeRAM_outside)
open Discv5.ShellSend.RISCV64.Linux (bytesViewSame)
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

private theorem mapped_octet (m : LinuxMapping) (p : Address) (width byte : Nat) (within : byte < width) :
    (mappedBytes m p width).extractLsb' (8 * byte) 8 = m.byteAt (p + BitVec.ofNat 64 byte) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', mapped_word_bit m p width byte i within hi]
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
  mappedBytes (memoryView place s) address 8 = value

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

theorem WordAt.immutable {place : Placement} {ep : UDPEndpoint} {initial s : Machine} {address value : Address} {region : Region}
    (entry : Entry place ep initial) (member : region ∈ stableRegions initial)
    (kept : Kept place initial initial s) (inside : Span region address 8)
    (old : WordAt place initial address value) : WordAt place s address value :=
  old.transfer fun i bound =>
    kept.memory _ (entry.stableAliases _ ⟨region, member, inside i bound⟩)

theorem writeChunk {place : Placement} {ep : UDPEndpoint} {initial before after : Machine} {address : Address}
    (entry : Entry place ep initial)
    {width : Nat} (supported : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    {bytes : BitVec (8 * width)}
    (grant : StoreGranted initial (some (address, width)))
    (memory : after.mem = (writeRAM before (place.backing address) width bytes).mem) :
    mappedBytes (memoryView place after) address width = bytes := by
  have access := grant address width rfl
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  have byteFits : bit / 8 < width := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (memoryView place after) address width (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change ((after.mem[(place.backing (address + BitVec.ofNat 64 (bit/8))).toNat]?).getD 0).getLsbD _ = _
  rw [memory, entry.contiguous address width supported (.inr (.inr ⟨access.1,
    fun i hi => by obtain ⟨r, member, inside⟩ := access.2 i hi; exact ⟨r, by simp [member], inside⟩⟩)) _ byteFits,
    get_writeRAM _ _ _ _ _ byteFits (by rcases supported with rfl | rfl | rfl | rfl <;> decide)]
  simp [BitVec.getLsbD_ushiftRight, inside, bitSplit]

theorem writeWord {place : Placement} {ep : UDPEndpoint} {initial before after : Machine} {address value : Address}
    (entry : Entry place ep initial)
    (grant : StoreGranted initial (some (address, 8)))
    (memory : after.mem = (writeRAM before (place.backing address) 8 value).mem) :
    WordAt place after address value :=
  writeChunk entry (by simp) grant memory

theorem WordAt.otherWrite {place : Placement} {ep : UDPEndpoint} {initial before after : Machine} {address target value stored : Address}
    (entry : Entry place ep initial)
    (grant : StoreGranted initial (some (target, 8)))
    (word : WordAt place before address value)
    (readable : ∀ i < 8, inRegions (writableRegions initial) (address + BitVec.ofNat 64 i))
    (distinct : ∀ i < 8, ∀ j < 8, address + BitVec.ofNat 64 i ≠ target + BitVec.ofNat 64 j)
    (memory : after.mem = (writeRAM before (place.backing target) 8 stored).mem) :
    WordAt place after address value := by
  have access := grant target 8 rfl
  apply word.transfer
  intro i hi
  rw [memory]
  apply writeRAM_outside
  intro j hj
  rw [← entry.contiguous target 8 (by simp) (.inr (.inr ⟨access.1,
    fun k hk => by obtain ⟨r, member, inside⟩ := access.2 k hk; exact ⟨r, by simp [member], inside⟩⟩)) j hj]
  exact entry.scratchAliases _ _ (readable i hi) (access.2 j hj) (distinct i hi j hj)

theorem wordOffsetApart (base : Address) {left right : Nat}
    (leftBound : left + 8 ≤ 208) (rightBound : right + 8 ≤ 208)
    (apart : left + 8 ≤ right ∨ right + 8 ≤ left) :
    ∀ i < 8, ∀ j < 8, base + BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠
      base + BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
  intro i hi j hj
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact offsets_ne (by omega) (by omega) (by omega)

theorem frameEventApart {place : Placement} {ep : UDPEndpoint} {initial : Machine} (entry : Entry place ep initial)
    {left right : Nat} (leftBound : left + 8 ≤ 208) (rightBound : right + 8 ≤ 56) :
    ∀ i < 8, ∀ j < 8, (frame initial).base + BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠
      (eventStorage initial).base + BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
  intro i hi j hj eq
  have frameValid := entry.valid (frame initial) (by simp [writableRegions])
  have eventValid := entry.valid (eventStorage initial) (by simp [writableRegions])
  have frameInside := region_span frameValid (offset := left) leftBound i hi
  have eventInside := region_span eventValid (offset := right) rightBound j hj
  exact entry.distinctScratch _ frameInside (eq.symm ▸ eventInside)

end Discv5.ShellOpen.RISCV64.Linux
