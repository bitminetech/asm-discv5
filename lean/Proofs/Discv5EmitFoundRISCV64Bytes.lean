import Proofs.Discv5EmitFoundRISCV64Emit
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Copy.RISCV64 (inputBytes inputBytes_length)

set_option maxRecDepth 4096

theorem input_byte_at (p : Placement) (s : Machine) (a : Address) (n i : Nat) (inside : i < n) :
    (inputBytes (copyPlacement p) s n a)[i]'(by rwa [inputBytes_length]) =
      (view p s).byteAt (a + BitVec.ofNat 64 i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _]
      rfl
    | succ i =>
      change (inputBytes (copyPlacement p) s n (a + 1#64))[i]'(by rw [inputBytes_length]; omega) = _
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem copied_byte {p : Placement} {s u v : Machine} {source output : Region} {resume : Address}
    (done : CopyResult p s u v source output resume) (same : source.size = output.size)
    {i : Nat} (inside : i < output.size) :
    (view p v).byteAt (output.base + BitVec.ofNat 64 i) =
      (view p u).byteAt (source.base + BitVec.ofNat 64 i) := by
  have eq := congrArg (fun xs : List (BitVec 8) => xs[i]?) done.bytes
  dsimp only at eq
  rw [List.getElem?_eq_getElem (by rw [inputBytes_length]; exact inside),
    List.getElem?_eq_getElem (by rw [inputBytes_length]; omega)] at eq
  have eq := Option.some.inj eq
  rwa [input_byte_at _ _ _ _ _ inside, input_byte_at _ _ _ _ _ (by omega)] at eq

theorem copied_record_bytes {p : Placement} {s u v : Machine} {actual : Nat} {base : Address}
    {bytes : ByteArray}
    (entry : Entry p actual s base) (fits : Fits p s)
    (ready : CopyReady p s u base (recordLoan p s) (destinationData p s) (copyResume base))
    (done : CopyResult p s u v (recordLoan p s) (destinationData p s) (copyResume base))
    (size : bytes.size = cachedLength p s)
    (cache : ∀ i < bytes.size, (view p s).byteAt ((recordLoan p s).base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec) :
    ∀ i < bytes.size, (view p v).byteAt ((destinationData p s).base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec := by
  intro i inside
  have loans := data_loans entry fits
  have own : (recordLoan p s).Contains ((recordLoan p s).base + BitVec.ofNat 64 i) := by
    have span := Discv5.RequestMessage.RISCV64.regionSpan loans.sourceValid (offset := i) (width := 1)
      (by change i + 1 ≤ cachedLength p s; omega) 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span
  have copied := copied_byte done loans.sameSize (i := i) (by change i < cachedLength p s; omega)
  have old := read_unchanged entry ready.frame (.inr (loans.sourceRead _ own))
  exact copied.trans (old.trans (cache i inside))

theorem copied_identifier_bytes {p : Placement} {s u v : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (ready : CopyReady p s u base (targetRegion s) (destinationId p s) (idResume base))
    (done : CopyResult p s u v (targetRegion s) (destinationId p s) (idResume base)) :
    ∀ i < 32, (view p v).byteAt ((destinationId p s).base + BitVec.ofNat 64 i) = targetContents p s i := by
  intro i inside
  have loans := id_loans entry fits
  have own : (targetRegion s).Contains ((targetRegion s).base + BitVec.ofNat 64 i) := by
    have span := Discv5.RequestMessage.RISCV64.regionSpan loans.sourceValid (offset := i) (width := 1)
      (by change i + 1 ≤ 32; omega) 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span
  have copied := copied_byte done loans.sameSize (i := i) (by change i < 32; exact inside)
  have old := read_unchanged entry ready.frame (.inr (loans.sourceRead _ own))
  exact copied.trans old

theorem copy_other_byte {p : Placement} {s u v : Machine} {actual : Nat} {base resume a : Address}
    {source output : Region} (entry : Entry p actual s base) (fits : Fits p s)
    (loans : CopyLoans p s base source output resume) (done : CopyResult p s u v source output resume)
    (writable : CanWrite p s a) (outside : ¬ output.Contains a) :
    (view p v).byteAt a = (view p u).byteAt a := by
  have unchanged := done.outside (p.physical a) (fun ⟨b, hit, eq⟩ => by
    have bwrite : CanWrite p s b := .inr (action_in_buffer entry fits (.inl (loans.destinationWrite b hit)))
    have same := entry.platform.writeDistinct a b writable bwrite eq
    exact outside (same ▸ hit))
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) unchanged

theorem offset_excludes (a : Address) {i start width : Nat} (small : i < 2^64)
    (fit : start + width ≤ 2^64) (apart : i < start ∨ start + width ≤ i) :
    ¬ (⟨a + BitVec.ofNat 64 start, width⟩ : Region).Contains (a + BitVec.ofNat 64 i) := by
  intro hit
  obtain ⟨j, hj, eq⟩ := Discv5.RequestMessage.RISCV64.contains_index hit
  dsimp only at hj eq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (show start + j < 2^64 by omega)] at eq
  omega

theorem identifier_survives {p : Placement} {s v w x : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (setup : w.mem = v.mem)
    (done : CopyResult p s w x (recordLoan p s) (destinationData p s) (copyResume base)) :
    ∀ i < 32, (view p x).byteAt ((destinationId p s).base + BitVec.ofNat 64 i) =
      (view p v).byteAt ((destinationId p s).base + BitVec.ofNat 64 i) := by
  intro i inside
  let addr := (destinationId p s).base + BitVec.ofNat 64 i
  have own : (destinationId p s).Contains addr := by
    have span := Discv5.RequestMessage.RISCV64.regionSpan (id_loans entry fits).destinationValid
      (offset := i) (width := 1) (by change i + 1 ≤ 32; omega) 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, addr] using span
  have writable : CanWrite p s addr := .inr (action_in_buffer entry fits (.inl ((id_slice entry fits).2 _ own)))
  have cache := entry.cacheExtent
  have away : ¬ (destinationData p s).Contains addr := by
    unfold addr destinationId destinationData idOffset dataOffset
    rw [BitVec.add_assoc, show (16#64 : Address) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact offset_excludes _ (by omega) (by omega) (.inl (by omega))
  have preserved := copy_other_byte entry fits (data_loans entry fits) done writable away
  have old : (view p w).byteAt addr = (view p v).byteAt addr := by
    change (w.mem[(p.physical addr).toNat]?).getD 0 = (v.mem[(p.physical addr).toNat]?).getD 0
    rw [setup]
  exact preserved.trans old

def lengthRegion (p : Placement) (s : Machine) : Region := ⟨lengthAddress p s, 8⟩

theorem length_region_valid {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) : (lengthRegion p s).Valid := by
  have valid := (action_output_grant entry fits).2.1
  have bound := rounded_ge (cachedLength p s)
  apply slice_valid valid
  change 48 + 8 ≤ length (cachedLength p s)
  change 56 + cachedLength p s ≤ length (cachedLength p s) at bound
  omega

theorem length_store_other {p : Placement} {s t : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (write : CanWrite p s a)
    (away : ¬ (lengthRegion p s).Contains a) :
    (view p (Discv5.Bucket.RISCV64.patchWord t (p.physical (lengthAddress p s)) (cacheLengthWord p s))).byteAt a =
      (view p t).byteAt a := by
  obtain ⟨span, align⟩ := length_slot entry fits
  have grant : ∀ i < 8, CanWrite p s (lengthAddress p s + BitVec.ofNat 64 i) :=
    fun i hi => .inr (action_in_buffer entry fits (.inl (span i hi)))
  have linear := entry.platform.contiguous (lengthAddress p s) grant align
  have unchanged := Discv5.Bucket.RISCV64.patch_word_outside
    (s := t) (physical := p.physical (lengthAddress p s)) (value := cacheLengthWord p s)
    (addr := p.physical a) (fun i hi eq => by
      rw [← linear i hi] at eq
      have same := entry.platform.writeDistinct a _ write (grant i hi) eq
      have own := Discv5.RequestMessage.RISCV64.regionSpan (length_region_valid entry fits)
        (offset := i) (width := 1) (by change i + 1 ≤ 8; omega) 0 (by decide)
      apply away
      rw [same]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, lengthRegion] using own)
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) unchanged

theorem untouched_output_byte {p : Placement} {s a b c d e : Machine} {actual : Nat} {base addr : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (idSetup : b.mem = (Discv5.Bucket.RISCV64.patchWord a (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem)
    (idDone : CopyResult p s b c (targetRegion s) (destinationId p s) (idResume base))
    (dataSetup : d.mem = c.mem)
    (dataDone : CopyResult p s d e (recordLoan p s) (destinationData p s) (copyResume base))
    (writable : CanWrite p s addr) (noId : ¬ (destinationId p s).Contains addr)
    (noData : ¬ (destinationData p s).Contains addr) (noLength : ¬ (lengthRegion p s).Contains addr) :
    (view p e).byteAt addr = (view p a).byteAt addr := by
  have recCopy := copy_other_byte entry fits (data_loans entry fits) dataDone writable noData
  have idCopy := copy_other_byte entry fits (id_loans entry fits) idDone writable noId
  have between : (view p d).byteAt addr = (view p c).byteAt addr := by
    change (d.mem[(p.physical addr).toNat]?).getD 0 = (c.mem[(p.physical addr).toNat]?).getD 0
    rw [dataSetup]
  have stored : (view p b).byteAt addr =
      (view p (Discv5.Bucket.RISCV64.patchWord a (p.physical (lengthAddress p s)) (cacheLengthWord p s))).byteAt addr := by
    change (b.mem[(p.physical addr).toNat]?).getD 0 = _
    rw [idSetup]
    rfl
  exact recCopy.trans (between.trans (idCopy.trans (stored.trans (length_store_other entry fits writable noLength))))

theorem untouched_output_index {p : Placement} {s a b c d e : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (idSetup : b.mem = (Discv5.Bucket.RISCV64.patchWord a (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem)
    (idDone : CopyResult p s b c (targetRegion s) (destinationId p s) (idResume base))
    (dataSetup : d.mem = c.mem)
    (dataDone : CopyResult p s d e (recordLoan p s) (destinationData p s) (copyResume base))
    {i : Nat} (inside : i < length (cachedLength p s))
    (apart : i < 16 ∨ 56 + cachedLength p s ≤ i) :
    (view p e).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) =
      (view p a).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) := by
  have cache := entry.cacheExtent
  have smallLength : length (cachedLength p s) < 2^64 := by
    unfold length dataOffset
    omega
  have output : (outputRegion p s).Contains ((outputRegion p s).base + BitVec.ofNat 64 i) := by
    have span := Discv5.RequestMessage.RISCV64.regionSpan (action_output_grant entry fits).2.1
      (offset := i) (width := 1) (by change i + 1 ≤ length (cachedLength p s); omega) 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span
  apply untouched_output_byte entry fits idSetup idDone dataSetup dataDone (.inr (action_in_buffer entry fits (.inl output)))
  · change ¬ (⟨(outputRegion p s).base + BitVec.ofNat 64 16, 32⟩ : Region).Contains _
    exact offset_excludes _ (by omega) (by decide) (by omega)
  · change ¬ (⟨(outputRegion p s).base + BitVec.ofNat 64 56, cachedLength p s⟩ : Region).Contains _
    exact offset_excludes _ (by omega) (by omega) (by omega)
  · change ¬ (⟨(outputRegion p s).base + BitVec.ofNat 64 48, 8⟩ : Region).Contains _
    exact offset_excludes _ (by omega) (by decide) (by omega)

theorem stored_length_word {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) :
    mappedBytes (view p (Discv5.Bucket.RISCV64.patchWord t (p.physical (lengthAddress p s))
      (cacheLengthWord p s))) (lengthAddress p s) 8 = cacheLengthWord p s := by
  obtain ⟨span, aligned⟩ := length_slot entry fits
  have grant : ∀ i < 8, CanWrite p s (lengthAddress p s + BitVec.ofNat 64 i) :=
    fun i hi => .inr (action_in_buffer entry fits (.inl (span i hi)))
  have byte (i : Nat) (hi : i < 8) :
      (view p (Discv5.Bucket.RISCV64.patchWord t (p.physical (lengthAddress p s)) (cacheLengthWord p s))).byteAt
        (lengthAddress p s + BitVec.ofNat 64 i) = ((cacheLengthWord p s >>> (8 * i)).setWidth 8) := by
    change ((Discv5.Bucket.RISCV64.patchWord t (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem[(p.physical (lengthAddress p s + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [entry.platform.contiguous _ grant aligned i hi, Discv5.Action.RISCV64.patch_word_byte _ _ _ _ hi]
    rfl
  apply BitVec.eq_of_getLsbD_eq
  intro bit within
  have octet : bit / 8 < 8 := by omega
  have sub : bit % 8 < 8 := by omega
  have split : 8 * (bit / 8) + bit % 8 = bit := by omega
  have get := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p (Discv5.Bucket.RISCV64.patchWord t
      (p.physical (lengthAddress p s)) (cacheLengthWord p s))) (lengthAddress p s) (bit / 8) octet)
  dsimp only at get
  rw [BitVec.getLsbD_extractLsb'] at get
  simp only [sub, decide_true, Bool.true_and, split] at get
  rw [get, byte _ octet]
  simp [BitVec.getLsbD_ushiftRight, sub, split]

theorem copied_length_word {p : Placement} {s a b c d e : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (idSetup : b.mem = (Discv5.Bucket.RISCV64.patchWord a (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem)
    (idDone : CopyResult p s b c (targetRegion s) (destinationId p s) (idResume base))
    (dataSetup : d.mem = c.mem)
    (dataDone : CopyResult p s d e (recordLoan p s) (destinationData p s) (copyResume base)) :
    mappedBytes (view p e) (lengthAddress p s) 8 = cacheLengthWord p s := by
  have cache := entry.cacheExtent
  have byte (i : Nat) (hi : i < 8) :
      (view p e).byteAt (lengthAddress p s + BitVec.ofNat 64 i) =
        (view p b).byteAt (lengthAddress p s + BitVec.ofNat 64 i) := by
    let addr := lengthAddress p s + BitVec.ofNat 64 i
    have owned : CanWrite p s addr := .inr (action_in_buffer entry fits (.inl ((length_slot entry fits).1 i hi)))
    have noId : ¬ (destinationId p s).Contains addr := by
      unfold addr lengthAddress destinationId lengthOffset idOffset
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact offset_excludes _ (by omega) (by decide) (.inr (by omega))
    have noData : ¬ (destinationData p s).Contains addr := by
      unfold addr lengthAddress destinationData lengthOffset dataOffset
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact offset_excludes _ (by omega) (by omega) (.inl (by omega))
    have first := copy_other_byte entry fits (id_loans entry fits) idDone owned noId
    have second := copy_other_byte entry fits (data_loans entry fits) dataDone owned noData
    have between : (view p d).byteAt addr = (view p c).byteAt addr := by
      change (d.mem[(p.physical addr).toNat]?).getD 0 = (c.mem[(p.physical addr).toNat]?).getD 0
      rw [dataSetup]
    exact second.trans (between.trans first)
  have agree : mappedBytes (view p e) (lengthAddress p s) 8 =
      mappedBytes (view p b) (lengthAddress p s) 8 := by
    apply Discv5.Model.NodeRemove.RISCV64.mappedBytes_congr_at
    exact byte
  rw [agree]
  have same : view p b = view p (Discv5.Bucket.RISCV64.patchWord a (p.physical (lengthAddress p s)) (cacheLengthWord p s)) := by
    unfold view
    rw [idSetup]
  rw [same]
  exact stored_length_word entry fits

theorem output_address_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) :
    (outputRegion p s).base.toNat = (Discv5.Action.RISCV64.buffer p s).toNat + 24 + Discv5.Action.RISCV64.used p s := by
  have valid := entry.bufferValid
  have space := Discv5.Action.RISCV64.allocation_fits (action_entry entry) (action_fits entry fits)
  have values := action_memory_values entry
  rw [values.used, values.capacity, (original_action_values entry).1, entry.capacityHeader] at space
  change (Discv5.Action.RISCV64.buffer p s).toNat + actual ≤ 2^64 at valid
  change 24 + Discv5.Action.RISCV64.used p s + length (cachedLength p s) ≤ actual at space
  have size := rounded_ge (cachedLength p s)
  change 56 + cachedLength p s ≤ length (cachedLength p s) at size
  change (Discv5.Action.RISCV64.buffer p s + BitVec.ofNat 64 (24 + Discv5.Action.RISCV64.used p s)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem count_address_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (countRegion p s).base.toNat = (Discv5.Action.RISCV64.buffer p s).toNat + 16 := by
  have valid := entry.bufferValid
  have used := entry.usedFits
  change (Discv5.Action.RISCV64.buffer p s).toNat + actual ≤ 2^64 at valid
  change 24 + Discv5.Action.RISCV64.used p s ≤ actual at used
  change (Discv5.Action.RISCV64.buffer p s + 16#64).toNat = _
  rw [BitVec.toNat_add]
  change ((Discv5.Action.RISCV64.buffer p s).toNat + 16) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem count_inside {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) {i : Nat} (inside : i < 8) :
    (countRegion p s).Contains ((countRegion p s).base + BitVec.ofNat 64 i) := by
  have valid := entry.bufferValid
  have used := entry.usedFits
  change (Discv5.Action.RISCV64.buffer p s).toNat + actual ≤ 2^64 at valid
  change 24 + Discv5.Action.RISCV64.used p s ≤ actual at used
  have start := count_address_nat entry
  change (countRegion p s).base.toNat ≤ ((countRegion p s).base + BitVec.ofNat 64 i).toNat ∧
    ((countRegion p s).base + BitVec.ofNat 64 i).toNat < (countRegion p s).base.toNat + 8
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show (countRegion p s).base.toNat + i < 2^64 by omega)]
  omega

theorem count_before_output {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (inside : (countRegion p s).Contains a) :
    a.toNat < (outputRegion p s).base.toNat := by
  change (countRegion p s).base.toNat ≤ a.toNat ∧ a.toNat < (countRegion p s).base.toNat + 8 at inside
  rw [output_address_nat entry fits, count_address_nat entry] at *
  omega

theorem copied_count_word {p : Placement} {s a b c d e : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (idSetup : b.mem = (Discv5.Bucket.RISCV64.patchWord a (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem)
    (idDone : CopyResult p s b c (targetRegion s) (destinationId p s) (idResume base))
    (dataSetup : d.mem = c.mem)
    (dataDone : CopyResult p s d e (recordLoan p s) (destinationData p s) (copyResume base)) :
    mappedBytes (view p e) (countRegion p s).base 8 = mappedBytes (view p a) (countRegion p s).base 8 := by
  apply Discv5.Model.NodeRemove.RISCV64.mappedBytes_congr_at
  intro i hi
  let addr := (countRegion p s).base + BitVec.ofNat 64 i
  have own : (countRegion p s).Contains addr := count_inside entry hi
  have before := count_before_output entry fits own
  have notOutput : ¬ (outputRegion p s).Contains addr := by
    intro hit
    change (outputRegion p s).base.toNat ≤ addr.toNat ∧ _ at hit
    omega
  have noLength : ¬ (lengthRegion p s).Contains addr := by
    intro hit
    obtain ⟨j, hj, eq⟩ := Discv5.RequestMessage.RISCV64.contains_index hit
    apply notOutput
    rw [eq]
    exact (length_slot entry fits).1 j hj
  exact untouched_output_byte entry fits idSetup idDone dataSetup dataDone
    (.inr (action_in_buffer entry fits (.inr own)))
    (fun hit => notOutput ((id_slice entry fits).2 _ hit))
    (fun hit => notOutput ((data_slice entry fits).2 _ hit)) noLength

theorem emitted_outside {p : Placement} {s a b c d e : Machine} {actual : Nat} {base phys : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (acted : ActionReturned p s a base)
    (idSetup : b.mem = (Discv5.Bucket.RISCV64.patchWord a (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem)
    (idDone : CopyResult p s b c (targetRegion s) (destinationId p s) (idResume base))
    (dataSetup : d.mem = c.mem)
    (dataDone : CopyResult p s d e (recordLoan p s) (destinationData p s) (copyResume base))
    (noStack : ¬ privatePhysical p s phys) (noOutput : ¬ outputPhysical p s phys) :
    e.mem[phys.toNat]? = s.mem[phys.toNat]? := by
  have dataAway : ¬ (∃ addr, (destinationData p s).Contains addr ∧ phys = p.physical addr) :=
    fun ⟨addr, own, eq⟩ => noOutput ⟨addr, .inl ((data_slice entry fits).2 addr own), eq.symm⟩
  have idAway : ¬ (∃ addr, (destinationId p s).Contains addr ∧ phys = p.physical addr) :=
    fun ⟨addr, own, eq⟩ => noOutput ⟨addr, .inl ((id_slice entry fits).2 addr own), eq.symm⟩
  obtain ⟨span, aligned⟩ := length_slot entry fits
  have grant : ∀ i < 8, CanWrite p s (lengthAddress p s + BitVec.ofNat 64 i) :=
    fun i hi => .inr (action_in_buffer entry fits (.inl (span i hi)))
  have linear := entry.platform.contiguous (lengthAddress p s) grant aligned
  have patchAway (i : Nat) (hi : i < 8) : phys ≠ p.physical (lengthAddress p s) + BitVec.ofNat 64 i := by
    intro eq
    rw [← linear i hi] at eq
    exact noOutput ⟨_, .inl (span i hi), eq.symm⟩
  have outcome := action_invocation_result entry acted
  rw [if_pos fits] at outcome
  have nested : ¬ (∃ addr, (nestedStack s).Contains addr ∧ p.physical addr = phys) :=
    fun ⟨addr, own, eq⟩ => noStack ⟨addr, .inr own, eq⟩
  have offStack (addr : Address) (own : (stack s).Contains addr) : p.physical addr ≠ phys :=
    fun eq => noStack ⟨addr, .inl own, eq⟩
  rw [dataDone.outside phys dataAway, dataSetup, idDone.outside phys idAway, idSetup,
    Discv5.Bucket.RISCV64.patch_word_outside patchAway, outcome.2.2.2 phys nested noOutput]
  exact action_memory entry offStack

end Discv5.EmitFound.RISCV64
