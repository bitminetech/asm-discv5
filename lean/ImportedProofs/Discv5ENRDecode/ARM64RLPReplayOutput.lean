import ImportedProofs.Discv5ENRDecode.ARM64ObservedReplay

namespace Discv5.ENRDecode.ARM64

open Rlp.ARM64
open Rlp.Baseline (Event)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem eager_of_written {known : Addr → Prop} {trace : List Event} {a : Addr}
    (written : a ∈ trace.flatMap (·.writes)) : replayWritten known trace a := by
  induction trace generalizing known with
  | nil => simp at written
  | cons event tail ih =>
    rcases List.mem_append.mp written with fresh | later
    · exact eager_after_replay (known := Written known event) (.inr fresh)
    · exact ih later

private def publishLanes (a : DecodeAddresses) (writes : List Addr) : Prop :=
  ∀ x, DecodeByte a.table 8 16 x → x ∈ writes

private theorem publish_initializes (a : DecodeAddresses) :
    publishLanes a ((publishEvents a.base a.sp a.table).flatMap (·.writes)) := by
  rintro x ⟨j, fit, rfl⟩
  have lane (b : Addr) (i : Nat) (hi : i < 8) :
      b + BitVec.ofNat 64 i ∈ measureByteRange b 8 :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  simp only [publishEvents, pairStoreEvent, measureEvent, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append]
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  by_cases first : j < 8
  · exact List.mem_append_left _ (lane _ _ first)
  · apply List.mem_append_right
    rw [show j = 8 + (j - 8) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact lane _ _ (by omega)

private theorem rows_mono {table : Addr} {n : Nat} {prior extra : List Addr}
    (known : DecodeSlotsReady table n prior) : DecodeSlotsReady table n (extra ++ prior) :=
  fun i older x cell => List.mem_append_right _ (known i older x cell)

private theorem rows_grow {a : DecodeAddresses} {kind : Kind} {n : Nat} {prior : List Addr}
    (known : DecodeSlotsReady a.table n prior) :
    DecodeSlotsReady a.table (n + 1) ((storeEvents a kind n).flatMap (·.writes) ++ prior) := by
  intro i inside x cell
  by_cases older : i < n
  · exact rows_mono known i older x cell
  · have eq : i = n := by omega
    subst i
    exact List.mem_append_left _ (emit_initializes a kind n cell)

private theorem scan_published (a : DecodeAddresses) (input : ByteArray) (cap pos stop : Nat)
    (bound : stop ≤ input.size) (frames : List (Frame input.size)) (before result : Array Record)
    (success : scan input cap pos stop bound frames before = .ok result)
    (nested : NestedExtents stop frames) (prior : List Addr) (existing : DecodeSlotsReady a.table before.size prior) :
    let writes := (scanEvents a input cap pos stop bound frames before.size).flatMap (·.writes)
    DecodeSlotsReady a.table result.size (writes ++ prior) ∧ publishLanes a writes := by
  dsimp only
  rw [scan.eq_def] at success
  rw [scanEvents.eq_def]
  by_cases here : pos < stop
  · rw [dif_pos here] at success ⊢
    cases parsed : readHeader input pos stop here bound frames.isEmpty with
    | error err => simp [parsed] at success
    | ok head =>
      simp only [parsed] at success
      dsimp only at success ⊢
      by_cases full : before.size ≥ cap
      · rw [if_pos full] at success
        contradiction
      · rw [if_neg full] at success ⊢
        let header := headerEvents a.base a.sp a.wire input pos stop frames.isEmpty input[pos] bound
        let stored := storeEvents a head.kind before.size
        let check := checkEvents a
        let grown := before.push ⟨head.kind, head.start, head.length, 1⟩
        have known : DecodeSlotsReady a.table grown.size
            (check.flatMap (·.writes) ++ (stored.flatMap (·.writes) ++ (header.flatMap (·.writes) ++ prior))) := by
          rw [Array.size_push]
          exact rows_mono (rows_grow (rows_mono existing))
        have compose {tail : List Event}
            (covered : DecodeSlotsReady a.table result.size
              (tail.flatMap (·.writes) ++ (check.flatMap (·.writes) ++
                (stored.flatMap (·.writes) ++ (header.flatMap (·.writes) ++ prior)))) ∧
              publishLanes a (tail.flatMap (·.writes))) :
            DecodeSlotsReady a.table result.size (((header ++ (stored ++ check ++ tail)).flatMap (·.writes)) ++ prior) ∧
              publishLanes a ((header ++ (stored ++ check ++ tail)).flatMap (·.writes)) := by
          simp only [List.flatMap_append, List.append_assoc]
          constructor
          · intro i inside x cell
            have h := covered.1 i inside x cell
            simp only [List.mem_append] at h ⊢
            tauto
          · intro x cell
            have h := covered.2 x cell
            simp only [List.mem_append]
            tauto
        cases hk : head.kind with
        | bytes =>
          split at success <;> try (rename_i other; rw [hk] at other; contradiction)
          have partialResult := scan_published a input cap (head.start + head.length) stop bound frames grown result
            success nested _ known
          have covered := compose (by simpa only [Array.size_push, grown] using partialResult)
          simpa only [stored, hk, header, check] using covered
        | list =>
          split at success <;> try (rename_i other; rw [hk] at other; contradiction)
          have partialResult := scan_published a input cap head.start (head.start + head.length) (head.inside.trans bound)
            (⟨before.size, stop, bound⟩ :: frames) grown result success (nested.push parsed) _ known
          have covered := compose (by simpa only [Array.size_push, grown] using partialResult)
          simpa only [stored, hk, header, check] using covered
  · rw [dif_neg here] at success ⊢
    let guard := decodeStraight (a.base + 0x1c0) a.sp 2
    have finish {events : List Event} (closed : publishLanes a (events.flatMap (·.writes)))
        (size : result.size = before.size) :
        DecodeSlotsReady a.table result.size (events.flatMap (·.writes) ++ prior) ∧
          publishLanes a (events.flatMap (·.writes)) := by
      rw [size]
      exact ⟨rows_mono existing, closed⟩
    cases frames with
    | nil =>
      cases success
      apply finish _ rfl
      intro x cell
      exact List.mem_append_right _ (publish_initializes a x cell)
    | cons frame rest =>
      dsimp only at success ⊢
      have outer := nested.pop
      let updated := before.modify frame.index fun r => { r with items := before.size - frame.index }
      have size : updated.size = before.size := by simp [updated]
      cases rest with
      | nil =>
        have hp : updated = result := by
          rw [scan.eq_def, dif_neg (by have := outer.2.1 rfl; omega : ¬pos < frame.stop)] at success
          exact Except.ok.inj success
        apply finish _ (hp ▸ size)
        intro x cell
        simp only [List.flatMap_append, List.mem_append]
        exact .inr (.inr (publish_initializes a x cell))
      | cons g rest =>
        let prefixEvents := guard ++ (closeEvents a frame.index ++
          restoreEvents a.base a.sp a.table g.index ++ checkEvents a)
        have ready : DecodeSlotsReady a.table updated.size (prefixEvents.flatMap (·.writes) ++ prior) := by
          rw [size]
          exact rows_mono existing
        have previous := scan_published a input cap pos frame.stop frame.bound (g :: rest) updated result
          success outer.2.2 _ ready
        rw [size] at previous
        simp only [List.flatMap_append, List.append_assoc] at previous ⊢
        constructor
        · intro i inside x cell
          have h := previous.1 i inside x cell
          simp only [prefixEvents, List.flatMap_append, List.mem_append, guard] at h ⊢
          tauto
        · intro x cell
          have h := previous.2 x cell
          simp only [List.mem_append]
          tauto
termination_by (input.size - pos, frames.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp_all
    | apply Prod.Lex.left; have := head.progress; have := head.inside; omega
    | apply Prod.Lex.left; have := head.listProgress hk; have := head.inside; omega

theorem decoder_initializes {encoded items : Crypto.Baseline.Region} {base sp : Addr}
    {off : Nat} {bytes : ByteArray} {rows : Array Record}
    (success : rlp_decode bytes items.bytes = .ok rows) (nonempty : 0 < bytes.size) :
    let trace := decoderEvents base sp encoded items off bytes
    DecodeSlotsReady items.base rows.size (trace.flatMap (·.writes)) ∧
      ∀ x, DecodeByte items.base 8 16 x → x ∈ trace.flatMap (·.writes) := by
  let a : DecodeAddresses := ⟨base, sp, encoded.base + BitVec.ofNat 64 off, items.base⟩
  simp only [rlp_decode, if_neg (Nat.ne_of_gt nonempty)] at success
  have covered := scan_published a bytes (recordsThatFit items.bytes) 0 bytes.size (Nat.le_refl _) [] #[] rows
    success trivial [] (by simp [DecodeSlotsReady])
  simp only [List.append_nil] at covered
  simp only [decoderEvents, if_neg (Nat.ne_of_gt nonempty), List.flatMap_append]
  constructor
  · intro i inside x cell
    have known := covered.1 i inside x cell
    simp only [List.mem_append]
    tauto
  · intro x cell
    have known := covered.2 x cell
    simp only [List.mem_append]
    tauto

/-- Only the descriptor and populated records are initialized by an admitted
successful decode. Bytes in the remaining capacity have no read grant. -/
def PublishedTable (m : Arm64.Memory) (table : Crypto.Baseline.Region) (rows : Array Record) : Prop :=
  ∀ x, (Crypto.Baseline.Region.mk table.base (24 + 32 * rows.size)).Contains x → m.canRead x 1 = true

theorem decoder_written_byte {encoded items : Crypto.Baseline.Region} {base sp : Addr}
    {off : Nat} {bytes : ByteArray} {rows : Array Record} {addr : Addr}
    (success : rlp_decode bytes items.bytes = .ok rows) (nonempty : 0 < bytes.size)
    (inside : (Crypto.Baseline.Region.mk items.base (24 + 32 * rows.size)).Contains addr)
    (newByte : ¬ (Crypto.Baseline.Region.mk items.base 8).Contains addr) :
    addr ∈ (decoderEvents base sp encoded items off bytes).flatMap (·.writes) := by
  obtain ⟨ready, header⟩ := decoder_initializes (encoded := encoded) (base := base) (sp := sp) (off := off)
    success nonempty
  change items.base.toNat ≤ addr.toNat ∧ addr.toNat < items.base.toNat + (24 + 32 * rows.size) at inside
  change ¬ (items.base.toNat ≤ addr.toNat ∧ addr.toNat < items.base.toNat + 8) at newByte
  let delta := addr.toNat - items.base.toNat
  have byteBound := addr.isLt
  have deltaBound : delta < 2^64 := by unfold delta; omega
  have sum : items.base.toNat + delta < 2^64 := by unfold delta; omega
  have address : addr = items.base + BitVec.ofNat 64 delta := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt (by simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt deltaBound] using sum),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt deltaBound]
    unfold delta
    omega
  by_cases root : delta < 24
  · apply header
    refine ⟨delta - 8, by omega, ?_⟩
    rw [address, show 8 + (delta - 8) = delta by unfold delta at *; omega]
  · let row := (delta - 24) / 32
    let lane := (delta - 24) % 32
    apply ready row (by unfold row delta; omega)
    refine ⟨lane, Nat.mod_lt _ (by decide), ?_⟩
    rw [address, show slotOffset row + lane = delta by
      unfold slotOffset row lane
      have h := Nat.mod_add_div (delta - 24) 32
      omega]

theorem published_table_inside {m : Arm64.Memory} {table : Crypto.Baseline.Region} {rows : Array Record}
    (layout : ItemsAt m.read8 table 24 rows) {addr : Addr}
    (inside : (Crypto.Baseline.Region.mk table.base (24 + 32 * rows.size)).Contains addr) :
    table.Contains addr := by
  change table.base.toNat ≤ addr.toNat ∧ addr.toNat < table.base.toNat + (24 + 32 * rows.size) at inside
  change table.base.toNat ≤ addr.toNat ∧ addr.toNat < table.base.toNat + table.bytes
  have extent := layout.1.2.2.2.1
  omega

theorem published_region_valid {m : Arm64.Memory} {table : Crypto.Baseline.Region} {rows : Array Record}
    (layout : ItemsAt m.read8 table 24 rows) :
    (Crypto.Baseline.Region.mk table.base (24 + 32 * rows.size)).Valid := by
  have extent := layout.1.2.2.2.1
  have valid := layout.1.1.1
  unfold Crypto.Baseline.Region.Valid at valid ⊢
  dsimp only at ⊢
  omega

theorem published_table_read {m : Arm64.Memory} {table : Crypto.Baseline.Region} {rows : Array Record}
    (layout : ItemsAt m.read8 table 24 rows) (reads : PublishedTable m table rows)
    (off count : Nat) (within : off + count ≤ 24 + 32 * rows.size) :
    m.canRead (table.base + BitVec.ofNat 64 off) count = true :=
  Crypto.ARM64.Imported.caller_region_read m _ (published_region_valid layout) reads off count within

end Discv5.ENRDecode.ARM64
