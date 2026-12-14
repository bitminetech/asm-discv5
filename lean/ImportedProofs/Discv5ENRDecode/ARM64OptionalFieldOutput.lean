import ImportedProofs.Discv5ENRDecode.ARM64OptionalFieldScan
import ImportedProofs.Discv5ENRDecode.ARM64LockedRequiredFields
import ImportedProofs.Discv5ENRDecode.ARM64PairTail
import ImportedProofs.Discv5ENRDecode.CanonicalRecord
import Proofs.Discv5SessionPutARM64ReferenceBytes

namespace Discv5.ENRDecode.ARM64

open Arm64 Image Rlp.Reference
open EthLib.Serialization.Rlp
open EthLib.Networking.Enr (Enr KEY_IP KEY_IP6 KEY_UDP KEY_UDP6 keyLt flatten readPairs)
open Discv5.Zero.ARM64 (Within)
open Discv5.Copy.ARM64 (readBytes readBytes_length readBytes_outside read_written)
open Discv5.Bucket.ARM64 (wordBytes write64_bytes)
open Discv5.SessionPut.ARM64 (read_bytes_range word_bytes_read64)

inductive EndpointSlot
  | ipv4 | udp4 | ipv6 | udp6
  deriving DecidableEq

namespace EndpointSlot

def key : EndpointSlot → ByteArray
  | .ipv4 => KEY_IP
  | .udp4 => KEY_UDP
  | .ipv6 => KEY_IP6
  | .udp6 => KEY_UDP6

def offset : EndpointSlot → Nat
  | .ipv4 => 80
  | .udp4 => 88
  | .ipv6 => 96
  | .udp6 => 112

def width : EndpointSlot → Nat
  | .ipv4 => 4
  | .udp4 => 8
  | .ipv6 => 16
  | .udp6 => 8

def presence : EndpointSlot → BitVec 64
  | .ipv4 => 1
  | .udp4 => 2
  | .ipv6 => 4
  | .udp6 => 8

def decode : EndpointSlot → Item → Option (List (BitVec 8))
  | .ipv4 => fun item => (optionalAddressItem 4 item).map fun addr => addr.toArray.toList.map UInt8.toBitVec
  | .ipv6 => fun item => (optionalAddressItem 16 item).map fun addr => addr.toArray.toList.map UInt8.toBitVec
  | .udp4 | .udp6 => fun item => (optionalPortItem item).map fun port => wordBytes (BitVec.ofNat 64 port.toNat)

theorem decode_width {slot : EndpointSlot} {item : Item} {bytes : List (BitVec 8)}
    (found : slot.decode item = some bytes) : bytes.length = slot.width := by
  cases slot <;> simp only [decode, Option.map_eq_some_iff] at found <;>
    obtain ⟨result, _, rfl⟩ := found <;> simp [width, wordBytes]

def patch (slot : EndpointSlot) (m : Memory) (out : BitVec 64) (bytes : List (BitVec 8)) : Memory :=
  orPresence (m.writeBytes (out + BitVec.ofNat 64 slot.offset) bytes) m out slot.presence

theorem pairMemory (slot : EndpointSlot) (m : Memory) (out : BitVec 64) (item : Item) :
    optionalPairMemory m out slot.key item =
      match slot.decode item with
      | none => m
      | some bytes => slot.patch m out bytes := by
  cases slot with
  | ipv4 =>
    cases atKey : optionalAddressItem 4 item <;> simp [key, optionalPairMemory, decode, patch, optionalAddressMemory, offset, presence, atKey]
  | ipv6 =>
    cases atKey : optionalAddressItem 16 item <;> simp [key, optionalPairMemory, decode, patch, optionalAddressMemory, offset, presence, KEY_IP, KEY_IP6, atKey]
  | udp4 | udp6 =>
    cases atKey : optionalPortItem item <;> simp [key, optionalPairMemory, decode, patch, optionalPortMemory, offset, presence,
      KEY_IP, KEY_IP6, KEY_UDP, KEY_UDP6, atKey, write64_bytes, PortSlot.outputOffset, PortSlot.presence]

theorem writeAway (observed changed : Nat) {width n : Nat} {m : Memory} {out : BitVec 64}
    {bytes : List (BitVec 8)} (len : bytes.length = n) (rfit : observed + width ≤ 2 ^ 64)
    (wfit : changed + n ≤ 2 ^ 64) (apart : observed + width ≤ changed ∨ changed + n ≤ observed) :
    readBytes (m.writeBytes (out + BitVec.ofNat 64 changed) bytes) (out + BitVec.ofNat 64 observed) width =
      readBytes m (out + BitVec.ofNat 64 observed) width := by
  apply readBytes_outside
  rw [len]
  intro a read write
  rcases apart with first | next
  · exact differentSlices first wfit read write
  · exact differentSlices next rfit write read

theorem patch_readSelf {m : Memory} {out : BitVec 64} {slot : EndpointSlot} {bytes : List (BitVec 8)}
    (len : bytes.length = slot.width) :
    readBytes (slot.patch m out bytes) (out + BitVec.ofNat 64 slot.offset) slot.width = bytes := by
  rw [patch, orPresence, write64_bytes]
  have apart : slot.offset + slot.width ≤ 120 := by cases slot <;> decide
  rw [writeAway slot.offset 120 (by rfl : (wordBytes (m.read64 (out + 120#64) ||| slot.presence)).length = 8)
    (by omega) (by decide) (.inl apart), ← len]
  exact read_written _ _ _ (by rw [len]; cases slot <;> decide)

theorem patch_readOther {m : Memory} {out : BitVec 64} {observed slot : EndpointSlot}
    (other : observed ≠ slot) {bytes : List (BitVec 8)} (len : bytes.length = slot.width) :
    readBytes (slot.patch m out bytes) (out + BitVec.ofNat 64 observed.offset) observed.width =
      readBytes m (out + BitVec.ofNat 64 observed.offset) observed.width := by
  rw [patch, orPresence, write64_bytes]
  have readFit : observed.offset + observed.width ≤ 120 := by cases observed <;> decide
  have writeFit : slot.offset + slot.width ≤ 2 ^ 64 := by cases slot <;> decide
  rw [writeAway observed.offset 120 (by rfl : (wordBytes (m.read64 (out + 120#64) ||| slot.presence)).length = 8)
    (by omega) (by decide) (.inl readFit)]
  apply writeAway observed.offset slot.offset len (by omega) writeFit
  cases observed <;> cases slot <;> first | exact (other rfl).elim | decide

theorem patch_readPresence {m : Memory} {out : BitVec 64} {slot : EndpointSlot} {bytes : List (BitVec 8)} :
    (slot.patch m out bytes).read64 (out + 120#64) = m.read64 (out + 120#64) ||| slot.presence := by
  rw [patch, orPresence, Discv5.Bucket.ARM64.read64_write64]

end EndpointSlot

private theorem optionalPair_unknown {m : Memory} {out : BitVec 64} {key : ByteArray} {item : Item}
    (unknown : ∀ slot : EndpointSlot, key ≠ slot.key) : optionalPairMemory m out key item = m := by
  unfold optionalPairMemory
  simp only [if_neg (show key ≠ KEY_IP from unknown .ipv4), if_neg (show key ≠ KEY_IP6 from unknown .ipv6),
    if_neg (show key ≠ KEY_UDP from unknown .udp4), if_neg (show key ≠ KEY_UDP6 from unknown .udp6)]

def EndpointBytes := EndpointSlot → Option (List (BitVec 8))

def EndpointBytes.withSlot (prior : EndpointBytes) (slot : EndpointSlot) (bytes : List (BitVec 8)) : EndpointBytes :=
  fun key => if key = slot then some bytes else prior key

def EndpointBytes.mask (expected : EndpointBytes) : BitVec 64 :=
  (if (expected .ipv4).isSome then 1#64 else 0#64) |||
  (if (expected .udp4).isSome then 2#64 else 0#64) |||
  (if (expected .ipv6).isSome then 4#64 else 0#64) |||
  (if (expected .udp6).isSome then 8#64 else 0#64)

theorem EndpointBytes.withSlot_mask (prior : EndpointBytes) (slot : EndpointSlot) (bytes : List (BitVec 8)) :
    (prior.withSlot slot bytes).mask = prior.mask ||| slot.presence := by
  cases slot <;> unfold EndpointBytes.mask EndpointBytes.withSlot EndpointSlot.presence <;>
    simp (config := {decide := true}) only [ite_true, ite_false, Option.isSome_some] <;>
    generalize (prior .ipv4).isSome = ip <;> generalize (prior .udp4).isSome = udp <;>
    generalize (prior .ipv6).isSome = ip6 <;> generalize (prior .udp6).isSome = udp6 <;>
    cases ip <;> cases udp <;> cases ip6 <;> cases udp6 <;> decide

structure ObservedEndpoints (out : BitVec 64) (m : Memory) (expected : EndpointBytes) : Prop where
  field : ∀ slot : EndpointSlot, readBytes m (out + BitVec.ofNat 64 slot.offset) slot.width =
    (expected slot).getD (List.replicate slot.width 0#8)
  presence : m.read64 (out + 120#64) = expected.mask
  padding : readBytes m (out + 84#64) 4 = List.replicate 4 0#8

theorem ObservedEndpoints.patch {out : BitVec 64} {m : Memory} {expected : EndpointBytes}
    (seen : ObservedEndpoints out m expected) {slot : EndpointSlot} {bytes : List (BitVec 8)}
    (len : bytes.length = slot.width) :
    ObservedEndpoints out (slot.patch m out bytes) (expected.withSlot slot bytes) := by
  constructor
  · intro tag
    by_cases same : tag = slot
    · subst tag
      simpa [EndpointBytes.withSlot] using EndpointSlot.patch_readSelf (out := out) (m := m) len
    · rw [EndpointSlot.patch_readOther same len, seen.field]
      simp [EndpointBytes.withSlot, same]
  · rw [EndpointSlot.patch_readPresence, seen.presence, EndpointBytes.withSlot_mask]
  · have before : 84 + 4 ≤ slot.offset ∨ slot.offset + slot.width ≤ 84 := by cases slot <;> decide
    have writesFit : slot.offset + slot.width ≤ 2 ^ 64 := by cases slot <;> decide
    rw [EndpointSlot.patch, orPresence, write64_bytes]
    rw [EndpointSlot.writeAway 84 120 (by rfl : (wordBytes (m.read64 (out + 120#64) ||| slot.presence)).length = 8)
      (by decide) (by decide) (by left; decide)]
    rw [EndpointSlot.writeAway 84 slot.offset len (by decide) writesFit before, seen.padding]

private def lookupEndpoint (pairs : List (ByteArray × Item)) (slot : EndpointSlot) : Option (List (BitVec 8)) :=
  ((pairs.find? (fun p => p.1 = slot.key)).map Prod.snd).bind slot.decode

private def endpointsAfter (prior : EndpointBytes) (pairs : List (ByteArray × Item)) : EndpointBytes :=
  fun slot => (lookupEndpoint pairs slot).orElse (fun _ => prior slot)

private theorem lookupEndpoint_cons {key : ByteArray} {item : Item} {rest : List (ByteArray × Item)} {slot : EndpointSlot} :
    lookupEndpoint ((key,item) :: rest) slot =
      if key = slot.key then slot.decode item else lookupEndpoint rest slot := by
  unfold lookupEndpoint
  by_cases same : key = slot.key <;> simp [same]

private theorem noDuplicateEndpoint {key : ByteArray} {item : Item} {rest : List (ByteArray × Item)}
    (ordered : ((key,item) :: rest).Pairwise (fun a b => keyLt a.1 b.1)) {slot : EndpointSlot}
    (same : key = slot.key) : lookupEndpoint rest slot = none := by
  unfold lookupEndpoint
  cases found : (rest.find? (fun p => p.1 = slot.key)).map Prod.snd with
  | none => rfl
  | some value =>
    have occurs := (pairLookup (List.pairwise_cons.mp ordered).2).mp found
    have strict := (List.pairwise_cons.mp ordered).1 (slot.key,value) occurs
    unfold keyLt at strict
    change key.data.toList < slot.key.data.toList at strict
    rw [same] at strict
    exact False.elim (List.lt_irrefl _ strict)

theorem ObservedEndpoints.fold {out : BitVec 64} {m : Memory} {prior : EndpointBytes}
    (seen : ObservedEndpoints out m prior) {pairs : List (ByteArray × Item)}
    (ordered : pairs.Pairwise (fun a b => keyLt a.1 b.1)) :
    ObservedEndpoints out (recordOptionalMemory out m pairs) (endpointsAfter prior pairs) := by
  induction pairs generalizing m prior with
  | nil => exact seen
  | cons pair rest ih =>
    obtain ⟨key, item⟩ := pair
    obtain ⟨earlier, later⟩ := List.pairwise_cons.mp ordered
    by_cases has : ∃ slot : EndpointSlot, key = slot.key
    · obtain ⟨slot, same⟩ := has
      have absent := noDuplicateEndpoint ordered same
      subst key
      change ObservedEndpoints out (recordOptionalMemory out (optionalPairMemory m out slot.key item) rest) _
      rw [slot.pairMemory]
      cases published : slot.decode item with
      | none =>
        have expected : endpointsAfter prior ((slot.key,item) :: rest) = endpointsAfter prior rest := by
          funext other
          by_cases eq : other = slot
          · subst other
            simp [endpointsAfter, lookupEndpoint_cons, absent, published]
          · have distinct : slot.key ≠ other.key := by
              cases slot <;> cases other <;> first | exact (eq rfl).elim | decide
            simp [endpointsAfter, lookupEndpoint_cons, distinct]
        change ObservedEndpoints out (recordOptionalMemory out m rest) _
        rw [expected]
        exact ih seen later
      | some bytes =>
        have expected : endpointsAfter prior ((slot.key,item) :: rest) = endpointsAfter (prior.withSlot slot bytes) rest := by
          funext other
          by_cases eq : other = slot
          · subst other
            simp [endpointsAfter, EndpointBytes.withSlot, lookupEndpoint_cons, absent, published]
          · have distinct : slot.key ≠ other.key := by
              cases slot <;> cases other <;> first | exact (eq rfl).elim | decide
            simp [endpointsAfter, EndpointBytes.withSlot, lookupEndpoint_cons, distinct, eq]
        change ObservedEndpoints out (recordOptionalMemory out (slot.patch m out bytes) rest) _
        rw [expected]
        exact ih (seen.patch (slot.decode_width published)) later
    · have unrelated (slot : EndpointSlot) : key ≠ slot.key := fun eq => has ⟨slot, eq⟩
      have expected : endpointsAfter prior ((key,item) :: rest) = endpointsAfter prior rest := by
        funext slot
        simp [endpointsAfter, lookupEndpoint_cons, unrelated slot]
      change ObservedEndpoints out (recordOptionalMemory out (optionalPairMemory m out key item) rest) _
      rw [optionalPair_unknown unrelated, expected]
      exact ih seen later

private theorem readSlice_transfer {out : BitVec 64} {m n : Memory} {off width : Nat}
    (same : EndpointAgreement out m n) (first : 80 ≤ off) (last : off + width ≤ 128) :
    readBytes m (out + BitVec.ofNat 64 off) width = readBytes n (out + BitVec.ofNat 64 off) width := by
  rw [read_bytes_range, read_bytes_range]
  apply List.map_congr_left
  intro i member
  rw [List.mem_range] at member
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Memory.read8, same (off + i) (by omega) (by omega)]

theorem ObservedEndpoints.transfer {out : BitVec 64} {m n : Memory} {expected : EndpointBytes}
    (seen : ObservedEndpoints out n expected) (same : EndpointAgreement out m n) :
    ObservedEndpoints out m expected := by
  refine ⟨?_, ?_, (readSlice_transfer same (off := 84) (width := 4) (by decide) (by decide)).trans seen.padding⟩
  · intro slot
    rw [readSlice_transfer same (by cases slot <;> decide) (by cases slot <;> decide), seen.field]
  · have eq (i : Nat) (bound : i < 8) :
        m.read8 (out + 120#64 + BitVec.ofNat 64 i) = n.read8 (out + 120#64 + BitVec.ofNat 64 i) := by
      rw [show (120#64 : BitVec 64) = BitVec.ofNat 64 120 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [Memory.read8, same (120 + i) (by omega) (by omega)]
    have word : m.read64 (out + 120#64) = n.read64 (out + 120#64) := by
      unfold Memory.read64
      rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
        eq 4 (by decide), eq 5 (by decide), eq 6 (by decide), eq 7 (by decide)]
    exact word.trans seen.presence

theorem zero_readSlice {out : BitVec 64} {m : Memory} {off width : Nat}
    (zero : ∀ i, off ≤ i → i < off + width → m.read8 (out + BitVec.ofNat 64 i) = 0#8) :
    readBytes m (out + BitVec.ofNat 64 off) width = List.replicate width 0#8 := by
  rw [read_bytes_range]
  induction width with
  | zero => rfl
  | succ width ih =>
    rw [List.range_succ, List.map_append, ih (fun i lo hi => zero i lo (by omega))]
    rw [List.replicate_succ', List.map_cons, List.map_nil, BitVec.add_assoc, ← BitVec.ofNat_add,
      zero (off + width) (by omega) (by omega)]

theorem ObservedEndpoints.zeroed {out : BitVec 64} {m : Memory}
    (zero : ∀ i, 80 ≤ i → i < 128 → m.read8 (out + BitVec.ofNat 64 i) = 0#8) :
    ObservedEndpoints out m (fun _ => none) := by
  refine ⟨?_, ?_, zero_readSlice (fun i low high => zero i (by omega) (by omega))⟩
  · intro slot
    have low : 80 ≤ slot.offset := by cases slot <;> decide
    have high : slot.offset + slot.width ≤ 128 := by cases slot <;> decide
    exact zero_readSlice (fun i lo hi => zero i (by omega) (by omega))
  · have eq (i : Nat) (bound : i < 8) :
        m.read8 (out + 120#64 + BitVec.ofNat 64 i) = 0#8 := by
      rw [show 120#64 = BitVec.ofNat 64 120 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact zero (120 + i) (by omega) (by omega)
    unfold Memory.read64
    rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
      eq 4 (by decide), eq 5 (by decide), eq 6 (by decide), eq 7 (by decide)]
    rfl

def checkedEndpointBytes (checked : CheckedRecord) : EndpointBytes
  | .ipv4 => checked.ipv4.map (fun addr => addr.toArray.toList.map UInt8.toBitVec)
  | .udp4 => checked.udp4.map (fun port => wordBytes (BitVec.ofNat 64 port.toNat))
  | .ipv6 => checked.ipv6.map (fun addr => addr.toArray.toList.map UInt8.toBitVec)
  | .udp6 => checked.udp6.map (fun port => wordBytes (BitVec.ofNat 64 port.toNat))

private theorem endpointsAfter_checked {capacity wire checked}
    (success : reference capacity wire = .checked checked) :
    endpointsAfter (fun _ => none) checked.record.pairs = checkedEndpointBytes checked := by
  obtain ⟨ip, udp, ip6, udp6⟩ := reference_checked_optional success
  rw [optionalAddress_lookup] at ip ip6
  rw [optionalPort_lookup] at udp udp6
  funext slot
  cases slot <;> simp [endpointsAfter, lookupEndpoint, checkedEndpointBytes, EndpointSlot.decode,
    Enr.get, EndpointSlot.key, ip, ip6, udp, udp6, Option.map_bind] <;> rfl

theorem ObservedEndpoints.checkedFold {out : BitVec 64} {m : Memory}
    (seen : ObservedEndpoints out m (fun _ => none)) {capacity wire checked}
    (success : reference capacity wire = .checked checked)
    (ordered : checked.record.pairs.Pairwise (fun a b => keyLt a.1 b.1)) :
    ObservedEndpoints out (recordOptionalMemory out m checked.record.pairs) (checkedEndpointBytes checked) := by
  rw [← endpointsAfter_checked success]
  exact seen.fold ordered

theorem checkedEndpointMask (checked : CheckedRecord) :
    (checkedEndpointBytes checked).mask = BitVec.ofNat 64 checked.presence := by
  unfold EndpointBytes.mask CheckedRecord.presence
  simp only [checkedEndpointBytes, Option.isSome_map]
  generalize checked.ipv4.isSome = ip
  generalize checked.udp4.isSome = udp
  generalize checked.ipv6.isSome = ip6
  generalize checked.udp6.isSome = udp6
  cases ip <;> cases udp <;> cases ip6 <;> cases udp6 <;> decide

private theorem readPairs_flatten_inverse (pairs : List (ByteArray × Item)) : readPairs (flatten pairs) = .ok pairs := by
  induction pairs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨key, value⟩ := head
    simp [flatten, readPairs, ih, bind, Except.bind, pure, Except.pure]

theorem ParserContinuation.checkedEndpoints {base target encoded table out stack off wire returned s}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (auth : s.pc = base + 0x3c8)
    (zero : ∀ i < 3208, returned.mem.read8 (out.base + BitVec.ofNat 64 i) = 0#8)
    {capacity : Nat} {checked : CheckedRecord} (success : reference capacity wire = .checked checked) :
    ObservedEndpoints out.base s.mem (checkedEndpointBytes checked) := by
  have excludes : base + 0x3c8 ≠ base + 0x494 := fun same =>
    (by decide : (0x3c8#64) ≠ 0x494#64) ((BitVec.add_right_inj base).mp same)
  have decoded := reference_checked_record success
  obtain ⟨_, shape⟩ := decodedRecordShape decoded
  cases cont with
  | malformed _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | «prefix» _ _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | pairs rows start n parsed good _ cursor _ _ _ _ _ startMemory scan =>
    obtain ⟨wf, tree⟩ := Discv5.RLPDecode.canonical_table parsed
    obtain ⟨rootList, ⟨first, kind, _⟩, seqShape⟩ := good
    have second := seqShape.1.1
    have sigRow := (wf.record 1 first).2.2
    have seqRow := (wf.record 2 second).2.2
    rw [kind] at sigRow
    rw [seqShape.1.2] at seqRow
    rw [tree, itemAt.eq_def, dif_pos wf.nonempty] at shape
    simp only [rootList, List.map_subtype, List.unattach_attach, childrenOf, wf.root, Nat.zero_add,
      Except.ok.injEq, Item.list.injEq] at shape
    rw [childIndices, if_pos first, sigRow.1, Nat.max_self, show 1 + 1 = 2 from rfl,
      childIndices, if_pos second, seqRow.1, Nat.max_self, show 2 + 1 = 3 from rfl, List.map_cons, List.map_cons] at shape
    have tail := (List.cons.inj (List.cons.inj shape).2).2
    have read : readPairs ((childIndices rows (start.readReg64 .x25).toNat rows.size).map (itemAt rows wire)) =
        .ok checked.record.pairs := by
      rw [cursor]
      change readPairs ((childIndices rows 3 rows.size).map (itemAt rows wire)) = _
      rw [tail, readPairs_flatten_inverse]
    have ordered := checkKeys_pairwise (decodedRecordShapeAndSequence decoded).2.2.2
    have observed := scan.optionalPairEffects loan parsed auth read
    have startZero (i : Nat) (lo : 80 ≤ i) (hi : i < 128) :
        start.mem.read8 (out.base + BitVec.ofNat 64 i) = 0#8 := by
      let a := out.base + BitVec.ofNat 64 i
      have point : Within (out.base + BitVec.ofNat 64 i) 1 a := ⟨0, by decide, by simp [a]⟩
      have inside := Crypto.ARM64.Imported.caller_region_contains_offset out loan.outValid i (by have := loan.outFit; omega)
      have noSequence : ∀ k < 8, a ≠ out.base + 72#64 + BitVec.ofNat 64 k := by
        intro k fit eq
        exact differentSlices (a := 72) (n := 8) (b := i) (m := 1) (by omega) (by omega) ⟨k, fit, eq⟩ point
      have noSignature : ∀ k < 8, a ≠ stack + 104#64 + BitVec.ofNat 64 k := by
        intro k fit eq
        apply loan.stackApart a _ inside
        refine ⟨8 + k, by omega, ?_⟩
        rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc stack 96#64 8#64]
        rfl
      rw [startMemory]
      change (Memory.read8 _ a) = _
      simp only [Memory.read8, writeWord_outside _ _ _ noSequence, writeWord_outside _ _ _ noSignature]
      exact zero i (by omega)
    exact ((ObservedEndpoints.zeroed startZero).checkedFold success ordered).transfer observed

theorem ParserContinuation.completedEndpoints {base target encoded table out stack off wire returned s} {final : State}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (auth : s.pc = base + 0x3c8) (isolation : AuthenticationIsolation encoded table out s)
    (zero : ∀ i < 3208, returned.mem.read8 (out.base + BitVec.ofNat 64 i) = 0#8)
    (frame : ∀ a, ¬ AuthenticationWrites s a → final.mem.cells a = s.mem.cells a)
    {capacity : Nat} {checked : CheckedRecord} (success : reference capacity wire = .checked checked) :
    ObservedEndpoints out.base final.mem (checkedEndpointBytes checked) ∧
      readBytes final.mem (out.base + 65#64) 7 = List.replicate 7 0#8 := by
  obtain ⟨_, _, _, _, entry⟩ := cont.authentication loan auth
  constructor
  · apply (cont.checkedEndpoints loan auth zero success).transfer
    intro i lo hi
    exact frame _ (isolation.keepsOutputRange entry.outReg loan.outValid loan.outFit (by omega) (by omega) (.inl hi))
  · apply zero_readSlice (off := 65)
    intro i lo hi
    have preserve := frame _ (isolation.keepsOutputRange entry.outReg loan.outValid loan.outFit
      (i := i) (by omega) (by omega) (.inl (by omega)))
    have fields : ¬ FieldWrites out.base (out.base + BitVec.ofNat 64 i) := by
      intro hit
      obtain ⟨j, bound, address⟩ := hit
      have word := (BitVec.add_right_inj out.base).mp address
      have number := congrArg BitVec.toNat word
      have fits : j < 2 ^ 64 := by rcases bound with h | h <;> omega
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt fits] at number
      rcases bound with h | h <;> omega
    have slot : ∀ j < (s.readReg64 .x27).toNat,
        ¬ Within (out.base + BitVec.ofNat 64 (136 + 24 * j)) 20 (out.base + BitVec.ofNat 64 i) := by
      intro j fit
      have count := cont.authenticationPairCount loan auth
      exact differentSlices (a := i) (b := 136 + 24 * j) (m := 20) (n := 1) (by omega) (by omega) ⟨0, by decide, by simp⟩
    have preserveParser := cont.publishedOutputByte loan auth (by omega) fields (.inl (by omega)) slot
    simp only [Memory.read8, preserve, preserveParser]
    exact zero i (by omega)

end Discv5.ENRDecode.ARM64
